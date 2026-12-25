import Blanc.NativePilot.Compiler.OptSoundness

/-!
# Named blocks for the native compiler

A block is a list of instruction runs and conditional exits ending in one
transfer. Labels live only at assembly time. The linker produces an ordinary
`ProgOpt` tree, suitable for the existing `FuncOpt.RunExact` rules.
There are no raw bytecode fragments, hand-computed PCs or dynamic jumps.

An `invoke` pushes a local return tag above the arguments. Its continuation
receives the results after `back` consumes that tag. Two-way returns need just
one conditional jump. A continuation containing only an unconditional
transfer can use its destination directly. Source labels remain addressable.
Source order assigns the tags, even when two calls in different modules
share a continuation. An `enter` calls a routine through another entry block,
which can supply an argument above the tag and then join the routine. All
entries of a routine share its tags and its return. A `tail` is an `enter`
whose continuation is a named block, for a caller with nothing left to do
after the call. All tails of a routine to the same block share one tag, so
they need just one arm of its return.

With two callers, tag 1 branches to its continuation and tag 0 can fall
through. An adjacent unconditional successor gets first choice of
fallthrough. Reordering callers can affect both of these costs. A jump
target below 256 takes one byte, so `assemble` and `image` accept a list
`hot` of the labels whose chains come first. It changes only the layout.
The linker uses lists, integer keys and bit sets so it also computes under
kernel reduction. Its ordered maps start empty and use only library inserts.
Layout and lowering share a label index. A packed permutation converts
original block indices to the final order. Named destinations remain
separate routines even across fallthroughs. This preserves a small body
for clients that select just one routine by its source name.
Use `grouped[...]` for lists and `ops[...]` for an instruction run. Both
preserve order and share list construction across definitions. Open this
namespace for the scoped notation. Ordinary lists also work.
-/

-- Keep temporary instruction lists local to each definition.
set_option compiler.extract_closed false

namespace Blanc.NativePilot.Blocks

open Blanc.NativePilot.Compiler Blanc.NativePilot.Compiler.Op

/-- Extract at most 32 bytes, most significant first. The argument
    is a word and a zero has no immediate bytes. -/
private def digits : Nat → Nat → Jaune.Bytes → Jaune.Bytes
  | 0, _, bs => bs
  | k+1, n, bs => if n == 0 then bs else digits k (n >>> 8) (n.toUInt8 :: bs)

/-- Minimal PUSH with a short path for the two most frequent widths.
    Use the low 256 bits for arbitrary Nat arguments. -/
def p (n : Nat) : Jaune.NextOp :=
  let bs := if n == 0 then [] else if n < 256 then [n.toUInt8]
    else if n < 65536 then [(n >>> 8).toUInt8, n.toUInt8]
    else digits 32 (n % 2^256) []
  if h : bs.length ≤ 32 then pushBytes bs h else pushU256 (Jaune.Nat.toU256 n)

/-- Most significant set bit of a nonzero word, using Osaka's CLZ. -/
def msb : Line := [.plain .clz, p 255, sub]

def low160 : Line := [p 96, shl, p 96, shr]
def low128 : Line := [p 128, shl, p 128, shr]

/-- Hash one mapping key while retaining the suffix already in [32,64). -/
def hashKey : Line :=
  [p 0, mstore, p 64, p 0, keccak256]

/-- [x,y] to [keccak(x || y)], top first. Owns memory [0,64). -/
def hashPair : Line :=
  [p 0, mstore, p 32, mstore, p 64, p 0, keccak256]

inductive Part where
  | ops (words : Line)
  | jnz (target : String)
  | go (target : String)
  | invoke (name : String)
  | enter (name entry : String)
  | tail (name entry target : String)
  | back (name : String)
  | halt (op : Jaune.HaltOp)

/-- Construct lists of instructions, parts and blocks in groups. This
    reduces compiler output by sharing the code that builds successive
    list nodes. The result is an ordinary list, in the original order. -/
@[noinline] private def prepend2 {α : Type} (a b : α) (rest : List α) : List α :=
  a :: b :: rest

@[noinline] private def prepend4 {α : Type} (a b c d : α) (rest : List α) : List α :=
  a :: b :: c :: d :: rest

@[noinline] private def prepend8 {α : Type} (a b c d e f g h : α) (rest : List α) : List α :=
  a :: b :: c :: d :: e :: f :: g :: h :: rest

scoped macro "grouped[" xs:term,* "]" : term => do
  let mut acc ← `([])
  let mut todo := xs.getElems.reverse.toList
  for _ in [:todo.length] do
    match todo with
    | h :: g :: f :: e :: d :: c :: b :: a :: rest =>
      acc ← `(prepend8 $a $b $c $d $e $f $g $h $acc)
      todo := rest
    | d :: c :: b :: a :: rest =>
      acc ← `(prepend4 $a $b $c $d $acc)
      todo := rest
    | b :: a :: rest =>
      acc ← `(prepend2 $a $b $acc)
      todo := rest
    | a :: rest =>
      acc ← `($a :: $acc)
      todo := rest
    | [] => break
  return acc

-- Short runs are common. Keep their entire Part constructors shared.
@[noinline] private def Part.ops1 (a : Jaune.NextOp) : Part :=
  .ops [a]

@[noinline] private def Part.ops2 (a b : Jaune.NextOp) : Part :=
  .ops [a, b]

@[noinline] private def Part.ops3 (a b c : Jaune.NextOp) : Part :=
  .ops [a, b, c]

scoped macro "ops[" xs:term,* "]" : term => do
  match xs.getElems.toList with
  | [a] => `(Part.ops1 $a)
  | [a, b] => `(Part.ops2 $a $b)
  | [a, b, c] => `(Part.ops3 $a $b $c)
  | _ => `(Part.ops grouped[$xs,*])

structure Block where
  name : String
  body : List Part

@[noinline] def b (name : String) (body : List Part) : Block := ⟨name, body⟩

/-- A straight-line block with one named successor. -/
@[noinline] def gotoBlock (name : String) (words : Line) (target : String) : Block :=
  b name [.ops words, .go target]

private def Part.target? : Part → Option String
  | .jnz dst | .go dst | .invoke dst | .enter _ dst | .tail _ dst _ => some dst
  | _ => none

private def Part.targets : Part → List String
  | .tail _ entry target => [entry, target]
  | x => x.target?.toList

/-- An injective base-256 numeral for the UTF-8 bytes. Starting at
    one distinguishes even a leading zero byte. Ordered maps over these
    keys keep assembly reducible in the kernel, with no string hashing or
    repeated decoding of character lists at every tree comparison. -/
private def packedName (s : String) : Nat :=
  s.toUTF8.data.toList.foldl (fun n x => (n <<< 8) + x.toNat) 1

/-- The reserved prefix is one ASCII byte. Reuse the same byte array
    as the key encoder and avoid character decoding in layout checks. -/
private def reserved (s : String) : Bool := s.toUTF8.data.toList.head? == some 36

/-- Preserve source order while omitting unused common routines. Check the
    reachable references before computing any PCs. -/
private def select (bs : List Block) : Except String (List Block) := do
  let indexed := bs.zipIdx
  let first :: _ := bs | throw "missing entry point"
  let mut index : Std.TreeMap.Raw Nat (Nat × Block) := {}
  for (x,idx) in indexed do
    -- Previous insertions were distinct. A duplicate leaves the size at idx.
    index := index.insert (packedName x.name) (idx, x)
    if x.name.toUTF8.data.toList.isEmpty || reserved x.name || index.size == idx then
      throw s!"empty, reserved or duplicate label '{x.name}'"
  -- Check each distinct reachable destination just once. Push the
  -- resolved block so a visit doesn't need to repeat the lookup.
  let mut pending := [first]
  -- Source indices are dense, with bit zero for the entry point.
  let mut seen : Nat := 1
  for _ in bs do
    let x :: rest := pending | break
    pending := rest
    for dst in x.body.flatMap Part.targets do
      let some (k,y) := index[packedName dst]? | throw s!"{x.name} refers to unbound label '{dst}'"
      if !seen.testBit k then
        seen := seen ||| (1 <<< k)
        pending := y :: pending
  return indexed.filterMap fun (x,i) => if seen.testBit i then some x else none

private def resumeLabel (fn : String) (n : Nat) : String := s!"$ret.{fn}:{n}"

/-- Resolve a return to one of the statically known continuations. For three
    or more callers the earlier arms pop the tag on arrival. The last two
    consume it in the branch itself, avoiding two POPs and a DUP. -/
private def dispatch (fn : String) (count : Nat) : Except String (List Part) := do
  if count == 0 then throw s!"no calls to {fn}"
  let dst := resumeLabel fn
  if count == 1 then return [.ops [pop], .go (dst 0)]
  if count == 2 then return [.jnz (dst 1), .go (dst 0)]
  let mut arms := []
  for i in [:count-2] do
    let test := if i == 0 then [dup 0, iszero] else [dup 0, p i, eq]
    arms := Part.jnz (dst i) :: Part.ops test :: arms
  return arms.reverse ++
    [.ops [p (count-1), xor], .jnz (dst (count-2)), .go (dst (count-1))]

private def Part.isCall : Part → Bool
  | .invoke _ | .enter _ _ | .tail _ _ _ | .back _ => true
  | _ => false

private abbrev Counts := Std.TreeMap.Raw Nat Nat

private def bump (m : Counts) (fn : String) : Counts :=
  let key := packedName fn
  m.insert key (m.getD key 0 + 1)

private def countPart (counts : Counts × Counts) : Part → Counts × Counts
  | .invoke fn | .enter fn _ => (bump counts.1 fn, counts.2)
  | .back fn => (counts.1, bump counts.2 fn)
  | _ => counts

/-- Calls that continue at the same block share a return tag. -/
private def tailKey (fn target : String) : Nat := packedName (fn ++ ">" ++ target)

private def countTails (bs : List Block) (counts : Counts) : Counts :=
  (bs.foldl (fun z x => x.body.foldl (fun z part => match part with
    | .tail fn _ target =>
      let key := tailKey fn target
      if z.1.contains key then z else (z.1.insert key 0, bump z.2 fn)
    | _ => z) z) ((({} : Counts), counts) : Counts × Counts)).2

private def expand (bs : List Block) : Except String (List Block) := do
  let (totals,returns) := bs.foldl (fun z x => x.body.foldl countPart z) ({}, {})
  let totals := countTails bs totals
  let mut tails : Counts := {}
  let mut shared : Std.TreeSet Nat := {}
  let mut ids : Counts := {}
  -- Prepend and reverse once. Kernel evaluation of repeated Array.push
  -- would append to a growing list for each instruction and each block.
  let mut out := []
  for x in bs do
    -- Blocks without calls or returns keep their original part lists.
    if !x.body.any Part.isCall then
      out := x :: out
      continue
    let mut name := x.name
    let mut acc := []
    for part in x.body do
      let call := match part with
        | .invoke fn => some (fn, fn)
        | .enter fn entry => some (fn, entry)
        | _ => none
      if let some (fn, entry) := call then
        let tag := ids.getD (packedName fn) 0
        ids := ids.insert (packedName fn) (tag + 1)
        out := b name (List.reverseAux acc [.ops [p tag], .go entry]) :: out
        name := resumeLabel fn tag
        acc := if tag + 2 < totals.getD (packedName fn) 0 then [.ops [pop]] else []
        continue
      match part with
      | .tail fn entry target =>
        let key := tailKey fn target
        if let some tag := tails[key]? then
          acc := .go entry :: .ops [p tag] :: acc
        else
          let tag := ids.getD (packedName fn) 0
          ids := ids.insert (packedName fn) (tag + 1)
          tails := tails.insert key tag
          out := b name (List.reverseAux acc [.ops [p tag], .go entry]) :: out
          name := resumeLabel fn tag
          acc := .go target ::
            if tag + 2 < totals.getD (packedName fn) 0 then [.ops [pop]] else []
      | .back fn =>
        let count := totals.getD (packedName fn) 0
        -- Share a multi-arm return among the exits of the same function.
        -- The first exit falls through. A one- or two-caller dispatch is
        -- small enough to inline at each exit.
        if count >= 3 && returns.getD (packedName fn) 0 >= 2 then
          let join := "$back." ++ fn
          if shared.contains (packedName fn) then
            acc := .go join :: acc
            continue
          shared := shared.insert (packedName fn)
          out := b name (List.reverseAux acc [.go join]) :: out
          name := join
          acc := []
        acc := List.reverseAux (← dispatch fn count) acc
      | other => acc := other :: acc
    out := b name acc.reverse :: out
  return out.reverse

/-- Add each continuation alias directly to the label index. This
    keeps the original block bodies and resolves each alias once per
    layout, even when several exits return through the same name. -/
private def labelIndex (indexed : List (Block × Nat)) (aliases : List (Nat × Nat)) :
    Std.TreeMap.Raw Nat (Nat × Block) :=
  let labels : Std.TreeMap.Raw Nat (Nat × Block) :=
    indexed.foldl (fun m pair => m.insert (packedName pair.1.name) (pair.2,pair.1)) {}
  aliases.foldl (fun m (key, target) =>
    match m[target]? with
    | some entry => m.insert key entry
    | none => m) labels

private def lower (labels : Std.TreeMap.Raw Nat (Nat × Block)) (perm width mask : Nat)
    (idx : Nat) (x : Block)
    (dests : Nat) : Except String (FuncOpt × Nat) := do
  let idOf (name : String) : Except String Nat :=
    match labels[packedName name]? with
    | some (k,_) => .ok ((perm >>> (k * width)) &&& mask)
    | none => .error s!"{x.name} misses target {name}"
  let term :: rest := x.body.reverse | throw s!"empty block {x.name}"
  let mut reached := dests
  let mut result ← match term with
    | .go name => do
      let k ← idOf name
      if k == idx + 1 then pure FuncOpt.fallthrough
      else
        reached := reached ||| (1 <<< k)
        pure (.call k)
    | .halt op => pure (FuncOpt.last op)
    | _ => throw s!"missing terminal transfer in {x.name}"
  for part in rest do
    match part with
    | .jnz dst =>
      let k ← idOf dst
      reached := reached ||| (1 <<< k)
      result := .jumpIf k result
    | .ops words => result := prependOpt words result
    | _ => throw s!"dead code after transfer in {x.name}"
  return (result, reached)

/-- Join chains of unconditional successors. Keep existing adjacent
    pairs first. Where several blocks could fall through to the same
    target, take the first remaining caller in source order. Only
    whole blocks move. Every transfer still names its original target.

    Keep the entry chain first. Order the others stably by descending
    external references per block. Frequently used targets get shorter
    table lookups in kernel reductions, and those below 256 use PUSH1.
    A nonempty list of labels replaces this rule. Each label takes the
    next place, after the blocks that fall through to it. The rest of its
    chain follows the last label, or returns to the other chains. -/
private def joinChains (hot : List String) (bs : List Block) (indexed : List (Block × Nat))
    (index : Std.TreeMap.Raw Nat (Nat × Block)) : List (Block × Nat) := Id.run do
  let n := bs.length
  -- A destination gets at most one reference per part. Give each
  -- counter enough bits even if all parts refer to a single label.
  let width := (bs.foldl (fun (s : Nat) (x : Block) => s + x.body.length) 0).log2 + 1
  let mask : Nat := (1 <<< width) - 1
  -- Reserve adjacent successors while counting references. Resolve
  -- other edges in source order once all such pairs are known.
  let mut refs : Nat := 0
  let mut incoming : Nat := 0
  let mut outgoing : Nat := 0
  let mut deferred := []
  for (x,i) in indexed do
    for part in x.body do
      let some dst := part.target? | continue
      let some (j,_) := index[packedName dst]? | continue
      refs := refs + (1 <<< (j * width))
      if let .go _ := part then
        if j == i + 1 then
          incoming := incoming ||| (1 <<< j)
          outgoing := outgoing ||| (1 <<< i)
        else
          deferred := (i,j) :: deferred
  for (i,j) in deferred.reverse do
    if j == 0 || incoming.testBit j then continue
    incoming := incoming ||| (1 <<< j)
    outgoing := outgoing ||| (1 <<< i)
  -- Roots first. Remaining components are cycles, broken at their
  -- first source label. At most one edge per component is lost here.
  let mut seen : Nat := 0
  let mut chains : List (Nat × List (Block × Nat)) := []
  for roots in [true, false] do
    for (start,idx) in indexed do
      if roots && incoming.testBit idx then continue
      if seen.testBit idx then continue
      let mut i := idx
      let mut x := start
      let mut out := []
      let mut score := 0
      for _ in bs do
        if seen.testBit i then break
        seen := seen ||| (1 <<< i)
        out := (x,i) :: out
        score := score + ((refs >>> (i * width)) &&& mask)
        if !outgoing.testBit i then break
        let some (.go dst) := x.body.getLast? | break
        let some (j,y) := index[packedName dst]? | break
        i := j
        x := y
      -- The internal fallthroughs contribute no references.
      chains := (score - (out.length - 1), out.reverse) :: chains
  let (_, head) :: tail := chains.reverse | return []
  if !hot.isEmpty then
    let mut front := head
    let mut next := []
    let mut pool := tail.map Prod.snd
    for label in hot do
      let named : Block × Nat → Bool := fun (x,_) => packedName x.name == packedName label
      let rest := next :: pool
      let chain := (rest.find? (·.any named)).getD []
      let cut := chain.findIdx named + 1
      front := front ++ chain.take cut
      next := chain.drop cut
      pool := rest.filter (!·.any named)
    return front ++ next ++ pool.flatten
  -- If two densities a/b, c/d differ, the gap is at least 1/(b*d).
  -- Thus scaling by the square of the block count before truncation
  -- separates all distinct densities. This also keeps ranking reducible
  -- in the kernel. Bucket in reverse order and prepend in ascending rank
  -- to preserve the original order inside a tie.
  let scale := n * n
  let mut byRank : Std.TreeMap.Raw Nat (List (List (Block × Nat))) := {}
  for (score, chain) in tail do
    let k := score * scale / chain.length
    byRank := byRank.insert k (chain :: byRank.getD k [])
  return head ++ byRank.foldl (fun out _ chains =>
    chains.foldl (fun rest chain => chain ++ rest) out) []

/-- Include a JUMPDEST only where some transfer needs one. -/
def link (source : List Block) (hot : List String := []) : Except String (List String × ProgOpt) := do
  let expanded ← expand (← select source)
  -- A generated continuation whose entire body is a transfer to an ordinary
  -- source label can reuse that target directly. Never chain aliases.
  let mut aliases := []
  let mut drops : Std.TreeMap.Raw Nat String := {}
  let mut kept := []
  for x in expanded do
    if !reserved x.name then
      kept := x :: kept
      continue
    if let [.go dst] := x.body then
      if !reserved dst then
        aliases := (packedName x.name, packedName dst) :: aliases
        continue
    -- An early return arm consumes its tag before continuing. Several
    -- subroutines can resume at the same label, for example both swap
    -- deltas. Keep exactly one shared POP followed by that transfer.
    if let [.ops [.plain .pop], .go dst] := x.body then
      if !reserved dst then
        if let some shared := drops[packedName dst]? then
          aliases := (packedName x.name, packedName shared) :: aliases
          continue
        drops := drops.insert (packedName dst) x.name
    kept := x :: kept
  let source := kept.reverse
  let indexed := source.zipIdx
  let labels := labelIndex indexed aliases
  let order := joinChains hot source indexed labels
  -- Source indices survive layout. A packed permutation maps them to
  -- final routine indices without building a second label tree.
  -- Each index is strictly smaller than the number of retained blocks.
  let width := source.length.log2 + 1
  let mask := (1 <<< width) - 1
  let (perm,_) := order.foldl (fun ((bits,next) : Nat × Nat) (_,i) =>
    (bits ||| (next <<< (i * width)), next + 1)) (0,0)
  -- Resolve and record each destination together. Fallthrough alone
  -- doesn't require a JUMPDEST at the following routine.
  -- A set bit at index i means that routine i needs the header.
  let mut dests : Nat := 0
  let mut bodies := []
  let mut offset := 0
  for (x,_) in order do
    let (f, reached) ← lower labels perm width mask offset x dests
    bodies := f :: bodies
    dests := reached
    offset := offset + 1
  -- List.mapIdx builds an Array by repeated push, which is quadratic
  -- when reduced by the kernel. Use the recursive list index here too.
  let routines := bodies.reverse.zipIdx.map fun (f,idx) => RoutineOpt.mk f (dests.testBit idx)
  return (order.map (fun x => x.1.name), ⟨routines⟩)

def assemble (bs : List Block) (hot : List String := []) : Except String ProgOpt :=
  (link bs hot).map Prod.snd

def image (bs : List Block) (hot : List String := []) : Except String Jaune.Bytes := do
  let prog ← assemble bs hot
  let some bs := prog.compile | throw "native compiler rejected layout"
  return bs

/-- The image of blocks that assemble to a program with the given bytes. -/
theorem image_of_compile {bs : List Block} {hot : List String} {prog : ProgOpt}
    {code : Jaune.Bytes} (linked : assemble bs hot = .ok prog)
    (compiled : prog.compile = some code) : image bs hot = .ok code := by
  simp only [image, linked, compiled, bind, Except.bind, pure, Except.pure]

/-- A program expression that yields bytes when compiled is not an error. -/
theorem ok_of_compile {p : Except String ProgOpt} {code : Jaune.Bytes}
    (h : p.toOption.bind ProgOpt.compile = some code) :
    p = .ok (p.toOption.getD ⟨[]⟩) ∧ (p.toOption.getD ⟨[]⟩).compile = some code := by
  cases p with
  | error e => cases h
  | ok p => exact ⟨rfl, h⟩

/-- CODESIZE locates the emitted runtime immediately following the
    initializer. Retain the length for RETURN across the copy.
    Only the supplied setup can affect storage or logs. -/
private def initializeImage (code : Jaune.Bytes) (guardLine setup : Line)
    (start : Nat) (finish : Line) : Except String Jaune.Bytes := do
  let n := code.length
  if n == 0 || n > 24576 then throw "invalid runtime length"
  let init ← image [
    b "init" [
      .ops guardLine, .jnz "refuse",
      .ops (setup ++ [p n, dup 0, dup 0, codesize, sub, p start, codecopy] ++ finish ++ [p start]),
      .halt .return_],
    b "refuse" [.ops [p 0, p 0], .halt .revert]]
  if init.length + n > 49152 then throw "oversized initcode"
  return init ++ code

/-- Native initcode specialized for a known address. Reject value and
    check the intended address before any constructor effects. -/
def creationImage (target : Nat) (setup : Line) (runtime : List Block) :
    Except String Jaune.Bytes := do
  if target >= 2^160 then throw "invalid contract address"
  initializeImage (← image runtime) [callvalue, address, p target, xor, Op.or] setup 0 []

/-- A full-width address immediate to be replaced at creation. -/
def selfPlaceholder : Nat := 2^160 - 1

/-- Native initcode for CREATE and CREATE2. The named routine starts
    with a PUSH20 of selfPlaceholder. Its location comes from the same
    solved table used by the checked compiler. No pattern search.

    Copy the runtime to byte 12. A word starting at the PC of the first
    immediate byte then covers exactly twelve preceding bytes and the
    twenty address bytes. Keep the prefix and install ADDRESS. -/
def creationAtSelf (setup : Line) (runtime : List Block) (label : String) :
    Except String Jaune.Bytes := do
  let (names, prog) ← link runtime
  let some code := prog.compile | throw "native compiler rejected layout"
  let some idx := names.idxOf? label | throw s!"missing self label {label}"
  let some (pc, dest) := (solveTable prog.routines)[idx]? | throw "missing self PC"
  let op := pc + (if dest then 1 else 0)
  if (code.drop op).take 21 != NextOp.toBytes (p selfPlaceholder) then
    throw s!"expected a self placeholder at {label}"
  let ptr := op + 1
  initializeImage code [callvalue] setup 12
    [p ptr, mload, p 160, shr, p 160, shl, address, Op.or, p ptr, mstore]

end Blanc.NativePilot.Blocks
