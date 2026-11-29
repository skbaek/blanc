#!/usr/bin/env python3
"""Store-key annotations for the Uniswap v4 PoolManager `swap` entry (untrusted producer).

Mirrors `Blanc/Lift/StoreKeys.lean` (`kNext`, `checkK`, `entriesK`): an abstract interpretation
of the lift certificate's trees over symbolic words (unknown, constant, ghost base + constant,
constant mask, signextend, mapping hash) and the two scratch words at 0x00 and 0x20. It infers
one abstract state per reached entry by a fixpoint (joining to unknown where call sites differ)
and emits them, with the swap run's start tree, start state and the store keys it met, as
`Blanc/Lift/UniswapV4/PoolManager/SwapKeyAnn.lean`.

Nothing here is trusted: the Lean kernel decides `Keys.entriesK` and `Keys.checkK` over the
emitted data (`SwapStores.lean`), so a wrong annotation is a failed build, never a wrong theorem.

Two runs are emitted:
* `swapAnn`: from the instruction after the pool id's `KECCAK256` in `c236` (tree `t_0609_c236`),
  the pool id being the ghost base (`.base 0`);
* `swapEntryAnn`: from the `c236` entry with an unknown one-word frame (for transient stores).

Interface (as `lift.py --registry` calls an annotation producer, row key `sk`):
  storekeys/swap_keys.py --registry scripts/lift/certificates.json --row ID --namespace NS
                         --ann-out FILE
`--check` compares with the committed file named by the row instead of writing.
"""

import argparse
import json
import re
import sys
from pathlib import Path

sys.setrecursionlimit(100000)
ROOT = Path(__file__).resolve().parents[3]

raw = {}
entries = []


def load_cert(src):
    raw.clear(); entries.clear(); trees.clear()
    for m in re.finditer(r'^def (t_\w+) : SFunc := (.*)$', src, re.M):
        raw[m.group(1)] = m.group(2)
    for m in re.finditer(r'\(⟨(0x[0-9a-f]+), \[(.*?)\], (\d+)⟩, (t_\w+)\)', src):
        fr = m.group(2)
        n = 0 if fr.strip() == '' else len(re.findall(r'\.unk|\.ret|\.const', fr))
        entries.append(dict(pc=int(m.group(1), 16), flen=n, rets=int(m.group(3)), root=m.group(4)))

tok_re=re.compile(r'\(by decide\)|\[[^\]]*\]|\(|\)|[^\s()\[\]]+')
def toks(s): return [t for t in tok_re.findall(s) if t!='(by decide)']
class P:
    def __init__(s,ts): s.ts=ts; s.i=0
    def peek(s): return s.ts[s.i]
    def nx(s): t=s.ts[s.i]; s.i+=1; return t
def parse_op(p):
    t=p.nx()
    if t=='(':
        h=p.nx()
        if h=='.push':
            bs=p.nx(); p.nx()  # ')'
            vals=[int(x,16) for x in re.findall(r'0x[0-9a-f]+',bs)]
            v=0
            for b in vals: v=v*256+b
            return ('push',v)
        if h=='.plain':
            t2=p.nx()
            if t2=='(':
                nm=p.nx(); k=int(p.nx()); p.nx(); p.nx()
                return (nm[1:],k)
            p.nx(); return (t2[1:],None)
        if h=='.message':
            t2=p.nx(); p.nx(); return (t2[1:],None)
    raise Exception('op '+t)
def parse(p):
    t=p.nx()
    if t=='.ret': return ('ret',)
    if t=='.undefined': return ('undef',)
    if t.startswith('t_'): return ('ref',t)
    assert t=='(',t
    h=p.nx()
    if h=='.next': op=parse_op(p); f=parse(p); p.nx(); return ('next',op,f)
    if h=='.dest': f=parse(p); p.nx(); return ('dest',f)
    if h=='.branch': f=parse(p); g=parse(p); p.nx(); return ('branch',f,g)
    if h=='.branchTo': f=parse(p); k=int(p.nx()); p.nx(); return ('branchTo',f,k)
    if h=='.jump': k=int(p.nx()); p.nx(); return ('jump',k)
    if h=='.callNext': k=int(p.nx()); f=parse(p); p.nx(); return ('callNext',k,f)
    if h=='.last': l=p.nx(); p.nx(); return ('last',l[1:])
    if h=='.pcAt': k=int(p.nx()); f=parse(p); p.nx(); return ('pcAt',k,f)
    raise Exception(h)
trees={}
def tree(name):
    if name not in trees: trees[name]=parse(P(toks(raw[name])))
    return trees[name]
def deref(t): return tree(t[1]) if t[0]=='ref' else t
ARITY={'add':2,'and':2,'iszero':1,'sub':2,'signextend':2,'shr':2,'eq':2,'mul':2,'slt':2,'or':2,'shl':2,'gt':2,'lt':2,'div':2,'sar':2,'sgt':2,'xor':2,'sdiv':2,'smod':2,'mod':2,'byte':2,'not':1,'mulmod':3,
'mload':1,'sload':1,'tload':1,'calldataload':1,'keccak256':2,
'caller':0,'calldatasize':0,'callvalue':0,'returndatasize':0,'gas':0,'address':0,'selfbalance':0}
NOPUSH={'mstore':2,'pop':1,'sstore':2,'tstore':2,'returndatacopy':3,'mcopy':3,'calldatacopy':3}
MSG={'call':7,'staticcall':6}
MEMWRITE={'mstore','returndatacopy','mcopy','calldatacopy','call','staticcall'}

M=2**256
TOP=('top',)
STRUCT=[False]
def join(a,b):
    if a==b: return a
    if STRUCT[0]:
        # `SVal.le` is structural: join under a mask, a `signextend` or a hash of the same offset
        if a[0]==b[0]=='andc' and a[2]==b[2]: return ('andc',join(a[1],b[1]),a[2])
        if a[0]==b[0]=='sext' and a[2]==b[2]: return ('sext',join(a[1],b[1]),a[2])
        if a[0]==b[0]=='hash' and a[3]==b[3]: return ('hash',join(a[1],b[1]),join(a[2],b[2]),a[3])
    return TOP
def eqv(x,y):
    """`eqV`: decided for two constants, and for a constant against a word known to differ."""
    if x[0]=='const' and y[0]=='const': return ('const',1 if x[1]==y[1] else 0)
    if x[0]=='const' and y[0]=='nein' and x[1] in y[1]: return ('const',0)
    if x[0]=='nein' and y[0]=='const' and y[1] in x[1]: return ('const',0)
    return TOP
def jstate(s,t):
    assert len(s[0])==len(t[0]),(len(s[0]),len(t[0]))
    return (tuple(join(x,y) for x,y in zip(s[0],t[0])),join(s[1],t[1]),join(s[2],t[2]))
def add(x,y):
    if x[0]=='const' and y[0]=='const': return ('const',(x[1]+y[1])%M)
    if x[0]=='const': x,y=y,x
    if y[0]=='const':
        if x[0]=='base': return ('base',(x[1]+y[1])%M)
        if x[0]=='hash': return ('hash',x[1],x[2],(x[3]+y[1])%M)
    return TOP
def band(x,y):
    if x[0]=='const' and y[0]=='const': return ('const',x[1]&y[1])
    if x[0]=='const': return ('andc',y,x[1])
    if y[0]=='const': return ('andc',x,y[1])
    return TOP
CAP=[]; ann={}; work=[]; stores=[]; fails=[]
def setann(k,st):
    if k in ann:
        n=jstate(ann[k],st)
        if n==ann[k]: return
        ann[k]=n
    else: ann[k]=st
    work.append(k)
def run(t,st,ctx,special=None):
    while True:
        t=deref(t); stk,m0,m1=st
        tag=t[0]
        if tag=='next':
            op=t[1]; nm=op[0]
            if nm=='push': st=((('const',op[1]),)+stk,m0,m1)
            elif nm=='dup':
                i=op[1]; assert i<len(stk),('dup',ctx); st=((stk[i],)+stk,m0,m1)
            elif nm=='swap':
                i=op[1]; assert i+1<len(stk),('swap',ctx); l=list(stk); l[0],l[i+1]=l[i+1],l[0]; st=(tuple(l),m0,m1)
            elif nm in ('sstore','tstore'):
                stores.append((nm,ctx,stk[0])); st=(stk[2:],m0,m1)
            elif nm=='add': st=((add(stk[0],stk[1]),)+stk[2:],m0,m1)
            elif nm=='signextend': st=(((('sext',stk[1],stk[0][1]) if stk[0][0]=='const' else TOP),)+stk[2:],m0,m1)
            elif nm=='eq': st=((eqv(stk[0],stk[1]),)+stk[2:],m0,m1)
            elif nm=='and': st=((band(stk[0],stk[1]),)+stk[2:],m0,m1)
            elif nm=='keccak256':
                if special and special(t): r=('base',0)
                elif stk[0]==('const',0) and stk[1]==('const',0x40): r=('hash',m0,m1,0)
                else: r=TOP
                st=((r,)+stk[2:],m0,m1)
                if special and special(t): CAP.append(st)
            elif nm=='mstore':
                o,v=stk[0],stk[1]
                if o==('const',0): m0=v
                elif o==('const',0x20): m1=v
                elif o[0]=='const' and o[1]>=0x40: pass
                else: m0=m1=TOP
                st=(stk[2:],m0,m1)
            elif nm=='log': st=(stk[op[1]+2:],m0,m1)
            elif nm in NOPUSH: st=(stk[NOPUSH[nm]:],TOP if nm in MEMWRITE else m0,TOP if nm in MEMWRITE else m1)
            elif nm in MSG: st=((TOP,)+stk[MSG[nm]:],TOP,TOP)
            elif nm in ARITY:
                n=ARITY[nm]; assert n<=len(stk),(nm,ctx); st=((TOP,)+stk[n:],m0,m1)
            else: raise Exception(nm)
            t=t[2]
        elif tag=='dest': t=t[1]
        elif tag=='pcAt': st=((TOP,)+stk,m0,m1); t=t[2]
        elif tag=='branch':
            c=stk[1]; s2=(stk[2:],m0,m1)
            if c[0]=='const':
                t = t[2] if c[1]!=0 else t[1]; st=s2
            else:
                run(t[2],s2,ctx,special); t=t[1]; st=s2
        elif tag=='branchTo':
            c=stk[1]; s2=(stk[2:],m0,m1)
            if not(c[0]=='const' and c[1]==0): setann(t[2],s2)
            if c[0]=='const' and c[1]!=0: return
            t=t[1]; st=s2
        elif tag=='jump': setann(t[1],(stk[1:],m0,m1)); return
        elif tag=='callNext':
            k=t[1]; a=stk[1:]; e=entries[k]
            setann(k,(a[:e['flen']],m0,m1))
            st=((TOP,)*e['rets']+a[e['flen']:],TOP,TOP); t=t[2]
        else: return
def go(start_tree,start_state,special=None):
    run(start_tree,start_state,'start',special)
    while work:
        k=work.pop()
        run(('ref',entries[k]['root']),ann[k],k,special)


def lv(v):
    if v[0] == 'top': return '.top'
    if v[0] == 'const': return '(.const (Nat.toU256 0x%x))' % v[1]
    if v[0] == 'base': return '(.base (Nat.toU256 0x%x))' % v[1]
    if v[0] == 'andc': return '(.andc %s (Nat.toU256 0x%x))' % (lv(v[1]), v[2])
    if v[0] == 'sext': return '(.sext %s (Nat.toU256 0x%x))' % (lv(v[1]), v[2])
    if v[0] == 'hash': return '(.hash %s %s (Nat.toU256 0x%x))' % (lv(v[1]), lv(v[2]), v[3])
    if v[0] == 'nein': return '(.nein [%s])' % ', '.join('Nat.toU256 0x%x' % c for c in v[1])
    raise ValueError(v)


def ls(st):
    return '⟨[%s], %s, %s⟩' % (', '.join(lv(x) for x in st[0]), lv(st[1]), lv(st[2]))


PREFIX = '(.next (.push [0xa0] (by decide)) (.next (.plain (.dup 2)) (.next (.plain .keccak256) '

TEMPLATE = '''import Blanc.Lift.StoreKeys
import Blanc.Lift.UniswapV4.PoolManager.Lift

/-! GENERATED by scripts/lift/storekeys/swap_keys.py (registered in scripts/lift/certificates.json,
row `uniswap-v4-pool-manager`, key `sk`) -- do not edit. The producer is untrusted;
`Keys.entriesK` and `Keys.checkK` check it by kernel evaluation (`SwapStores.lean`): the per-entry
annotation of the `swap` entry's run from the pool id (`c236`, pc `0x609`), the store keys it
accepts, and the annotation of the run from the entry itself. -/

namespace %(ns)s

open Jaune Blanc.Lift Blanc.Lift.Keys

/-- The run of `swap` (`c236`) from the instruction after the pool id's `KECCAK256`. -/
def swapTail : SFunc := %(tail)s

/-- The abstract state there: the pool id is the ghost base. -/
def swapStart : KState := %(start)s

/-- Accepted `SSTORE` keys. -/
def okSList : List SVal := [
%(okS)s]

/-- Accepted `TSTORE` keys. -/
def okTList : List SVal := [
%(okT)s]

def swapAnn : List (Option KState) := [
%(ann)s
]

/-- The annotation of the `swap` entry's run from its entry (`c236`, pc `0x4ff`) with an unknown
one-word frame, for its transient stores. -/
def swapEntryAnn : List (Option KState) := [
%(ann2)s
]

/-- The dispatcher (`c0`) from the instruction after the selector's `SHR` (tree `t_0012_c0`). -/
def dispatchTail : SFunc := %(dtail)s

/-- The abstract state there: the selector is `swap`'s. -/
def dispatchStart : KState := %(dstart)s

/-- The annotation of the dispatcher's run with `swap`'s selector, for its transient stores. -/
def swapDispatchAnn : List (Option KState) := [
%(ann3)s
]

end %(ns)s
'''


def render(cert_src, ns):
    load_cert(cert_src)
    global CAP
    t = tree('t_0609_c236')
    k1 = t[2][2]
    assert k1[0] == 'next' and k1[1][0] == 'keccak256'
    reset()
    go(('ref', 't_04ff_c236'), ((TOP,), TOP, TOP), lambda n: n is k1)
    assert len(set(CAP)) == 1, CAP
    start = CAP[0]
    reset()
    go(k1[2], start)
    n = len(entries)
    annl = [('  some ' + ls(ann[k]) if k in ann else '  none') for k in range(n)]
    okS = sorted(set(lv(k) for nm, c, k in stores if nm == 'sstore'))
    okT = sorted(set(lv(k) for nm, c, k in stores if nm == 'tstore'))
    reset()
    go(('ref', 't_04ff_c236'), ((TOP,), TOP, TOP))
    annl2 = [('  some ' + ls(ann[k]) if k in ann else '  none') for k in range(n)]
    okT2 = sorted(set(lv(k) for nm, c, k in stores if nm == 'tstore'))
    assert okT2 == okT, okT2
    dpre = ('(.dest (.next (.push [] (by decide)) (.next (.plain .calldataload) '
            '(.next (.push [0xe0] (by decide)) (.next (.plain .shr) ')
    dtxt = raw['t_0012_c0']
    assert dtxt.startswith(dpre) and dtxt.endswith(')))))')
    d = tree('t_0012_c0')
    dshr = d[1][2][2][2]
    assert dshr[0] == 'next' and dshr[1][0] == 'shr'
    dstart = ((('const', 0xf3cd914c), TOP), TOP, TOP)
    reset()
    go(dshr[2], dstart)
    annl3 = [('  some ' + ls(ann[k]) if k in ann else '  none') for k in range(n)]
    okT3 = sorted(set(lv(k) for nm, c, k in stores if nm == 'tstore'))
    assert set(okT3) <= set(okT), okT3
    txt = raw['t_0609_c236']
    assert txt.startswith(PREFIX)
    return TEMPLATE % dict(ns=ns, tail=txt[len(PREFIX):-3], start=ls(start),
                           okS=',\n'.join('  ' + x for x in okS), okT=',\n'.join('  ' + x for x in okT),
                           ann=',\n'.join(annl), ann2=',\n'.join(annl2),
                           dtail=dtxt[len(dpre):-5], dstart=ls(dstart), ann3=',\n'.join(annl3))


# ---------------------------------------------------------------------------
# The lock flag (`Keys.checkL`, `Keys.entriesL`): the same abstraction with two bits about the
# manager's transient word at `Lock.IS_UNLOCKED_SLOT`: `lk` (it is zero) and `same` (it is its
# value at the current internal function's entry). Mirrors `lNext` and `checkL` exactly.

LOCK_SLOT = 0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23


def kstep(op, st):
    """`kNext` on (stack, m0, m1), as `run` does it."""
    stk, m0, m1 = st
    nm = op[0]
    if nm == 'push': return ((('const', op[1]),) + stk, m0, m1)
    if nm == 'dup':
        assert op[1] < len(stk); return ((stk[op[1]],) + stk, m0, m1)
    if nm == 'swap':
        i = op[1]; assert i + 1 < len(stk); l = list(stk); l[0], l[i + 1] = l[i + 1], l[0]
        return (tuple(l), m0, m1)
    if nm in ('sstore', 'tstore'): return (stk[2:], m0, m1)
    if nm == 'add': return ((add(stk[0], stk[1]),) + stk[2:], m0, m1)
    if nm == 'signextend':
        return (((('sext', stk[1], stk[0][1]) if stk[0][0] == 'const' else TOP),) + stk[2:], m0, m1)
    if nm == 'eq': return ((eqv(stk[0], stk[1]),) + stk[2:], m0, m1)
    if nm == 'and': return ((band(stk[0], stk[1]),) + stk[2:], m0, m1)
    if nm == 'keccak256':
        r = ('hash', m0, m1, 0) if stk[0] == ('const', 0) and stk[1] == ('const', 0x40) else TOP
        return ((r,) + stk[2:], m0, m1)
    if nm == 'mstore':
        o, v = stk[0], stk[1]
        if o == ('const', 0): m0 = v
        elif o == ('const', 0x20): m1 = v
        elif o[0] == 'const' and o[1] >= 0x40: pass
        else: m0 = m1 = TOP
        return (stk[2:], m0, m1)
    if nm == 'log': return (stk[op[1] + 2:], m0, m1)
    if nm in NOPUSH:
        return (stk[NOPUSH[nm]:], TOP if nm in MEMWRITE else m0, TOP if nm in MEMWRITE else m1)
    if nm in MSG: return ((TOP,) + stk[MSG[nm]:], TOP, TOP)
    if nm in ARITY:
        assert ARITY[nm] <= len(stk); return ((TOP,) + stk[ARITY[nm]:], m0, m1)
    raise Exception(nm)


def lstep(op, st):
    """`lNext`: (stack, m0, m1, lk, same)."""
    stk, m0, m1, lk, same = st
    nm = op[0]
    k = kstep(op, (stk, m0, m1))
    if nm == 'tstore':
        key, v = stk[0], stk[1]
        ne = key[0] == 'const' and key[1] != LOCK_SLOT
        return k + (((key == ('const', LOCK_SLOT) and v == ('const', 0)) or (ne and lk)), ne and same)
    if nm == 'tload':
        if stk[0] == ('const', LOCK_SLOT) and lk: k = ((('const', 0),) + k[0][1:], k[1], k[2])
        return k + (lk, same)
    if nm == 'iszero' and stk[0][0] == 'const':
        k = ((('const', 1 if stk[0][1] == 0 else 0),) + k[0][1:], k[1], k[2])
        return k + (lk, same)
    if nm in MSG: return k + (lk, lk and same)
    return k + (lk, same)


LFAILS = []


def ljoin(s, t):
    assert len(s[0]) == len(t[0]), (len(s[0]), len(t[0]))
    return (tuple(join(x, y) for x, y in zip(s[0], t[0])), join(s[1], t[1]), join(s[2], t[2]),
            s[3] and t[3], s[4] and t[4])


def setlann(k, st):
    if k in ann:
        n = ljoin(ann[k], st)
        if n == ann[k]: return
        ann[k] = n
    else: ann[k] = st
    work.append(k)


def lrun(t, st, ctx):
    while True:
        t = deref(t); stk, m0, m1, lk, same = st
        tag = t[0]
        if tag == 'next':
            st = lstep(t[1], st); t = t[2]
        elif tag == 'dest': t = t[1]
        elif tag == 'pcAt': st = ((TOP,) + stk, m0, m1, lk, same); t = t[2]
        elif tag == 'branch':
            c = stk[1]; s2 = (stk[2:], m0, m1, lk, same)
            if c[0] == 'const':
                t = t[2] if c[1] != 0 else t[1]; st = s2
            else:
                lrun(t[2], s2, ctx); t = t[1]; st = s2
        elif tag == 'branchTo':
            c = stk[1]; s2 = (stk[2:], m0, m1, lk, same)
            if not (c[0] == 'const' and c[1] == 0): setlann(t[2], s2)
            if c[0] == 'const' and c[1] != 0: return
            t = t[1]; st = s2
        elif tag == 'jump': setlann(t[1], (stk[1:], m0, m1, lk, same)); return
        elif tag == 'callNext':
            k = t[1]; a = stk[1:]; e = entries[k]
            setlann(k, (a[:e['flen']], m0, m1, lk, True))
            st = ((TOP,) * e['rets'] + a[e['flen']:], TOP, TOP, lk, same); t = t[2]
        elif tag == 'ret':
            if not same: LFAILS.append(('ret', ctx))
            return
        elif tag == 'last':
            if not lk and t[1] != 'revert': LFAILS.append(('last', ctx, t[1]))
            return
        else: return


def lls(st):
    return '⟨%s, %s, %s⟩' % (ls(st[:3]), 'true' if st[3] else 'false', 'true' if st[4] else 'false')


LOCK_TEMPLATE = '''import Blanc.Lift.StoreKeys
import Blanc.Lift.UniswapV4.PoolManager.Lift

/-! GENERATED by scripts/lift/storekeys/swap_keys.py (registered in scripts/lift/certificates.json,
row `uniswap-v4-pool-manager`, key `sk`, `check_dir`) -- do not edit. The producer is untrusted;
the kernel decides `Keys.entriesL` and `Keys.checkL` over this data. It is the lock-flag annotation
of the whole manager from its entry (`c0`, pc `0`) with the flag `Lock.IS_UNLOCKED_SLOT` zero:
%(reached)d of the certificate's %(n)d entries are reached (every function guarded by "revert unless
unlocked" is pruned). -/

namespace %(ns)s

open Jaune Blanc.Lift Blanc.Lift.Keys

/-- `Lock.IS_UNLOCKED_SLOT`. -/
def lockSlot : U256 := Nat.toU256 0x%(slot)x

/-- The frame's start: an empty stack, the flag zero and unchanged. -/
def lockStart : LState := ⟨⟨[], .top, .top⟩, true, true⟩

def lockAnn : List (Option LState) := [
%(ann)s
]

theorem lockAnn_ok : entriesL cert.prog cert.entries lockAnn lockSlot = true := by
  decide +kernel

theorem lockStart_ok : checkL cert.entries lockAnn lockSlot lockStart t_0000_c0 = true := by
  decide +kernel

end %(ns)s
'''


def render_lock(ns):
    reset(); LFAILS.clear()
    lrun(('ref', 't_0000_c0'), ((), TOP, TOP, True, True), 'start')
    while work:
        k = work.pop()
        lrun(('ref', entries[k]['root']), ann[k], k)
    assert not LFAILS, LFAILS
    n = len(entries)
    annl = [('  some ' + lls(ann[k]) if k in ann else '  none') for k in range(n)]
    return LOCK_TEMPLATE % dict(ns=ns, slot=LOCK_SLOT, ann=',\n'.join(annl), reached=len(ann), n=n)


# ---------------------------------------------------------------------------
# Every entry (`Keys.entriesK`/`checkK` with the structural `SVal.le`): the dispatcher from the
# selector on, for every selector but `modifyLiquidity`'s and `unlock`'s (`.nein`), and for each
# of those two. The key tests are `attrS`/`attrT` of the generated module.

SEL_ML = 0x5a6bcfda
SEL_UNLOCK = 0x48c89491
COUNT_SLOT = 0x7d4b3164c6e45b97e7d87b7125a44c5828d005af88f9d751cfd78729c5d99a0b
CURRENCY_SLOT = 0x27e098c505d44ec3574004bca052aabf76bd35004c182099d8c575fb238593b9
RESERVES_SLOT = 0x1e0745a7db1623981f0b2a5d4232364c00787266eb75ad546f190e6cebe9bd95


def attr_s(v):
    return (v[0] == 'const' and v[1] < 7) or (v[0] == 'hash' and v[3] < 8)


def attr_t(v, lock):
    if v[0] == 'const':
        return v[1] in (COUNT_SLOT, CURRENCY_SLOT, RESERVES_SLOT) or (lock and v[1] == LOCK_SLOT)
    return v[0] == 'hash' and v[3] == 0


def manager_run(dstart, okS, okT):
    d = tree('t_0012_c0')
    dshr = d[1][2][2][2]
    reset()
    STRUCT[0] = True
    try:
        go(dshr[2], dstart)
        go(('ref', 't_000f_c0'), ((TOP,), TOP, TOP))
    finally:
        STRUCT[0] = False
    bad = [(nm, c, lv(k)) for nm, c, k in stores
           if not (okS(k) if nm == 'sstore' else okT(k))]
    assert not bad, bad
    n = len(entries)
    return [('  some ' + ls(ann[k]) if k in ann else '  none') for k in range(n)], len(ann)


MANAGER_TEMPLATE = '''import Blanc.Lift.StoreKeys
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyAnn

/-! GENERATED by scripts/lift/storekeys/swap_keys.py (registered in scripts/lift/certificates.json,
row `uniswap-v4-pool-manager`, key `sk`, `check_dir`) -- do not edit. The producer is untrusted;
the kernel decides `Keys.entriesK` and `Keys.checkK` over this data. The store-key annotations of
the dispatcher's run from the selector (`dispatchTail`) for every entry: every selector but
`modifyLiquidity`'s (`0x5a6bcfda`) and `unlock`'s (`0x48c89491`) (`mgrAnn`, %(nA)d entries
reached), `unlock`'s (`unlockAnn`, %(nU)d) and `modifyLiquidity`'s (`mlAnn`, %(nM)d), each with its
key tests. -/

namespace %(ns)s

open Jaune Blanc.Lift Blanc.Lift.Keys

/-- The transient constants other than the lock flag: `NonzeroDeltaCount`, `Currency`,
`ReservesOf` (`keccak256(name) - 1`). -/
def transientConsts : List U256 := [Nat.toU256 0x%(count)x,
  Nat.toU256 0x%(currency)x,
  Nat.toU256 0x%(reserves)x]

/-- `SSTORE` keys: a plain slot (`0` to `6`), or a mapping hash at a record offset below 8. -/
def attrS : SVal → Bool
  | .const v => decide (v.toNat < 7)
  | .hash _ _ d => decide (d.toNat < 8)
  | _ => false

/-- `TSTORE` keys: a transient constant (the lock flag `lockSlot'` only when `lock`), or a mapping
hash at offset 0. -/
def attrT (lock : Bool) : SVal → Bool
  | .const v => transientConsts.contains v || (lock && v == lockSlot')
  | .hash _ _ d => d == 0
  | _ => false
where
  /-- `Lock.IS_UNLOCKED_SLOT`. -/
  lockSlot' : U256 := Nat.toU256 0x%(lock)x

/-- Every `SSTORE` key (`modifyLiquidity`'s are not checked). -/
def anyKeyS (_ : SVal) : Bool := true

/-- The dispatcher's start for every selector but `modifyLiquidity`'s and `unlock`'s. -/
def mgrStart : KState := ⟨[(.nein [Nat.toU256 0x%(ml)x, Nat.toU256 0x%(un)x]), .top], .top, .top⟩

def unlockStart : KState := ⟨[(.const (Nat.toU256 0x%(un)x)), .top], .top, .top⟩

def mlStart : KState := ⟨[(.const (Nat.toU256 0x%(ml)x)), .top], .top, .top⟩

def mgrAnn : List (Option KState) := [
%(annA)s
]

def unlockAnn : List (Option KState) := [
%(annU)s
]

def mlAnn : List (Option KState) := [
%(annM)s
]

theorem mgrAnn_ok : entriesK cert.prog cert.entries mgrAnn attrS (attrT false) = true := by
  decide +kernel

theorem mgrRevert_ok :
    checkK cert.entries mgrAnn attrS (attrT false) ⟨[.top], .top, .top⟩ t_000f_c0 = true := by
  decide +kernel

theorem mgrTail_ok : checkK cert.entries mgrAnn attrS (attrT false) mgrStart dispatchTail = true := by
  decide +kernel

theorem unlockAnn_ok : entriesK cert.prog cert.entries unlockAnn attrS (attrT true) = true := by
  decide +kernel

theorem unlockRevert_ok :
    checkK cert.entries unlockAnn attrS (attrT true) ⟨[.top], .top, .top⟩ t_000f_c0 = true := by
  decide +kernel

theorem unlockTail_ok :
    checkK cert.entries unlockAnn attrS (attrT true) unlockStart dispatchTail = true := by
  decide +kernel

theorem mlAnn_ok : entriesK cert.prog cert.entries mlAnn anyKeyS (attrT false) = true := by
  decide +kernel

theorem mlRevert_ok :
    checkK cert.entries mlAnn anyKeyS (attrT false) ⟨[.top], .top, .top⟩ t_000f_c0 = true := by
  decide +kernel

theorem mlTail_ok : checkK cert.entries mlAnn anyKeyS (attrT false) mlStart dispatchTail = true := by
  decide +kernel

end %(ns)s
'''


def render_manager(ns):
    annA, nA = manager_run(((('nein', (SEL_ML, SEL_UNLOCK)), TOP), TOP, TOP),
                           attr_s, lambda v: attr_t(v, False))
    annU, nU = manager_run(((('const', SEL_UNLOCK), TOP), TOP, TOP),
                           attr_s, lambda v: attr_t(v, True))
    annM, nM = manager_run(((('const', SEL_ML), TOP), TOP, TOP),
                           lambda v: True, lambda v: attr_t(v, False))
    return MANAGER_TEMPLATE % dict(ns=ns, count=COUNT_SLOT, currency=CURRENCY_SLOT,
                                   reserves=RESERVES_SLOT, lock=LOCK_SLOT, ml=SEL_ML, un=SEL_UNLOCK,
                                   annA=',\n'.join(annA), annU=',\n'.join(annU),
                                   annM=',\n'.join(annM), nA=nA, nU=nU, nM=nM)


# ---------------------------------------------------------------------------
# Pool state (`CheckPool.lean`): the dispatcher's run for every selector that names no pool by
# its key (`.nein` of the six pool entries and `unlock`), under a key test that rejects every
# mapping hash based off the `_pools` slot `6` or a record word of it (`noPoolS`); and the
# `donate` entry's run from the instruction after its pool id's `KECCAK256` and the pool's base
# hash (`t_27a9_c213`), the pool id being the ghost base, under the `swap` key tests.

SEL_INITIALIZE = 0x6276cbbe
SEL_SWAP = 0xf3cd914c
SEL_DONATE = 0x234266d7
SEL_SET_PROTOCOL_FEE = 0x7e87ce7d
SEL_UPDATE_DYNAMIC_LP_FEE = 0x52759651
POOL_SELS = (SEL_ML, SEL_UNLOCK, SEL_INITIALIZE, SEL_SWAP, SEL_DONATE, SEL_SET_PROTOCOL_FEE,
             SEL_UPDATE_DYNAMIC_LP_FEE)


def not_six(v):
    return (v[0] == 'const' and v[1] < 7 and v[1] != 6) or (v[0] == 'hash' and v[3] < 8)


def no_pool_base(v):
    return (v[0] == 'const' and v[1] < 7 and v[1] != 6) or (v[0] == 'hash' and v[3] < 8 and not_six(v[2]))


def no_pool_s(v):
    return (v[0] == 'const' and v[1] < 7) or (v[0] == 'hash' and v[3] < 8 and no_pool_base(v[2]))


def ok_list(name):
    m = re.search(r'^def %s : List SVal := \[\n(.*?)\]\n' % name, RENDERED[0], re.M | re.S)
    return [x.strip().rstrip(',') for x in m.group(1).split('\n') if x.strip()]


RENDERED = ['']

POOL_TEMPLATE = '''import Blanc.Lift.UniswapV4.PoolManager.KeyAnn.CheckManager

/-! GENERATED by scripts/lift/storekeys/swap_keys.py (registered in scripts/lift/certificates.json,
row `uniswap-v4-pool-manager`, key `sk`, `check_dir`) -- do not edit. The producer is untrusted;
the kernel decides `Keys.entriesK` and `Keys.checkK` over this data. Two runs:

* `npAnn` (%(nN)d entries reached): the dispatcher's run from the selector (`dispatchTail`) for
  every selector that names no pool by its key, that is, every selector but `initialize`'s,
  `modifyLiquidity`'s, `swap`'s, `donate`'s, `setProtocolFee`'s, `updateDynamicLPFee`'s and
  `unlock`'s (`npStart`), under the key test `noPoolS`: a plain slot, or a mapping hash at a record
  offset below 8 whose mapping base is neither the `_pools` slot `6` nor a record word of a mapping
  hash based off it.
* `donateAnn` (%(nD)d entries reached): the `donate` entry's run from the instruction after its
  pool id's `KECCAK256` and the pool's base hash (tree `t_27a9_c213`), the pool id being the ghost
  base (`donateStart`), under the key tests of the `swap` run (`okSList`, `okTList`).

The `TSTORE` test `attrT` is `CheckManager.lean`'s. -/

namespace %(ns)s

open Jaune Blanc.Lift Blanc.Lift.Keys

/-- A word that is not `6`: a plain slot other than `6`, or a record word of a mapping hash. -/
def notSix : SVal → Bool
  | .const v => decide (v.toNat < 7) && decide (v.toNat ≠ 6)
  | .hash _ _ e => decide (e.toNat < 8)
  | _ => false

/-- A mapping base that is no word of the pools' state: a plain slot other than `_pools` (`6`), or
a record word of a mapping hash whose own base is not `6`. -/
def noPoolBase : SVal → Bool
  | .const v => decide (v.toNat < 7) && decide (v.toNat ≠ 6)
  | .hash _ b e => decide (e.toNat < 8) && notSix b
  | _ => false

/-- `SSTORE` keys: a plain slot, or a mapping hash at a record offset below 8 whose base is no
word of the pools' state. -/
def noPoolS : SVal → Bool
  | .const v => decide (v.toNat < 7)
  | .hash _ b d => decide (d.toNat < 8) && noPoolBase b
  | _ => false

/-- The dispatcher's start for every selector that names no pool by its key. -/
def npStart : KState := ⟨[(.nein [%(sels)s]), .top], .top, .top⟩

def npAnn : List (Option KState) := [
%(annN)s
]

theorem npAnn_ok : entriesK cert.prog cert.entries npAnn noPoolS (attrT false) = true := by
  decide +kernel

theorem npRevert_ok :
    checkK cert.entries npAnn noPoolS (attrT false) ⟨[.top], .top, .top⟩ t_000f_c0 = true := by
  decide +kernel

theorem npTail_ok : checkK cert.entries npAnn noPoolS (attrT false) npStart dispatchTail = true := by
  decide +kernel

/-- `donate`'s `SSTORE` keys: those of the `swap` run. -/
def donS (v : SVal) : Bool := okSList.contains v

/-- `donate`'s `TSTORE` keys: those of the `swap` run. -/
def donT (v : SVal) : Bool := okTList.contains v

/-- The abstract state of `donate` at `t_27a9_c213`: the pool's base word (stack word 5) and the
pool id (stack word 6, the ghost base). -/
def donateStart : KState := %(dstart)s

def donateAnn : List (Option KState) := [
%(annD)s
]

theorem donateAnn_ok : entriesK cert.prog cert.entries donateAnn donS donT = true := by
  decide +kernel

theorem donateTail_ok : checkK cert.entries donateAnn donS donT donateStart t_27a9_c213 = true := by
  decide +kernel

end %(ns)s
'''


def render_pool(ns):
    annN, nN = manager_run(((('nein', POOL_SELS), TOP), TOP, TOP),
                           no_pool_s, lambda v: attr_t(v, False))
    okS = set(ok_list('okSList'))
    okT = set(ok_list('okTList'))
    dstart = ((TOP, TOP, TOP, TOP, TOP, ('hash', ('base', 0), ('const', 6), 0), ('base', 0), TOP), TOP, TOP)
    reset()
    STRUCT[0] = True
    try:
        go(('ref', 't_27a9_c213'), dstart)
    finally:
        STRUCT[0] = False
    bad = [(nm, c, lv(k)) for nm, c, k in stores
           if lv(k) not in (okS if nm == 'sstore' else okT)]
    assert not bad, bad
    n = len(entries)
    annD = [('  some ' + ls(ann[k]) if k in ann else '  none') for k in range(n)]
    return POOL_TEMPLATE % dict(ns=ns, nN=nN, nD=len(ann),
                                sels=', '.join('Nat.toU256 0x%x' % c for c in POOL_SELS),
                                annN=',\n'.join(annN), dstart=ls(dstart), annD=',\n'.join(annD))


def render_checks(cert_src, ns):
    """The `check_dir` modules, by file name (the certificate is loaded by `render`)."""
    return {'CheckLock.lean': render_lock(ns), 'CheckManager.lean': render_manager(ns),
            'CheckPool.lean': render_pool(ns)}


def reset():
    CAP.clear(); ann.clear(); work.clear(); stores.clear()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--registry', default=str(ROOT / 'scripts/lift/certificates.json'))
    ap.add_argument('--row', default='uniswap-v4-pool-manager')
    ap.add_argument('--namespace', default=None)
    ap.add_argument('--ann-out', default=None)
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--check-dir', default=None)
    ap.add_argument('--check-parts', default=None)
    a = ap.parse_args()
    reg = json.loads(Path(a.registry).read_text())
    rows = [r for r in reg['certificates'] if r['id'] == a.row]
    if len(rows) != 1:
        print(f'FAIL: no unique registry row {a.row}'); return 1
    row = rows[0]
    spec = row.get('sk', {})
    ns = a.namespace or spec.get('namespace')
    cert_src = (ROOT / row['cert']).read_text()
    out = render(cert_src, ns)
    RENDERED[0] = out
    checks = render_checks(cert_src, ns) if 'check_dir' in spec else {}
    if a.check:
        bad = 0
        committed = (ROOT / spec['ann']).read_text()
        if committed != out:
            print(f"FAIL: {spec['ann']} differs from the producer's output"); bad = 1
        if checks:
            cdir = ROOT / spec['check_dir']
            for name, txt in checks.items():
                if not (cdir / name).exists() or (cdir / name).read_text() != txt:
                    print(f"FAIL: {spec['check_dir']}/{name} differs from the producer's output"); bad = 1
            for extra in sorted(cdir.glob('Check*.lean')):
                if extra.name not in checks:
                    print(f"FAIL: {spec['check_dir']}/{extra.name} is not produced"); bad = 1
        if bad:
            return 1
        names = ', '.join([spec['ann']] + [f"{spec['check_dir']}/{x}" for x in checks])
        print(f"OK — store-key annotations: {names} byte-identical to the producer's output")
        return 0
    target = Path(a.ann_out) if a.ann_out else ROOT / spec['ann']
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(out)
    if checks:
        cdir = Path(a.check_dir) if a.check_dir else ROOT / spec['check_dir']
        cdir.mkdir(parents=True, exist_ok=True)
        for name, txt in checks.items():
            (cdir / name).write_text(txt)
    return 0


if __name__ == '__main__':
    sys.exit(main())
