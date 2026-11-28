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
def join(a,b): return a if a==b else TOP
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
            elif nm=='eq': st=(((('const',1 if stk[0][1]==stk[1][1] else 0) if stk[0][0]=='const' and stk[1][0]=='const' else TOP),)+stk[2:],m0,m1)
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


def reset():
    CAP.clear(); ann.clear(); work.clear(); stores.clear()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--registry', default=str(ROOT / 'scripts/lift/certificates.json'))
    ap.add_argument('--row', default='uniswap-v4-pool-manager')
    ap.add_argument('--namespace', default=None)
    ap.add_argument('--ann-out', default=None)
    ap.add_argument('--check', action='store_true')
    a = ap.parse_args()
    reg = json.loads(Path(a.registry).read_text())
    rows = [r for r in reg['certificates'] if r['id'] == a.row]
    if len(rows) != 1:
        print(f'FAIL: no unique registry row {a.row}'); return 1
    row = rows[0]
    spec = row.get('sk', {})
    ns = a.namespace or spec.get('namespace')
    out = render((ROOT / row['cert']).read_text(), ns)
    if a.check:
        committed = (ROOT / spec['ann']).read_text()
        if committed != out:
            print(f"FAIL: {spec['ann']} differs from the producer's output"); return 1
        print(f"OK — store-key annotations: {spec['ann']} is byte-identical to the producer's output")
        return 0
    target = Path(a.ann_out) if a.ann_out else ROOT / spec['ann']
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(out)
    return 0


if __name__ == '__main__':
    sys.exit(main())
