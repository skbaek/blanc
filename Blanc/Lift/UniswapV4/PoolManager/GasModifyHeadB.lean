import Blanc.Lift.UniswapV4.PoolManager.GasModifyKit

/-!
# W12: the manager's `modifyLiquidity`, steps 240 to 479 of the walk (generated)

The per-step lines of the pool manager's `modifyLiquidity` for a removal with no hook,
from pc `0x2dee` to pc `0x15b4` (240 own steps, 3161 gas with every
storage access priced at its worst case), written by `hgen.py`/`hmk2.py` from an independent
symbolic trace of the deployed bytes (see `GasModifyKit.lean`). The kernel checks every decode
(through the certified trie), word and
charge; the generator is not trusted.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- Steps 240 to 263 (pc `0x2dee` to `0x14d8`, 24 steps, 96 gas):
2 `MSTORE`, 2 `CALLDATALOAD`. -/
theorem hb10 {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h240 : Sh W s [0x0, 0x1c0, 0x14bf, 0xa0, 0x140, 0x5a6bcfda]
      (mm7 ctx) G 952)
    (hg : 1048 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [((cw ctx 0xc4) - (U256.signextend 0x2 (cw ctx
      0xc4))), (cw ctx 0xc4), 0xa0, 0x140, 0x5a6bcfda]
      (mm9 ctx) G' 1048 → Reach ⟨0x14d8, ctx, s'⟩ P) :
    Reach ⟨0x2dee, ctx, s⟩ P := by
  have hc := R.code
  refine h240.push hc (pc := 0x2dee) [0x1e, 0xb1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1eb1 955 (by decide +kernel) rfl fun s241 h241 => ?_
  refine h241.jumpi_fall hc (pc := 0x2df1) (jumpAt_trie (by decide +kernel)) (by omega) 965 rfl fun
    s242 h242 => ?_
  refine h242.push hc (pc := 0x2df2) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 968 (by decide +kernel) rfl fun s243 h243 => ?_
  refine h243.mstore hc (pc := 0x2df4) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm7_size ctx)]; decide +kernel) (by omega) 971
    rfl fun s244 h244m => ?_
  have h244 := h244m.mem_eq (m' := (mm8 ctx)) rfl
  refine h244.jump hc (pc := 0x2df5) (jumpAt_trie (by decide +kernel)) jd14bf (by omega) 0x14bf 979
    (by decide +kernel) rfl fun s245 h245 => ?_
  refine h245.jumpdest hc (pc := 0x14bf) (jumpAt_trie (by decide +kernel)) (by omega) 980 rfl fun
    s246 h246 => ?_
  refine h246.push hc (pc := 0x14c0) [0xa4] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa4 983 (by decide +kernel) rfl fun s247 h247 => ?_
  refine h247.calldataload hc (pc := 0x14c2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 986 rfl fun s248 h248r => ?_
  have h248 := h248r.top_eq (b := (cw ctx 0xa4)) rfl
  refine h248.dup hc 0 (v := (cw ctx 0xa4)) rfl (pc := 0x14c3) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 989 rfl fun s249 h249 => ?_
  refine h249.push hc (pc := 0x14c4) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 992 (by decide +kernel) rfl fun s250 h250 => ?_
  refine h250.binLow hc (op := .signextend) rfl (pc := 0x14c6) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (cw ctx 0xa4)) rfl 997 rfl fun s251 h251 => ?_
  refine h251.dup hc 1 (v := (cw ctx 0xa4)) rfl (pc := 0x14c7) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 1000 rfl fun s252 h252 => ?_
  refine h252.bin hc (op := .sub) rfl (pc := 0x14c8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    ((cw ctx 0xa4) - (U256.signextend 0x2 (cw ctx 0xa4))) rfl 1003 rfl fun s253 h253 => ?_
  refine h253.push hc (pc := 0x14c9) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 1006 (by decide +kernel) rfl fun s254 h254 => ?_
  refine (h254.snd_eq F.lowerWidth).jumpi_fall hc (pc := 0x14cc) (jumpAt_trie (by decide +kernel))
    (by omega) 1016 rfl fun s255 h255 => ?_
  refine h255.dup hc 2 (v := 0x140) rfl (pc := 0x14cd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1019 rfl fun s256 h256 => ?_
  refine h256.mstore hc (pc := 0x14ce) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm8_size ctx)]; decide +kernel) (by omega) 1025
    rfl fun s257 h257m => ?_
  have h257 := h257m.mem_eq (m' := (mm9 ctx)) rfl
  refine h257.push hc (pc := 0x14cf) [0xc4] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xc4 1028 (by decide +kernel) rfl fun s258 h258 => ?_
  refine h258.calldataload hc (pc := 0x14d1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1031 rfl fun s259 h259r => ?_
  have h259 := h259r.top_eq (b := (cw ctx 0xc4)) rfl
  refine h259.dup hc 0 (v := (cw ctx 0xc4)) rfl (pc := 0x14d2) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 1034 rfl fun s260 h260 => ?_
  refine h260.push hc (pc := 0x14d3) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 1037 (by decide +kernel) rfl fun s261 h261 => ?_
  refine h261.binLow hc (op := .signextend) rfl (pc := 0x14d5) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (cw ctx 0xc4)) rfl 1042 rfl fun s262 h262 => ?_
  refine h262.dup hc 1 (v := (cw ctx 0xc4)) rfl (pc := 0x14d6) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 1045 rfl fun s263 h263 => ?_
  refine h263.bin hc (op := .sub) rfl (pc := 0x14d7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    ((cw ctx 0xc4) - (U256.signextend 0x2 (cw ctx 0xc4))) rfl 1048 rfl fun s264 h264 => ?_
  exact k _ _ (by omega) (by omega) h264

/-- Steps 264 to 287 (pc `0x14d8` to `0x1504`, 24 steps, 88 gas):
3 `MSTORE`, 3 `CALLDATALOAD`. -/
theorem hb11 {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h264 : Sh W s [((cw ctx 0xc4) - (U256.signextend 0x2 (cw ctx 0xc4))), (cw ctx 0xc4), 0xa0,
      0x140, 0x5a6bcfda]
      (mm9 ctx) G 1048)
    (hg : 1136 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x330, 0x0, 0x140, 0xa0, 0x140, 0x5a6bcfda]
      (mm12 ctx) G' 1136 → Reach ⟨0x1504, ctx, s'⟩ P) :
    Reach ⟨0x14d8, ctx, s⟩ P := by
  have hc := R.code
  refine h264.push hc (pc := 0x14d8) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 1051 (by decide +kernel) rfl fun s265 h265 => ?_
  refine (h265.snd_eq F.upperWidth).jumpi_fall hc (pc := 0x14db) (jumpAt_trie (by decide +kernel))
    (by omega) 1061 rfl fun s266 h266 => ?_
  refine h266.push hc (pc := 0x14dc) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1064 (by decide +kernel) rfl fun s267 h267 => ?_
  refine h267.dup hc 3 (v := 0x140) rfl (pc := 0x14de) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1067 rfl fun s268 h268 => ?_
  refine h268.bin hc (op := .add) rfl (pc := 0x14df) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x160 (by decide +kernel) 1070 rfl fun s269 h269 => ?_
  refine h269.mstore hc (pc := 0x14e0) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm9_size ctx)]; decide +kernel) (by omega) 1076
    rfl fun s270 h270m => ?_
  have h270 := h270m.mem_eq (m' := (mm10 ctx)) rfl
  refine h270.push hc (pc := 0x14e1) [0xe4] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xe4 1079 (by decide +kernel) rfl fun s271 h271 => ?_
  refine h271.calldataload hc (pc := 0x14e3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1082 rfl fun s272 h272r => ?_
  have h272 := h272r.top_eq (b := (cw ctx 0xe4)) rfl
  refine h272.push hc (pc := 0x14e4) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 1085 (by decide +kernel) rfl fun s273 h273 => ?_
  refine h273.dup hc 3 (v := 0x140) rfl (pc := 0x14e6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1088 rfl fun s274 h274 => ?_
  refine h274.bin hc (op := .add) rfl (pc := 0x14e7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x180 (by decide +kernel) 1091 rfl fun s275 h275 => ?_
  refine h275.mstore hc (pc := 0x14e8) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm10_size ctx)]; decide +kernel) (by omega) 1097
    rfl fun s276 h276m => ?_
  have h276 := h276m.mem_eq (m' := (mm11 ctx)) rfl
  refine h276.push hc (pc := 0x14e9) [0x01, 0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x104 1100 (by decide +kernel) rfl fun s277 h277 => ?_
  refine h277.calldataload hc (pc := 0x14ec) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1103 rfl fun s278 h278r => ?_
  have h278 := h278r.top_eq (b := (cw ctx 0x104)) rfl
  refine h278.push hc (pc := 0x14ed) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 1106 (by decide +kernel) rfl fun s279 h279 => ?_
  refine h279.dup hc 3 (v := 0x140) rfl (pc := 0x14ef) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1109 rfl fun s280 h280 => ?_
  refine h280.bin hc (op := .add) rfl (pc := 0x14f0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1a0 (by decide +kernel) 1112 rfl fun s281 h281 => ?_
  refine h281.mstore hc (pc := 0x14f1) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm11_size ctx)]; decide +kernel) (by omega) 1118
    rfl fun s282 h282m => ?_
  have h282 := h282m.mem_eq (m' := (mm12 ctx)) rfl
  refine h282.push hc (pc := 0x14f2) [0x01, 0x24] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x124 1121 (by decide +kernel) rfl fun s283 h283 => ?_
  refine h283.calldataload hc (pc := 0x14f5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1124 rfl fun s284 h284r => ?_
  have h284 := h284r.top_eq R.hookOff
  refine h284.push hc (pc := 0x14f6) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 1127 (by decide +kernel) rfl fun s285 h285 => ?_
  refine h285.dup hc 1 (v := 0x140) rfl (pc := 0x14ff) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1130 rfl fun s286 h286 => ?_
  refine h286.bin hc (op := .gt) rfl (pc := 0x1500) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1133 rfl fun s287 h287 => ?_
  refine h287.push hc (pc := 0x1501) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 1136 (by decide +kernel) rfl fun s288 h288 => ?_
  exact k _ _ (by omega) (by omega) h288

/-- Steps 288 to 311 (pc `0x1504` to `0x2f67`, 24 steps, 88 gas):
`CALLDATASIZE`, `CALLDATALOAD`. -/
theorem hb12 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h288 : Sh W s [0x330, 0x0, 0x140, 0xa0, 0x140, 0x5a6bcfda]
      (mm12 ctx) G 1136)
    (hg : 1224 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x0, 0xffffffffffffffff, 0x164, 0x1512, 0x0,
      0x144, 0xa0, 0x140, 0x5a6bcfda]
      (mm12 ctx) G' 1224 → Reach ⟨0x2f67, ctx, s'⟩ P) :
    Reach ⟨0x1504, ctx, s⟩ P := by
  have hc := R.code
  refine h288.jumpi_fall hc (pc := 0x1504) (jumpAt_trie (by decide +kernel)) (by omega) 1146 rfl
    fun s289 h289 => ?_
  refine h289.push hc (pc := 0x1505) [0x15, 0x12] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1512 1149 (by decide +kernel) rfl fun s290 h290 => ?_
  refine h290.swap hc 0 (S' := [0x140, 0x1512, 0xa0, 0x140, 0x5a6bcfda]) rfl (pc := 0x1508)
    (nextAt_trie (by decide +kernel))
    (by omega) 1152 rfl fun s291 h291 => ?_
  refine h291.calldatasize hc (pc := 0x1509) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1154 rfl fun s292 h292r => ?_
  have h292 := h292r.top_eq R.sizeWord
  refine h292.swap hc 0 (S' := [0x140, 0x164, 0x1512, 0xa0, 0x140, 0x5a6bcfda]) rfl (pc := 0x150a)
    (nextAt_trie (by decide +kernel))
    (by omega) 1157 rfl fun s293 h293 => ?_
  refine h293.push hc (pc := 0x150b) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 1160 (by decide +kernel) rfl fun s294 h294 => ?_
  refine h294.bin hc (op := .add) rfl (pc := 0x150d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x144 (by decide +kernel) 1163 rfl fun s295 h295 => ?_
  refine h295.push hc (pc := 0x150e) [0x2f, 0x4d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2f4d 1166 (by decide +kernel) rfl fun s296 h296 => ?_
  refine h296.jump hc (pc := 0x1511) (jumpAt_trie (by decide +kernel)) jd2f4d (by omega) 0x2f4d
    1174 (by decide +kernel) rfl fun s297 h297 => ?_
  refine h297.jumpdest hc (pc := 0x2f4d) (jumpAt_trie (by decide +kernel)) (by omega) 1175 rfl fun
    s298 h298 => ?_
  refine h298.swap hc 1 (S' := [0x1512, 0x164, 0x144, 0xa0, 0x140, 0x5a6bcfda]) rfl (pc := 0x2f4e)
    (nextAt_trie (by decide +kernel))
    (by omega) 1178 rfl fun s299 h299 => ?_
  refine h299.dup hc 1 (v := 0x164) rfl (pc := 0x2f4f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1181 rfl fun s300 h300 => ?_
  refine h300.push hc (pc := 0x2f50) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 1184 (by decide +kernel) rfl fun s301 h301 => ?_
  refine h301.dup hc 4 (v := 0x144) rfl (pc := 0x2f52) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1187 rfl fun s302 h302 => ?_
  refine h302.bin hc (op := .add) rfl (pc := 0x2f53) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x163 (by decide +kernel) 1190 rfl fun s303 h303 => ?_
  refine h303.bin hc (op := .slt) rfl (pc := 0x2f54) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1193 rfl fun s304 h304 => ?_
  refine h304.un hc (op := .iszero) rfl (pc := 0x2f55) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1196 rfl fun s305 h305 => ?_
  refine h305.push hc (pc := 0x2f56) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 1199 (by decide +kernel) rfl fun s306 h306 => ?_
  refine h306.jumpi_fall hc (pc := 0x2f59) (jumpAt_trie (by decide +kernel)) (by omega) 1209 rfl
    fun s307 h307 => ?_
  refine h307.dup hc 2 (v := 0x144) rfl (pc := 0x2f5a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1212 rfl fun s308 h308 => ?_
  refine h308.calldataload hc (pc := 0x2f5b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1215 rfl fun s309 h309r => ?_
  have h309 := h309r.top_eq R.hookLen
  refine h309.swap hc 1 (S' := [0x164, 0x1512, 0x0, 0x144, 0xa0, 0x140, 0x5a6bcfda]) rfl
    (pc := 0x2f5c) (nextAt_trie (by decide +kernel))
    (by omega) 1218 rfl fun s310 h310 => ?_
  refine h310.push hc (pc := 0x2f5d) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 1221 (by decide +kernel) rfl fun s311 h311 => ?_
  refine h311.dup hc 3 (v := 0x0) rfl (pc := 0x2f66) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1224 rfl fun s312 h312 => ?_
  exact k _ _ (by omega) (by omega) h312

/-- Steps 312 to 335 (pc `0x2f67` to `0x153f`, 24 steps, 193 gas):
`TLOAD`. -/
theorem hb13 {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h312 : Sh W s [0x0, 0xffffffffffffffff, 0x164, 0x1512, 0x0, 0x144, 0xa0, 0x140, 0x5a6bcfda]
      (mm12 ctx) G 1224)
    (hg : 1417 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x1543, 0x140, 0x0, 0xa0, 0x164, 0x5a6bcfda]
      (mm12 ctx) G' 1417 → Reach ⟨0x153f, ctx, s'⟩ P) :
    Reach ⟨0x2f67, ctx, s⟩ P := by
  have hc := R.code
  have hacc := forks_access _ R.fork
  refine h312.bin hc (op := .gt) rfl (pc := 0x2f67) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1227 rfl fun s313 h313 => ?_
  refine h313.push hc (pc := 0x2f68) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 1230 (by decide +kernel) rfl fun s314 h314 => ?_
  refine h314.jumpi_fall hc (pc := 0x2f6b) (jumpAt_trie (by decide +kernel)) (by omega) 1240 rfl
    fun s315 h315 => ?_
  refine h315.push hc (pc := 0x2f6c) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1243 (by decide +kernel) rfl fun s316 h316 => ?_
  refine h316.dup hc 3 (v := 0x0) rfl (pc := 0x2f6e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1246 rfl fun s317 h317 => ?_
  refine h317.dup hc 1 (v := 0x20) rfl (pc := 0x2f6f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1249 rfl fun s318 h318 => ?_
  refine h318.dup hc 6 (v := 0x144) rfl (pc := 0x2f70) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1252 rfl fun s319 h319 => ?_
  refine h319.bin hc (op := .add) rfl (pc := 0x2f71) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x164 (by decide +kernel) 1255 rfl fun s320 h320 => ?_
  refine h320.swap hc 5 (S' := [0x144, 0x0, 0x20, 0x164, 0x1512, 0x0, 0x164, 0xa0, 0x140,
    0x5a6bcfda]) rfl (pc := 0x2f72) (nextAt_trie (by decide +kernel))
    (by omega) 1258 rfl fun s321 h321 => ?_
  refine h321.bin hc (op := .add) rfl (pc := 0x2f73) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x144 (by decide +kernel) 1261 rfl fun s322 h322 => ?_
  refine h322.bin hc (op := .add) rfl (pc := 0x2f74) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x164 (by decide +kernel) 1264 rfl fun s323 h323 => ?_
  refine h323.bin hc (op := .gt) rfl (pc := 0x2f75) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1267 rfl fun s324 h324 => ?_
  refine h324.push hc (pc := 0x2f76) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 1270 (by decide +kernel) rfl fun s325 h325 => ?_
  refine h325.jumpi_fall hc (pc := 0x2f79) (jumpAt_trie (by decide +kernel)) (by omega) 1280 rfl
    fun s326 h326 => ?_
  refine h326.jump hc (pc := 0x2f7a) (jumpAt_trie (by decide +kernel)) jd1512 (by omega) 0x1512
    1288 (by decide +kernel) rfl fun s327 h327 => ?_
  refine h327.jumpdest hc (pc := 0x1512) (jumpAt_trie (by decide +kernel)) (by omega) 1289 rfl fun
    s328 h328 => ?_
  refine h328.swap hc 0 (S' := [0x164, 0x0, 0xa0, 0x140, 0x5a6bcfda]) rfl (pc := 0x1513)
    (nextAt_trie (by decide +kernel))
    (by omega) 1292 rfl fun s329 h329 => ?_
  refine h329.swap hc 2 (S' := [0x140, 0x0, 0xa0, 0x164, 0x5a6bcfda]) rfl (pc := 0x1514)
    (nextAt_trie (by decide +kernel))
    (by omega) 1295 rfl fun s330 h330 => ?_
  refine h330.push hc (pc := 0x1515) [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84,
    0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0,
    0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23 1298 (by decide +kernel) rfl
      fun s331 h331 => ?_
  refine h331.tload hc (pc := 0x1536) (nextAt_trie (by decide +kernel)) hacc.1 (by omega)
    (of_decide_eq_true rfl) 1398 rfl fun s332 h332r => ?_
  have h332 := h332r.top_eq (b := (tget W ctx
    0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23)) rfl
  refine h332.un hc (op := .iszero) rfl (pc := 0x1537) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (tget W ctx 0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23)
      0) rfl 1401 rfl fun s333 h333 => ?_
  refine h333.push hc (pc := 0x1538) [0x04, 0xd7] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4d7 1404 (by decide +kernel) rfl fun s334 h334 => ?_
  refine (h334.snd_eq F.unlocked).jumpi_fall hc (pc := 0x153b) (jumpAt_trie (by decide +kernel))
    (by omega) 1414 rfl fun s335 h335 => ?_
  refine h335.push hc (pc := 0x153c) [0x15, 0x43] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1543 1417 (by decide +kernel) rfl fun s336 h336 => ?_
  exact k _ _ (by omega) (by omega) h336

/-- Steps 336 to 359 (pc `0x153f` to `0x1554`, 24 steps, 139 gas):
`KECCAK256`, 2 `MSTORE`. -/
theorem hb14 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h336 : Sh W s [0x1543, 0x140, 0x0, 0xa0, 0x164, 0x5a6bcfda]
      (mm12 ctx) G 1417)
    (hg : 1556 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x0, 0x40, 0x164, 0x140, 0x0, 0xa0, (poolId ctx),
      0x5a6bcfda]
      (mm14 ctx) G' 1556 → Reach ⟨0x1554, ctx, s'⟩ P) :
    Reach ⟨0x153f, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h336.push hc (pc := 0x153f) [0x35, 0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x350f 1420 (by decide +kernel) rfl fun s337 h337 => ?_
  refine h337.jump hc (pc := 0x1542) (jumpAt_trie (by decide +kernel)) jd350f (by omega) 0x350f
    1428 (by decide +kernel) rfl fun s338 h338 => ?_
  refine h338.jumpdest hc (pc := 0x350f) (jumpAt_trie (by decide +kernel)) (by omega) 1429 rfl fun
    s339 h339 => ?_
  refine h339.push hc (pc := 0x3510) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff 1432 (by decide +kernel) rfl fun s340 h340 => ?_
  refine h340.push hc (pc := 0x3525) [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x44, 0x4c, 0x5d, 0xc7, 0x5c, 0xb3, 0x58, 0x38,
    0x0d, 0x2e, 0x3d, 0xe0, 0x8a, 0x90] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x4444c5dc75cb358380d2e3de08a90 1435 (by decide +kernel) rfl fun s341 h341 => ?_
  refine h341.bin hc (op := .and) rfl (pc := 0x3546) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x4444c5dc75cb358380d2e3de08a90 (by decide +kernel) 1438 rfl fun s342 h342 => ?_
  refine h342.address hc (pc := 0x3547) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1440 rfl fun s343 h343r => ?_
  have h343 := h343r.top_eq R.self
  refine h343.bin hc (op := .sub) rfl (pc := 0x3548) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1443 rfl fun s344 h344 => ?_
  refine h344.push hc (pc := 0x3549) [0x35, 0x4e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x354e 1446 (by decide +kernel) rfl fun s345 h345 => ?_
  refine h345.jumpi_fall hc (pc := 0x354c) (jumpAt_trie (by decide +kernel)) (by omega) 1456 rfl
    fun s346 h346 => ?_
  refine h346.jump hc (pc := 0x354d) (jumpAt_trie (by decide +kernel)) jd1543 (by omega) 0x1543
    1464 (by decide +kernel) rfl fun s347 h347 => ?_
  refine h347.jumpdest hc (pc := 0x1543) (jumpAt_trie (by decide +kernel)) (by omega) 1465 rfl fun
    s348 h348 => ?_
  refine h348.push hc (pc := 0x1544) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 1468 (by decide +kernel) rfl fun s349 h349 => ?_
  refine h349.dup hc 3 (v := 0xa0) rfl (pc := 0x1546) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1471 rfl fun s350 h350 => ?_
  refine h350.keccak hc (pc := 0x1547) (nextAt_trie (by decide +kernel))
    (by rw [(mm12_size ctx)]; decide +kernel) (k := 60) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (poolId ctx) (key_hash _ _ _ _ _ _ (mm12_wa0 ctx) (mm12_wc0 ctx) (mm12_we0 ctx) (mm12_w100 ctx)
      (mm12_w120 ctx)) 1531 rfl fun s351 h351 => ?_
  refine h351.swap hc 3 (S' := [0x164, 0x140, 0x0, 0xa0, (poolId ctx), 0x5a6bcfda]) rfl
    (pc := 0x1548) (nextAt_trie (by decide +kernel))
    (by omega) 1534 rfl fun s352 h352 => ?_
  refine h352.dup hc 4 (v := (poolId ctx)) rfl (pc := 0x1549) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 1537 rfl fun s353 h353 => ?_
  refine h353.push0 hc (pc := 0x154a) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 1539 rfl fun s354 h354 => ?_
  refine h354.mstore hc (pc := 0x154b) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm12_size ctx)]; decide +kernel) (by omega) 1542
    rfl fun s355 h355m => ?_
  have h355 := h355m.mem_eq (m' := (mm13 ctx)) rfl
  refine h355.push hc (pc := 0x154c) [0x06] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6 1545 (by decide +kernel) rfl fun s356 h356 => ?_
  refine h356.push hc (pc := 0x154e) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1548 (by decide +kernel) rfl fun s357 h357 => ?_
  refine h357.mstore hc (pc := 0x1550) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm13_size ctx)]; decide +kernel) (by omega) 1551
    rfl fun s358 h358m => ?_
  have h358 := h358m.mem_eq (m' := (mm14 ctx)) rfl
  refine h358.push hc (pc := 0x1551) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 1554 (by decide +kernel) rfl fun s359 h359 => ?_
  refine h359.push0 hc (pc := 0x1553) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 1556 rfl fun s360 h360 => ?_
  exact k _ _ (by omega) (by omega) h360

/-- Steps 360 to 383 (pc `0x1554` to `0x157f`, 24 steps, 2221 gas):
`KECCAK256`, `MSTORE`, 2 `MLOAD`, `SLOAD`. -/
theorem hb15 {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h360 : Sh W s [0x0, 0x40, 0x164, 0x140, 0x0, 0xa0, (poolId ctx), 0x5a6bcfda]
      (mm14 ctx) G 1556)
    (hg : 3777 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [(U256.and (cw ctx 0x84)
      0xffffffffffffffffffffffffffffffffffffffff), (cw ctx 0x84), 0x164, 0x140, 0x0, 0xa0, (poolId
      ctx), 0x5a6bcfda]
      (mm15 ctx) G' 3777 → Reach ⟨0x157f, ctx, s'⟩ P) :
    Reach ⟨0x1554, ctx, s⟩ P := by
  have hc := R.code
  refine h360.keccak hc (pc := 0x1554) (nextAt_trie (by decide +kernel))
    (by rw [(mm14_size ctx)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (poolSlot ctx) (scratch_hash _ _ _ (mm14_w0 ctx) (mm14_w20 ctx)) 1598 rfl fun s361 h361 => ?_
  refine h361.push hc (pc := 0x1555) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 1601 (by decide +kernel) rfl fun s362 h362 => ?_
  refine h362.mstore hc (pc := 0x1557) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm14_size ctx)]; decide +kernel) (by omega) 1604
    rfl fun s363 h363m => ?_
  have h363 := h363m.mem_eq (m' := (mm15 ctx)) rfl
  refine h363.push hc (pc := 0x1558) [0x15, 0x62] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1562 1607 (by decide +kernel) rfl fun s364 h364 => ?_
  refine h364.push hc (pc := 0x155b) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 1610 (by decide +kernel) rfl fun s365 h365 => ?_
  refine h365.mload hc (pc := 0x155d) (nextAt_trie (by decide +kernel))
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (poolSlot ctx) (mm15_w80 ctx) 1613 rfl fun s366 h366 => ?_
  refine h366.push hc (pc := 0x155e) [0x35, 0x76] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3576 1616 (by decide +kernel) rfl fun s367 h367 => ?_
  refine h367.jump hc (pc := 0x1561) (jumpAt_trie (by decide +kernel)) jd3576 (by omega) 0x3576
    1624 (by decide +kernel) rfl fun s368 h368 => ?_
  refine h368.jumpdest hc (pc := 0x3576) (jumpAt_trie (by decide +kernel)) (by omega) 1625 rfl fun
    s369 h369 => ?_
  refine h369.sload hc (pc := 0x3577) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 3725 rfl fun s370 G370 hG370 hG370' h370r => ?_
  have h370 := h370r.top_eq (b := (slot0 W ctx)) rfl
  refine h370.push hc (pc := 0x3578) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff 3728 (by decide +kernel) rfl fun s371 h371 => ?_
  refine h371.bin hc (op := .and) rfl (pc := 0x358d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (priceWord W ctx) rfl 3731 rfl fun s372 h372 => ?_
  refine h372.un hc (op := .iszero) rfl (pc := 0x358e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (priceWord W ctx) 0) rfl 3734 rfl fun s373 h373 => ?_
  refine h373.push hc (pc := 0x358f) [0x35, 0x94] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3594 3737 (by decide +kernel) rfl fun s374 h374 => ?_
  refine (h374.snd_eq F.initialized).jumpi_fall hc (pc := 0x3592) (jumpAt_trie (by decide +kernel))
    (by omega) 3747 rfl fun s375 h375 => ?_
  refine h375.jump hc (pc := 0x3593) (jumpAt_trie (by decide +kernel)) jd1562 (by omega) 0x1562
    3755 (by decide +kernel) rfl fun s376 h376 => ?_
  refine h376.jumpdest hc (pc := 0x1562) (jumpAt_trie (by decide +kernel)) (by omega) 3756 rfl fun
    s377 h377 => ?_
  refine h377.push hc (pc := 0x1563) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 3759 (by decide +kernel) rfl fun s378 h378 => ?_
  refine h378.dup hc 4 (v := 0xa0) rfl (pc := 0x1565) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 3762 rfl fun s379 h379 => ?_
  refine h379.bin hc (op := .add) rfl (pc := 0x1566) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x120 (by decide +kernel) 3765 rfl fun s380 h380 => ?_
  refine h380.mload hc (pc := 0x1567) (nextAt_trie (by decide +kernel))
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (cw ctx 0x84) (mm15_w120 ctx) 3768 rfl fun s381 h381 => ?_
  refine h381.push hc (pc := 0x1568) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff 3771 (by decide +kernel) rfl fun s382 h382 => ?_
  refine h382.dup hc 1 (v := (cw ctx 0x84)) rfl (pc := 0x157d) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 3774 rfl fun s383 h383 => ?_
  refine h383.bin hc (op := .and) rfl (pc := 0x157e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff) rfl 3777 rfl fun s384 h384
      => ?_
  exact k _ _ (by omega) (by omega) h384

/-- Steps 384 to 407 (pc `0x157f` to `0x1f6d`, 24 steps, 85 gas):
`CALLER`, `MLOAD`. -/
theorem hb16 {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h384 : Sh W s [(U256.and (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff), (cw ctx
      0x84), 0x164, 0x140, 0x0, 0xa0, (poolId ctx), 0x5a6bcfda]
      (mm15 ctx) G 3777)
    (hg : 3862 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [(U256.eqCheck (U256.sgtCheck (cw ctx 0xe4) 0x0)
      0), (cw ctx 0x84), (U256.and (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff),
      0x164, 0x140, 0x0, 0xa0, (poolId ctx), 0x5a6bcfda]
      (mm15 ctx) G' 3862 → Reach ⟨0x1f6d, ctx, s'⟩ P) :
    Reach ⟨0x157f, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h384.swap hc 0 (S' := [(cw ctx 0x84), (U256.and (cw ctx 0x84)
    0xffffffffffffffffffffffffffffffffffffffff), 0x164, 0x140, 0x0, 0xa0, (poolId ctx),
    0x5a6bcfda]) rfl (pc := 0x157f) (nextAt_trie (by decide +kernel))
    (by omega) 3780 rfl fun s385 h385 => ?_
  refine h385.dup hc 1 (v := (U256.and (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff))
    rfl (pc := 0x1580) (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 3783
    rfl fun s386 h386 => ?_
  refine h386.caller hc (pc := 0x1581) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 3785 rfl fun s387 h387 => ?_
  refine h387.bin hc (op := .sub) rfl (pc := 0x1582) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (ctx.caller.toU256 - (U256.and (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff)) rfl
      3788 rfl fun s388 h388 => ?_
  refine h388.push hc (pc := 0x1583) [0x1e, 0xde] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1ede 3791 (by decide +kernel) rfl fun s389 h389 => ?_
  refine h389.jumpi_taken hc (pc := 0x1586) (jumpAt_trie (by decide +kernel)) F.callerNotHook
    jd1ede (by omega) 0x1ede 3801
    (by decide +kernel) rfl fun s390 h390 => ?_
  refine h390.jumpdest hc (pc := 0x1ede) (jumpAt_trie (by decide +kernel)) (by omega) 3802 rfl fun
    s391 h391 => ?_
  refine h391.push0 hc (pc := 0x1edf) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 3804 rfl fun s392 h392 => ?_
  refine h392.push hc (pc := 0x1ee0) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 3807 (by decide +kernel) rfl fun s393 h393 => ?_
  refine h393.dup hc 5 (v := 0x140) rfl (pc := 0x1ee2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 3810 rfl fun s394 h394 => ?_
  refine h394.bin hc (op := .add) rfl (pc := 0x1ee3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x180 (by decide +kernel) 3813 rfl fun s395 h395 => ?_
  refine h395.mload hc (pc := 0x1ee4) (nextAt_trie (by decide +kernel))
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (cw ctx 0xe4) (mm15_w180 ctx) 3816 rfl fun s396 h396 => ?_
  refine h396.bin hc (op := .sgt) rfl (pc := 0x1ee5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.sgtCheck (cw ctx 0xe4) 0x0) rfl 3819 rfl fun s397 h397 => ?_
  refine h397.dup hc 0 (v := (U256.sgtCheck (cw ctx 0xe4) 0x0)) rfl (pc := 0x1ee6)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 3822 rfl fun s398 h398 =>
    ?_
  refine h398.dup hc 0 (v := (U256.sgtCheck (cw ctx 0xe4) 0x0)) rfl (pc := 0x1ee7)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 3825 rfl fun s399 h399 =>
    ?_
  refine h399.swap hc 1 (S' := [(U256.sgtCheck (cw ctx 0xe4) 0x0), (U256.sgtCheck (cw ctx 0xe4)
    0x0), (U256.sgtCheck (cw ctx 0xe4) 0x0), (cw ctx 0x84), (U256.and (cw ctx 0x84)
    0xffffffffffffffffffffffffffffffffffffffff), 0x164, 0x140, 0x0, 0xa0, (poolId ctx),
    0x5a6bcfda]) rfl (pc := 0x1ee8) (nextAt_trie (by decide +kernel))
    (by omega) 3828 rfl fun s400 h400 => ?_
  refine h400.push hc (pc := 0x1ee9) [0x1f, 0xd6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1fd6 3831 (by decide +kernel) rfl fun s401 h401 => ?_
  refine (h401.snd_eq F.notAdding).jumpi_fall hc (pc := 0x1eec) (jumpAt_trie (by decide +kernel))
    (by omega) 3841 rfl fun s402 h402 => ?_
  refine h402.jumpdest hc (pc := 0x1eed) (jumpAt_trie (by decide +kernel)) (by omega) 3842 rfl fun
    s403 h403 => ?_
  refine h403.un hc (op := .iszero) rfl (pc := 0x1eee) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (U256.sgtCheck (cw ctx 0xe4) 0x0) 0) rfl 3845 rfl fun s404 h404 => ?_
  refine h404.push hc (pc := 0x1eef) [0x1f, 0x6b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f6b 3848 (by decide +kernel) rfl fun s405 h405 => ?_
  refine h405.jumpi_taken hc (pc := 0x1ef2) (jumpAt_trie (by decide +kernel))
    (by rw [F.notAdding]; decide +kernel) jd1f6b (by omega) 0x1f6b 3858
    (by decide +kernel) rfl fun s406 h406 => ?_
  refine h406.jumpdest hc (pc := 0x1f6b) (jumpAt_trie (by decide +kernel)) (by omega) 3859 rfl fun
    s407 h407 => ?_
  refine h407.un hc (op := .iszero) rfl (pc := 0x1f6c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (U256.sgtCheck (cw ctx 0xe4) 0x0) 0) rfl 3862 rfl fun s408 h408 => ?_
  exact k _ _ (by omega) (by omega) h408

/-- Steps 408 to 431 (pc `0x1f6d` to `0x1f66`, 24 steps, 85 gas). -/
theorem hb17 {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h408 : Sh W s [(U256.eqCheck (U256.sgtCheck (cw ctx 0xe4) 0x0) 0), (cw ctx 0x84), (U256.and
      (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff), 0x164, 0x140, 0x0, 0xa0, (poolId
      ctx), 0x5a6bcfda]
      (mm15 ctx) G 3862)
    (hg : 3947 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x5a6bcfda, 0x164, 0x140, 0x0, 0xa0, (poolId ctx),
      0x5a6bcfda]
      (mm15 ctx) G' 3947 → Reach ⟨0x1f66, ctx, s'⟩ P) :
    Reach ⟨0x1f6d, ctx, s⟩ P := by
  have hc := R.code
  refine h408.swap hc 0 (S' := [(cw ctx 0x84), (U256.eqCheck (U256.sgtCheck (cw ctx 0xe4) 0x0) 0),
    (U256.and (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff), 0x164, 0x140, 0x0, 0xa0,
    (poolId ctx), 0x5a6bcfda]) rfl (pc := 0x1f6d) (nextAt_trie (by decide +kernel))
    (by omega) 3865 rfl fun s409 h409 => ?_
  refine h409.dup hc 1 (v := (U256.eqCheck (U256.sgtCheck (cw ctx 0xe4) 0x0) 0)) rfl (pc := 0x1f6e)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 3868 rfl fun s410 h410 =>
    ?_
  refine h410.push hc (pc := 0x1f6f) [0x1f, 0xc8] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1fc8 3871 (by decide +kernel) rfl fun s411 h411 => ?_
  refine h411.jumpi_taken hc (pc := 0x1f72) (jumpAt_trie (by decide +kernel))
    (by rw [F.notAdding]; decide +kernel) jd1fc8 (by omega) 0x1fc8 3881
    (by decide +kernel) rfl fun s412 h412 => ?_
  refine h412.jumpdest hc (pc := 0x1fc8) (jumpAt_trie (by decide +kernel)) (by omega) 3882 rfl fun
    s413 h413 => ?_
  refine h413.push hc (pc := 0x1fc9) [0x02, 0x00] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x200 3885 (by decide +kernel) rfl fun s414 h414 => ?_
  refine h414.swap hc 1 (S' := [(U256.eqCheck (U256.sgtCheck (cw ctx 0xe4) 0x0) 0), (cw ctx 0x84),
    0x200, (U256.and (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff), 0x164, 0x140, 0x0,
    0xa0, (poolId ctx), 0x5a6bcfda]) rfl (pc := 0x1fcc) (nextAt_trie (by decide +kernel))
    (by omega) 3888 rfl fun s415 h415 => ?_
  refine h415.pop hc (pc := 0x1fcd) (nextAt_trie (by decide +kernel)) (by omega) 3890 rfl fun s416
    h416 => ?_
  refine h416.bin hc (op := .and) rfl (pc := 0x1fce) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (cw ctx 0x84) 0x200) rfl 3893 rfl fun s417 h417 => ?_
  refine h417.un hc (op := .iszero) rfl (pc := 0x1fcf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (U256.and (cw ctx 0x84) 0x200) 0) rfl 3896 rfl fun s418 h418 => ?_
  refine h418.un hc (op := .iszero) rfl (pc := 0x1fd0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (U256.eqCheck (U256.and (cw ctx 0x84) 0x200) 0) 0) rfl 3899 rfl fun s419 h419 =>
      ?_
  refine h419.dup hc 7 (v := 0x5a6bcfda) rfl (pc := 0x1fd1) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 3902 rfl fun s420 h420 => ?_
  refine h420.push hc (pc := 0x1fd2) [0x1f, 0x73] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f73 3905 (by decide +kernel) rfl fun s421 h421 => ?_
  refine h421.jump hc (pc := 0x1fd5) (jumpAt_trie (by decide +kernel)) jd1f73 (by omega) 0x1f73
    3913 (by decide +kernel) rfl fun s422 h422 => ?_
  refine h422.jumpdest hc (pc := 0x1f73) (jumpAt_trie (by decide +kernel)) (by omega) 3914 rfl fun
    s423 h423 => ?_
  refine h423.pop hc (pc := 0x1f74) (nextAt_trie (by decide +kernel)) (by omega) 3916 rfl fun s424
    h424 => ?_
  refine h424.push hc (pc := 0x1f75) [0x1f, 0x7f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f7f 3919 (by decide +kernel) rfl fun s425 h425 => ?_
  refine (h425.snd_eq F.noBeforeRemove).jumpi_fall hc (pc := 0x1f78)
    (jumpAt_trie (by decide +kernel)) (by omega) 3929 rfl fun s426 h426 => ?_
  refine h426.jumpdest hc (pc := 0x1f79) (jumpAt_trie (by decide +kernel)) (by omega) 3930 rfl fun
    s427 h427 => ?_
  refine h427.pop hc (pc := 0x1f7a) (nextAt_trie (by decide +kernel)) (by omega) 3932 rfl fun s428
    h428 => ?_
  refine h428.push hc (pc := 0x1f7b) [0x1f, 0x64] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f64 3935 (by decide +kernel) rfl fun s429 h429 => ?_
  refine h429.jump hc (pc := 0x1f7e) (jumpAt_trie (by decide +kernel)) jd1f64 (by omega) 0x1f64
    3943 (by decide +kernel) rfl fun s430 h430 => ?_
  refine h430.jumpdest hc (pc := 0x1f64) (jumpAt_trie (by decide +kernel)) (by omega) 3944 rfl fun
    s431 h431 => ?_
  refine h431.dup hc 5 (v := 0x5a6bcfda) rfl (pc := 0x1f65) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 3947 rfl fun s432 h432 => ?_
  exact k _ _ (by omega) (by omega) h432

/-- Steps 432 to 455 (pc `0x1f66` to `0x15a4`, 24 steps, 77 gas):
3 `MLOAD`. -/
theorem hb18 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h432 : Sh W s [0x5a6bcfda, 0x164, 0x140, 0x0, 0xa0, (poolId ctx), 0x5a6bcfda]
      (mm15 ctx) G 3947)
    (hg : 4024 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x3785, (cw ctx 0xe4), 0x15a5, 0x164, 0x0,
      (U256.signextend 0x2 (cw ctx 0xc4)), 0x140, (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      (poolId ctx), 0x5a6bcfda]
      (mm15 ctx) G' 4024 → Reach ⟨0x15a4, ctx, s'⟩ P) :
    Reach ⟨0x1f66, ctx, s⟩ P := by
  have hc := R.code
  refine h432.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x1f66) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 3950 rfl fun s433 h433 => ?_
  refine h433.push hc (pc := 0x1f67) [0x15, 0x87] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1587 3953 (by decide +kernel) rfl fun s434 h434 => ?_
  refine h434.jump hc (pc := 0x1f6a) (jumpAt_trie (by decide +kernel)) jd1587 (by omega) 0x1587
    3961 (by decide +kernel) rfl fun s435 h435 => ?_
  refine h435.jumpdest hc (pc := 0x1587) (jumpAt_trie (by decide +kernel)) (by omega) 3962 rfl fun
    s436 h436 => ?_
  refine h436.pop hc (pc := 0x1588) (nextAt_trie (by decide +kernel)) (by omega) 3964 rfl fun s437
    h437 => ?_
  refine h437.pop hc (pc := 0x1589) (nextAt_trie (by decide +kernel)) (by omega) 3966 rfl fun s438
    h438 => ?_
  refine h438.dup hc 1 (v := 0x140) rfl (pc := 0x158a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 3969 rfl fun s439 h439 => ?_
  refine h439.mload hc (pc := 0x158b) (nextAt_trie (by decide +kernel))
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (cw ctx 0xa4) (mm15_w140 ctx) 3972 rfl fun s440 h440 => ?_
  refine h440.push hc (pc := 0x158c) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 3975 (by decide +kernel) rfl fun s441 h441 => ?_
  refine h441.binLow hc (op := .signextend) rfl (pc := 0x158e) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (cw ctx 0xa4)) rfl 3980 rfl fun s442 h442 => ?_
  refine h442.swap hc 2 (S' := [0x0, 0x164, 0x140, (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
    (poolId ctx), 0x5a6bcfda]) rfl (pc := 0x158f) (nextAt_trie (by decide +kernel))
    (by omega) 3983 rfl fun s443 h443 => ?_
  refine h443.push hc (pc := 0x1590) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 3986 (by decide +kernel) rfl fun s444 h444 => ?_
  refine h444.dup hc 3 (v := 0x140) rfl (pc := 0x1592) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 3989 rfl fun s445 h445 => ?_
  refine h445.bin hc (op := .add) rfl (pc := 0x1593) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x160 (by decide +kernel) 3992 rfl fun s446 h446 => ?_
  refine h446.mload hc (pc := 0x1594) (nextAt_trie (by decide +kernel))
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (cw ctx 0xc4) (mm15_w160 ctx) 3995 rfl fun s447 h447 => ?_
  refine h447.push hc (pc := 0x1595) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 3998 (by decide +kernel) rfl fun s448 h448 => ?_
  refine h448.binLow hc (op := .signextend) rfl (pc := 0x1597) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (cw ctx 0xc4)) rfl 4003 rfl fun s449 h449 => ?_
  refine h449.swap hc 1 (S' := [0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), 0x140,
    (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, (poolId ctx), 0x5a6bcfda]) rfl (pc := 0x1598)
    (nextAt_trie (by decide +kernel))
    (by omega) 4006 rfl fun s450 h450 => ?_
  refine h450.push hc (pc := 0x1599) [0x15, 0xa5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x15a5 4009 (by decide +kernel) rfl fun s451 h451 => ?_
  refine h451.push hc (pc := 0x159c) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4012 (by decide +kernel) rfl fun s452 h452 => ?_
  refine h452.dup hc 5 (v := 0x140) rfl (pc := 0x159e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4015 rfl fun s453 h453 => ?_
  refine h453.bin hc (op := .add) rfl (pc := 0x159f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x180 (by decide +kernel) 4018 rfl fun s454 h454 => ?_
  refine h454.mload hc (pc := 0x15a0) (nextAt_trie (by decide +kernel))
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (cw ctx 0xe4) (mm15_w180 ctx) 4021 rfl fun s455 h455 => ?_
  refine h455.push hc (pc := 0x15a1) [0x37, 0x85] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3785 4024 (by decide +kernel) rfl fun s456 h456 => ?_
  exact k _ _ (by omega) (by omega) h456

/-- Steps 456 to 479 (pc `0x15a4` to `0x15b4`, 24 steps, 89 gas):
`MLOAD`. -/
theorem hb19 {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h456 : Sh W s [0x3785, (cw ctx 0xe4), 0x15a5, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
      0x140, (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, (poolId ctx), 0x5a6bcfda]
      (mm15 ctx) G 4024)
    (hg : 4113 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x1a0, (poolId ctx), 0x140, 0x164, 0x0,
      (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend
      0x2 (cw ctx 0xa4)), 0xa0, (U256.signextend 0x2 (cw ctx 0x64)), 0x5a6bcfda]
      (mm15 ctx) G' 4113 → Reach ⟨0x15b4, ctx, s'⟩ P) :
    Reach ⟨0x15a4, ctx, s⟩ P := by
  have hc := R.code
  refine h456.jump hc (pc := 0x15a4) (jumpAt_trie (by decide +kernel)) jd3785 (by omega) 0x3785
    4032 (by decide +kernel) rfl fun s457 h457 => ?_
  refine h457.jumpdest hc (pc := 0x3785) (jumpAt_trie (by decide +kernel)) (by omega) 4033 rfl fun
    s458 h458 => ?_
  refine h458.swap hc 0 (S' := [0x15a5, (cw ctx 0xe4), 0x164, 0x0, (U256.signextend 0x2 (cw ctx
    0xc4)), 0x140, (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, (poolId ctx), 0x5a6bcfda]) rfl
    (pc := 0x3786) (nextAt_trie (by decide +kernel))
    (by omega) 4036 rfl fun s459 h459 => ?_
  refine h459.dup hc 1 (v := (cw ctx 0xe4)) rfl (pc := 0x3787) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4039 rfl fun s460 h460 => ?_
  refine h460.push hc (pc := 0x3788) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 4042 (by decide +kernel) rfl fun s461 h461 => ?_
  refine h461.binLow hc (op := .signextend) rfl (pc := 0x378a) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (cw ctx 0xe4)) rfl 4047 rfl fun s462 h462 => ?_
  refine h462.swap hc 1 (S' := [(cw ctx 0xe4), 0x15a5, (U256.signextend 0xf (cw ctx 0xe4)), 0x164,
    0x0, (U256.signextend 0x2 (cw ctx 0xc4)), 0x140, (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
    (poolId ctx), 0x5a6bcfda]) rfl (pc := 0x378b) (nextAt_trie (by decide +kernel))
    (by omega) 4050 rfl fun s463 h463 => ?_
  refine h463.dup hc 2 (v := (U256.signextend 0xf (cw ctx 0xe4))) rfl (pc := 0x378c)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4053 rfl fun s464 h464 =>
    ?_
  refine h464.bin hc (op := .sub) rfl (pc := 0x378d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    ((U256.signextend 0xf (cw ctx 0xe4)) - (cw ctx 0xe4)) rfl 4056 rfl fun s465 h465 => ?_
  refine h465.push hc (pc := 0x378e) [0x30, 0xc8] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x30c8 4059 (by decide +kernel) rfl fun s466 h466 => ?_
  refine (h466.snd_eq F.deltaWidth).jumpi_fall hc (pc := 0x3791) (jumpAt_trie (by decide +kernel))
    (by omega) 4069 rfl fun s467 h467 => ?_
  refine h467.jump hc (pc := 0x3792) (jumpAt_trie (by decide +kernel)) jd15a5 (by omega) 0x15a5
    4077 (by decide +kernel) rfl fun s468 h468 => ?_
  refine h468.jumpdest hc (pc := 0x15a5) (jumpAt_trie (by decide +kernel)) (by omega) 4078 rfl fun
    s469 h469 => ?_
  refine h469.swap hc 3 (S' := [0x140, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
    (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, (poolId ctx),
    0x5a6bcfda]) rfl (pc := 0x15a6) (nextAt_trie (by decide +kernel))
    (by omega) 4081 rfl fun s470 h470 => ?_
  refine h470.push hc (pc := 0x15a7) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 4084 (by decide +kernel) rfl fun s471 h471 => ?_
  refine h471.dup hc 7 (v := 0xa0) rfl (pc := 0x15a9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4087 rfl fun s472 h472 => ?_
  refine h472.bin hc (op := .add) rfl (pc := 0x15aa) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x100 (by decide +kernel) 4090 rfl fun s473 h473 => ?_
  refine h473.mload hc (pc := 0x15ab) (nextAt_trie (by decide +kernel))
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (cw ctx 0x64) (mm15_w100 ctx) 4093 rfl fun s474 h474 => ?_
  refine h474.push hc (pc := 0x15ac) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 4096 (by decide +kernel) rfl fun s475 h475 => ?_
  refine h475.binLow hc (op := .signextend) rfl (pc := 0x15ae) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (cw ctx 0x64)) rfl 4101 rfl fun s476 h476 => ?_
  refine h476.swap hc 7 (S' := [(poolId ctx), 0x140, 0x164, 0x0, (U256.signextend 0x2 (cw ctx
    0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
    (U256.signextend 0x2 (cw ctx 0x64)), 0x5a6bcfda]) rfl (pc := 0x15af)
    (nextAt_trie (by decide +kernel))
    (by omega) 4104 rfl fun s477 h477 => ?_
  refine h477.push hc (pc := 0x15b0) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 4107 (by decide +kernel) rfl fun s478 h478 => ?_
  refine h478.dup hc 2 (v := 0x140) rfl (pc := 0x15b2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4110 rfl fun s479 h479 => ?_
  refine h479.bin hc (op := .add) rfl (pc := 0x15b3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1a0 (by decide +kernel) 4113 rfl fun s480 h480 => ?_
  exact k _ _ (by omega) (by omega) h480

end Blanc.Lift.UniswapV4.PoolManager.GasModify
