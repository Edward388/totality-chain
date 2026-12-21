/-
  lib/acc/AccTabRestrict.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: from a formula for the bit
  language to a formula whose truth table is the witness (steps (2)–(3) of the hNo split, 2026-12-19 23:08 PST).
  projB_app: reading position i of a ++ w is join a (asgB w) |a| i. ext_bitAt: lists of equal length with equal bits
  are equal. tab_rs: if a formula C on inputs a ++ w (a fixed, w ranging over cube m) gives bit j of y0 on the j-th
  word of cube m for every j < 2^m and |y0| = 2^m, then the restriction rs |a| a C (AccRestrict) has truth table
  tabA m (rs |a| a C) = y0.
    sub_ss, projB_app, ext_bitAt, len_tabA, tab_rs
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccChkLBb
import lib.acc.AccRestrict

namespace LibAccTabRestrict
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccEwDegOps
open LibAccAdvice LibAccLChk LibAccEncGBit LibAccRestrict LibAccLayerC

theorem sub_ss (i l : Nat) : i + 1 - (l + 1) = i - l := Nat.succ_sub_succ i l

theorem projB_app (w : List Bool) : ∀ (a : List Bool) (i : Nat), projB i (a ++ w) = join a (asgB w) a.length i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | b :: a, i + 1 => by
    show projB i (a ++ w) = join (b :: a) (asgB w) (a.length + 1) (i + 1)
    rw [projB_app w a i]
    unfold join
    show (match Nat.blt i a.length with | true => nthB a i | false => asgB w (i - a.length)) =
      (match Nat.blt i a.length with | true => nthB a i | false => asgB w (i + 1 - (a.length + 1)))
    rw [sub_ss]

theorem ext_bitAt : ∀ (u v : List Bool), u.length = v.length → (∀ j, j < u.length → bitAt u j = bitAt v j) → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | a :: u, b :: v, h, hb => by
    have h0 : a = b := hb 0 (Nat.succ_pos _)
    rw [h0, ext_bitAt u v (Nat.succ.inj h) (fun j hj => hb (j + 1) (Nat.succ_lt_succ hj))]

theorem len_tabA (m : Nat) (G : AF) : (tabA m G).length = 2 ^ m := by
  show (mapL (fun y => evA (asgB y) G) (cube m)).length = 2 ^ m
  rw [len_mapL, LibAccEwAvg.len_cube]

/-- **The restricted formula tabulates the witness.** -/
theorem tab_rs (C : AF) (a : List Bool) (m : Nat) (y0 : List Bool) (hy : y0.length = 2 ^ m)
    (h : ∀ j, j < 2 ^ m → evA (asgB (a ++ getW (cube m) j)) C = bitAt y0 j) :
    tabA m (rs a.length a C) = y0 := by
  refine ext_bitAt _ _ ((len_tabA m _).trans hy.symm) (fun j hj => ?_)
  rw [len_tabA] at hj
  rw [bitAt_tabA m _ j hj, ev_rs, ← h j hj]
  exact (ev_congr _ _ (fun i => (projB_app (getW (cube m) j) a i).symm) C)

end LibAccTabRestrict

#print axioms LibAccTabRestrict.sub_ss
#print axioms LibAccTabRestrict.projB_app
#print axioms LibAccTabRestrict.ext_bitAt
#print axioms LibAccTabRestrict.len_tabA
#print axioms LibAccTabRestrict.tab_rs
