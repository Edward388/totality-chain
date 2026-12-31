/-
  lib/CompanionCols.lean — T46 shared library, cycle 411 (G76c1, G76c2): entries of companion-matrix products and columns beyond the boundary.

  C = LibCompanion.comp c n, itv v k = C^k v:
    cv_zero      (C v)_0 = −c_0 v_n
    cv_succ      i < n ⇒ (C v)_{i+1} = v_i − c_{i+1} v_n
    beyond       i ≤ n, i + k = n + 1 + s ⇒ C^k e_i = C^s (−c)     (pointwise)
    below        i + k ≤ n ⇒ C^k e_i = e_{i+k}
  (Table for Newton's identities k ≤ n+1: the terms of tr C^k are 0 if i + k ≤ n, otherwise (C^s(−c))_i.)
  Lean 4 core only, no axioms.
-/
import lib.PowTrace

namespace LibCompanionCols
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibCompanionCH LibCompanionCH2

variable {R : Type} (K : CRing R) (c : Nat → R) (n : Nat)

theorem cv_split (v : Nat → R) (i : Nat) :
    mvec (toSemi K) (n + 1) (comp K c n) v i
      = K.add (sum (toSemi K) (fun j => K.mul (cond (Nat.beq i (j + 1)) K.one K.zero) (v j)) (rng n))
          (K.mul (K.neg (c i)) (v n)) := by
  show sum (toSemi K) (fun j => K.mul (comp K c n i j) (v j)) (rng (n + 1)) = _
  rw [LibDetRankOne.sum_snoc]
  rw [sum_ext_mem (toSemi K) _ (fun j => K.mul (cond (Nat.beq i (j + 1)) K.one K.zero) (v j)) (rng n) (fun j hj => by
    show K.mul (cond (Nat.beq j n) (K.neg (c i)) (cond (Nat.beq i (j + 1)) K.one K.zero)) (v j) = _
    rw [LibDetAlt.beq_ne (Nat.ne_of_lt (LibBinom.mem_rng hj))]; rfl)]
  show K.add _ (K.mul (cond (Nat.beq n n) (K.neg (c i)) _) (v n)) = _
  rw [LibMod.beq_self]; rfl

theorem cv_zero (v : Nat → R) : mvec (toSemi K) (n + 1) (comp K c n) v 0 = K.mul (K.neg (c 0)) (v n) := by
  rw [cv_split, sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by
    show K.mul (cond (Nat.beq 0 (j + 1)) K.one K.zero) (v j) = K.zero
    show K.mul K.zero (v j) = K.zero; lib_ring)]
  rw [show sum (toSemi K) (fun _ => K.zero) (rng n) = K.zero from sum_zero (toSemi K) _]
  lib_ring

theorem cv_succ (v : Nat → R) (i : Nat) (hi : i < n) :
    mvec (toSemi K) (n + 1) (comp K c n) v (i + 1) = K.add (v i) (K.mul (K.neg (c (i + 1))) (v n)) := by
  rw [cv_split, sum_ext (toSemi K) _ (fun j => K.mul (indK (toSemi K) (decide (j = i))) (v j)) (fun j => by
    cases Nat.decEq j i with
    | isTrue e => rw [e, LibMod.beq_self, decide_eq_true rfl]; rfl
    | isFalse e => rw [LibDetAlt.beq_ne (fun h => e (Nat.succ.inj h).symm), decide_eq_false e]; rfl)]
  rw [LibDetKernel.pick_rng K n i hi]

def negc : Nat → R := fun l => K.neg (c l)

theorem beyond (i k s : Nat) (hi : i ≤ n) (hs : i + k = n + 1 + s) (l : Nat) :
    itv K c n (ev K i) k l = itv K c n (negc K c) s l := by
  rw [LibPowSumRec.col_shift K c n i hi, hs, show n + 1 + s = (n + 1) + s from rfl, ← itv_shift]
  exact itv_congr K c n _ _ (fun l => by rw [← it_itv, it_top]; rfl) s l

theorem below (i k : Nat) (hik : i + k ≤ n) (l : Nat) : itv K c n (ev K i) k l = ev K (i + k) l := by
  rw [LibPowSumRec.col_shift K c n i (Nat.le_trans (Nat.le_add_right i k) hik), ← it_itv, it_e K c n (i + k) hik]

end LibCompanionCols

#print axioms LibCompanionCols.cv_zero
#print axioms LibCompanionCols.cv_succ
#print axioms LibCompanionCols.beyond
#print axioms LibCompanionCols.below

#print axioms LibCompanionCols.cv_split
