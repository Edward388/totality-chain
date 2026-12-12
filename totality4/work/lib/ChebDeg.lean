/-
  lib/ChebDeg.lean — T46 shared library: degree bound and leading coefficient of every solution of the
  Chebyshev recurrence (lib/ChebRec), and for T_n, U_n, over any commutative ring:
    rec_vb       Rec S, deg S_0 ≤ 0, deg S_1 ≤ 1  ⇒  deg S_n ≤ n           (VB of lib/CompTop)
    rec_top      [x^(n+2)] S_(n+2) = 2 [x^(n+1)] S_(n+1)
    T_deg, T_top     deg T_n ≤ n,  [x^(n+1)] T_(n+1) = 2^n
    U_deg, U_top     deg U_n ≤ n,  [x^n] U_n = 2^n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebU
import lib.CompTop

namespace LibChebDeg
open DetChain LibRing LibPoly LibSylvRes LibChebPoly LibChebRec LibChebU LibCompTop

variable {R : Type} (K : CRing R)

theorem rec_vb_pair (S : Nat → List R) (hS : Rec K S) (h0 : VB K (S 0) 0) (h1 : VB K (S 1) 1) :
    ∀ n, And (VB K (S n) n) (VB K (S (n + 1)) (n + 1))
  | 0 => ⟨h0, h1⟩
  | n + 1 => by
    have p := rec_vb_pair S hS h0 h1 n
    refine ⟨p.2, fun k hk => ?_⟩
    cases k with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ j =>
      have hj : n + 1 < j := Nat.lt_of_succ_lt_succ hk
      rw [(hS n).2 j, p.2 j hj, p.1 (j + 1) (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_trans hj (Nat.lt_succ_self j)))]
      show K.add (K.mul (two K) K.zero) (K.neg K.zero) = K.zero; lib_ring

theorem rec_vb (S : Nat → List R) (hS : Rec K S) (h0 : VB K (S 0) 0) (h1 : VB K (S 1) 1) (n : Nat) : VB K (S n) n :=
  (rec_vb_pair K S hS h0 h1 n).1

theorem rec_top (S : Nat → List R) (hS : Rec K S) (h0 : VB K (S 0) 0) (h1 : VB K (S 1) 1) (n : Nat) :
    cf K (S (n + 2)) (n + 2) = K.mul (two K) (cf K (S (n + 1)) (n + 1)) := by
  rw [show n + 2 = (n + 1) + 1 from rfl, (hS n).2 (n + 1),
    rec_vb K S hS h0 h1 n (n + 1 + 1) (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n + 1)))]
  show K.add _ (K.neg K.zero) = _; lib_ring

theorem T_vb0 : VB K (chT K 0) 0 := fun k hk => by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k => rfl

theorem T_vb1 : VB K (chT K 1) 1 := fun k hk => by
  rcases k with _ | _ | k
  · exact absurd hk (Nat.not_lt_zero _)
  · exact absurd hk (Nat.lt_irrefl 1)
  · rfl

theorem U_vb0 : VB K (chU K 0) 0 := T_vb0 K

theorem U_vb1 : VB K (chU K 1) 1 := fun k hk => by
  rcases k with _ | _ | k
  · exact absurd hk (Nat.not_lt_zero _)
  · exact absurd hk (Nat.lt_irrefl 1)
  · rfl

theorem T_deg (n : Nat) : VB K (chT K n) n := rec_vb K (chT K) (rec_T K) (T_vb0 K) (T_vb1 K) n

theorem U_deg (n : Nat) : VB K (chU K n) n := rec_vb K (chU K) (rec_U K) (U_vb0 K) (U_vb1 K) n

/-- **Leading coefficient of T_(n+1) is 2^n.** -/
theorem T_top : ∀ n : Nat, cf K (chT K (n + 1)) (n + 1) = pw K (two K) n
  | 0 => rfl
  | n + 1 => by
    rw [rec_top K (chT K) (rec_T K) (T_vb0 K) (T_vb1 K) n, T_top n]
    show _ = K.mul (pw K (two K) n) (two K); lib_ring

/-- **Leading coefficient of U_n is 2^n.** -/
theorem U_top : ∀ n : Nat, cf K (chU K n) n = pw K (two K) n
  | 0 => rfl
  | 1 => by show two K = K.mul K.one (two K); lib_ring
  | n + 2 => by
    rw [rec_top K (chU K) (rec_U K) (U_vb0 K) (U_vb1 K) n, U_top (n + 1)]
    show _ = K.mul (pw K (two K) (n + 1)) (two K); lib_ring

end LibChebDeg

#print axioms LibChebDeg.rec_vb_pair
#print axioms LibChebDeg.rec_vb
#print axioms LibChebDeg.rec_top
#print axioms LibChebDeg.T_vb0
#print axioms LibChebDeg.T_vb1
#print axioms LibChebDeg.U_vb0
#print axioms LibChebDeg.U_vb1
#print axioms LibChebDeg.T_deg
#print axioms LibChebDeg.U_deg
#print axioms LibChebDeg.T_top
#print axioms LibChebDeg.U_top
