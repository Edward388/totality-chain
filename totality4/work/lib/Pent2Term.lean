/-
  lib/Pent2Term.lean — T46 shared library (G1098a): the square of the pentagonal sum, termwise.

    H Y j k = (−1)^{j+k} Y^{p(j)+p(k)},  p(t) = t(3t+1)/2  (Cl6Term.C1)
    hfac_even   H(σ−δ, σ+δ)   =  Y^{σ(3σ+1)} · Y^{3δ²}
    hfac_odd    H(σ−δ, σ+δ+1) = −Y^{3σ²+4σ+2} · Y^{3δ(δ+1)}
    E1p σ = 3σ²+4σ+2 (ℤ → ℕ), suppJ', suppK' (H vanishes outside the window when Y is nilpotent)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Dissect3

namespace LibPent2Term
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibQuintTerm LibCl6Term LibQBinom

def E1p : Int → Nat
  | Int.ofNat n => 3 * n * n + 4 * n + 2
  | Int.negSucc n => 3 * n * n + 2 * n + 1

theorem c_E1p : ∀ s : Int, Int.ofNat (E1p s) = 3 * s * s + 4 * s + 2
  | Int.ofNat n => by show 3 * Int.ofNat n * Int.ofNat n + 4 * Int.ofNat n + 2 = _; rfl
  | Int.negSucc n => by show 3 * Int.ofNat n * Int.ofNat n + 2 * Int.ofNat n + 1 = 3 * -(Int.ofNat n + 1) * -(Int.ofNat n + 1) + 4 * -(Int.ofNat n + 1) + 2; lib_int

theorem ex_even (s d : Int) : C1 (s - d) + C1 (s + d) = D0 s + 3 * sqN d := by
  apply nat_eq; apply cancel2
  show 2 * (Int.ofNat (C1 (s - d)) + Int.ofNat (C1 (s + d))) = 2 * (Int.ofNat (D0 s) + 3 * Int.ofNat (sqN d))
  rw [show ∀ a b : Int, 2 * (a + b) = 2 * a + 2 * b from fun a b => by lib_int, show ∀ a b : Int, 2 * (a + b) = 2 * a + 2 * b from fun a b => by lib_int,
    c2_C1, c2_C1, c_D0, show 2 * (3 * Int.ofNat (sqN d)) = 6 * Int.ofNat (sqN d) by lib_int, c_sqN]; lib_int

theorem ex_odd (s d : Int) : C1 (s - d) + C1 (s + d + 1) = E1p s + 3 * prN d := by
  apply nat_eq; apply cancel2
  show 2 * (Int.ofNat (C1 (s - d)) + Int.ofNat (C1 (s + d + 1))) = 2 * (Int.ofNat (E1p s) + 3 * Int.ofNat (prN d))
  rw [show ∀ a b : Int, 2 * (a + b) = 2 * a + 2 * b from fun a b => by lib_int, show ∀ a b : Int, 2 * (a + b) = 2 * a + 2 * b from fun a b => by lib_int,
    c2_C1, c2_C1, c_E1p, show 2 * (3 * Int.ofNat (prN d)) = 6 * Int.ofNat (prN d) by lib_int, c_prN]; lib_int

section H
variable {R : Type} (K : CRing R) (Y : R)

def H (j k : Int) : R := K.mul (K.mul (sg K j) (sg K k)) (pw K Y (C1 j + C1 k))

theorem hfac_even (s d : Int) : H K Y (s - d) (s + d) = K.mul (pw K Y (D0 s)) (pw K Y (3 * sqN d)) := by
  unfold H
  rw [ex_even, LibLucasDbl.pw_add' K Y, ← sg_add, show s - d + (s + d) = s + s by lib_int, sg_two]
  lib_ring

theorem hfac_odd (s d : Int) : H K Y (s - d) (s + d + 1) = K.neg (K.mul (pw K Y (E1p s)) (pw K Y (3 * prN d))) := by
  unfold H
  rw [ex_odd, LibLucasDbl.pw_add' K Y, ← sg_add, show s - d + (s + d + 1) = (s + s) + 1 by lib_int, sg_add, sg_two]
  show K.mul (K.mul K.one (K.mul K.one (K.neg K.one))) _ = _
  lib_ring

end H

theorem C1_pos_big (c : Nat) : c ≤ C1 (Int.ofNat c) := by
  show c ≤ 3 * tri c + 2 * c
  exact Nat.le_trans (Nat.le_mul_of_pos_left c (by decide)) (Nat.le_add_left _ _)
theorem C1_neg_big (c : Nat) : c + 1 ≤ C1 (- Int.ofNat (c + 1)) := by
  show c + 1 ≤ 3 * tri (c + 1) + (c + 1)
  exact Nat.le_add_left _ _

section Supp
variable {R : Type} (K : CRing R) (Y : R) (r : Nat) (hP : ∀ e, r < e → pw K Y e = K.zero)

include hP in
theorem H_zero (j k : Int) (h : r < C1 j + C1 k) : H K Y j k = K.zero := by
  unfold H; rw [hP _ h]; lib_ring

include hP in
theorem H_zero_j (n : Nat) (hn : r < n) (i : Nat) (k : Int) : H K Y (Int.ofNat (n + 1 + i)) k = K.zero ∧ H K Y (- Int.ofNat (n + 1 + i)) k = K.zero := by
  constructor
  · apply H_zero K Y r hP
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_succ n) (Nat.le_trans (Nat.le_add_right _ i) (C1_pos_big _)))) (Nat.le_add_right _ _)
  · apply H_zero K Y r hP
    rw [show n + 1 + i = (n + i) + 1 by lib_nat]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_succ n) (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n i)) (C1_neg_big _)))) (Nat.le_add_right _ _)

include hP in
theorem H_zero_k (n : Nat) (hn : r < n) (i : Nat) (j : Int) : H K Y j (Int.ofNat (n + 1 + i)) = K.zero ∧ H K Y j (- Int.ofNat (n + 1 + i)) = K.zero := by
  constructor
  · apply H_zero K Y r hP
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_succ n) (Nat.le_trans (Nat.le_add_right _ i) (C1_pos_big _)))) (Nat.le_add_left _ _)
  · apply H_zero K Y r hP
    rw [show n + 1 + i = (n + i) + 1 by lib_nat]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_succ n) (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n i)) (C1_neg_big _)))) (Nat.le_add_left _ _)

end Supp

end LibPent2Term

#print axioms LibPent2Term.hfac_even
#print axioms LibPent2Term.hfac_odd
#print axioms LibPent2Term.H_zero_j
#print axioms LibPent2Term.H_zero_k

#print axioms LibPent2Term.c_E1p
#print axioms LibPent2Term.ex_even
#print axioms LibPent2Term.ex_odd
#print axioms LibPent2Term.C1_pos_big
#print axioms LibPent2Term.C1_neg_big
#print axioms LibPent2Term.H_zero
