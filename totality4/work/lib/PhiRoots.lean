/-
  lib/PhiRoots.lean — T46 shared library (G1636): if ζ has order ℓ = n + 2 in a ring without zero divisors,
  then ζ, ζ^2, …, ζ^(ℓ−1) are ℓ − 1 distinct roots of Φ_ℓ (as roots of the lower-coefficient form used by phiR).

    pw_ne_succ    ζ^(i+1) ≠ ζ^(j+1) for i < j ≤ n
    roots_dist    z_j = ζ^(j+1) (j ≤ n) are pairwise distinct
    roots_phi     each z_j is a root of Φ_ℓ:  Σ_{i≤n} z_j^i + z_j^(n+1) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PhiRed
import lib.Euler
import lib.KumRing

namespace LibPhiRoots
open DetChain LibRing LibPhiRed LibQuotEval

variable {R : Type} (K : CRing R) (n : Nat) (ζ : R) (hζ : pw K ζ (n + 2) = K.one)
  (ho : ∀ i, 0 < i → i < n + 2 → pw K ζ i ≠ K.one)

include hζ ho in
theorem pw_ne_succ (i j : Nat) (hij : i < j) (hj : j < n + 1) : pw K ζ (i + 1) ≠ pw K ζ (j + 1) := fun e => by
  obtain ⟨d, hd⟩ := LibKumRing.le_split (i + 1) j hij
  obtain ⟨f, hf⟩ := LibKumRing.le_split (i + 1) (n + 2) (Nat.le_trans (Nat.lt_trans hij hj) (Nat.le_succ (n + 1)))
  have e1 : pw K ζ (j + 1) = K.mul (pw K ζ (d + 1)) (pw K ζ (i + 1)) := by
    rw [show j + 1 = (d + 1) + (i + 1) by rw [hd, Nat.add_right_comm], LibEuler.pw_add_r]
  have e2 : K.mul (pw K ζ f) (pw K ζ (i + 1)) = K.one := by rw [← LibEuler.pw_add_r, ← hf, hζ]
  have e3 : pw K ζ (d + 1) = K.one := by
    have e4 : K.mul (pw K ζ f) (pw K ζ (i + 1)) = K.mul (pw K ζ f) (K.mul (pw K ζ (d + 1)) (pw K ζ (i + 1))) := by rw [← e1, e]
    rw [e2] at e4
    rw [show K.mul (pw K ζ f) (K.mul (pw K ζ (d + 1)) (pw K ζ (i + 1))) = K.mul (pw K ζ (d + 1)) (K.mul (pw K ζ f) (pw K ζ (i + 1))) by
      generalize pw K ζ f = a; generalize pw K ζ (d + 1) = b; generalize pw K ζ (i + 1) = c; lib_ring, e2] at e4
    rw [e4]; lib_ring
  have hb : d + 1 < n + 2 := by
    have h1 : d + 1 ≤ j := by rw [hd]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le i)) d
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_trans hj (Nat.lt_succ_self (n + 1)))
  exact ho (d + 1) (Nat.succ_pos d) hb e3

include hζ ho in
/-- **The ζ^(j+1), j ≤ n, are pairwise distinct.** -/
theorem roots_dist : ∀ i j, i < n + 1 → j < n + 1 → i ≠ j → pw K ζ (i + 1) ≠ pw K ζ (j + 1) := fun i j hi hj hij =>
  match Nat.lt_or_ge i j with
  | .inl h => pw_ne_succ K n ζ hζ ho i j h hj
  | .inr h => fun e => pw_ne_succ K n ζ hζ ho j i (Nat.lt_of_le_of_ne h (fun e' => hij e'.symm)) hi e.symm

include hζ ho in
/-- **Each ζ^(j+1), j ≤ n, is a root of Φ_ℓ.** -/
theorem roots_phi (hK : NoZD K) (j : Nat) (hj : j < n + 1) :
    K.add (evS K (castZ K) (pw K ζ (j + 1)) (phig n) (n + 1)) (pw K (pw K ζ (j + 1)) (n + 1)) = K.zero := by
  refine phi_root K hK n (pw K ζ (j + 1)) ?_ (ho (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj))
  rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hζ]; exact LibFermat.pw_one K _

end LibPhiRoots

#print axioms LibPhiRoots.pw_ne_succ
#print axioms LibPhiRoots.roots_dist
#print axioms LibPhiRoots.roots_phi
