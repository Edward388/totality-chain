/-
  lib/Root2.lean — T46 shared library (G1536a, theta series of x² + 2y²): −2 is a square mod p when p ≡ 1, 3 (mod 8).

  p = k m + 1 = 2(m + 1) + 1 prime (Prime1 (k m)), h = m + 1 = (p − 1)/2:
    mk_m2      mk (p − 1)·2 = (−1)·2 in ℤ/p
    pw_m2      h ≡ 0, 1 (mod 4) ⇒ (−2)^h = 1          (first supplementary law × GaussTwo2 second supplementary law)
    root2      h ≡ 0, 1 (mod 4) ⇒ ∃ x, p ∣ x² + 2      (Euler's criterion)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussTwo2
import lib.LegNegOne
import lib.Fermat
import lib.Thue

namespace LibRoot2
open LibMod LibGcd LibEulerCrit LibZp LibLeg LibLegMul LibRing

variable (m : Nat)

theorem mk_m2 : mk (k m) (k m * 2)
    = (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) (castN (znR (k m)) 2) := by
  rw [← LibLegNeg.mk_neg_one m]
  apply LibMod.ext
  show md (k m + 1) (k m * 2) = md (k m + 1) (md (k m + 1) (k m) * (castN (znR (k m)) 2).val)
  rw [LibFermat.castN_val]
  exact md_mul (pos (k m)) _ _

theorem pw_m2 (hp : Prime1 (k m)) (hc : (∃ b, m + 1 = 4 * b) ∨ (∃ b, m + 1 = 4 * b + 1)) :
    pw (znR (k m)) ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) (castN (znR (k m)) 2)) (m + 1)
      = (znR (k m)).one := by
  rw [LibCentralBinom2.pw_mul]
  rcases hc with ⟨b, hb⟩ | ⟨b, hb⟩
  · have e1 := LibWilson.pw_neg_one_even (znR (k m)) (2 * b)
    rw [show 2 * (2 * b) = m + 1 by rw [hb]; lib_nat] at e1
    have hpos : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have e2 := LibGaussTwo2.two_pow_even (m + 1) hp (2 * b) (by rw [hb]; lib_nat) hpos
    have e3 := LibWilson.pw_neg_one_even (znR (k m)) b
    rw [e1]
    show (znR (k m)).mul (znR (k m)).one (pw (znR (2 * (m + 1))) (castN (znR (2 * (m + 1))) 2) (m + 1)) = _
    rw [e2]
    show (znR (k m)).mul (znR (k m)).one (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (2 * b)) = _
    rw [e3]; lib_ring
  · have e1 := LibLegJac.pw_neg_one_odd m (2 * b)
    rw [show 2 * (2 * b) + 1 = m + 1 by rw [hb]; lib_nat] at e1
    have e2 := LibGaussTwo2.two_pow_odd (m + 1) hp (2 * b) (by rw [hb]; lib_nat)
    have e3 := LibLegJac.pw_neg_one_odd m b
    rw [e1]
    show (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) (pw (znR (2 * (m + 1))) (castN (znR (2 * (m + 1))) 2) (m + 1)) = _
    rw [e2]
    show (znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (2 * b + 1)) = _
    rw [e3]; lib_ring

theorem root2 (hp : Prime1 (k m)) (hc : (∃ b, m + 1 = 4 * b) ∨ (∃ b, m + 1 = 4 * b + 1)) :
    ∃ x : Nat, IDv ((k m + 1 : Nat) : Int) ((x : Int) * x + 2) := by
  have hpw := pw_m2 m hp hc
  have ha : mk (k m) (k m * 2) ≠ (znR (k m)).zero := fun e => by
    rw [mk_m2 m] at e
    rw [e] at hpw
    have z : pw (znR (k m)) (znR (k m)).zero (m + 1) = (znR (k m)).zero := by
      show (znR (k m)).mul (pw (znR (k m)) (znR (k m)).zero m) (znR (k m)).zero = _; lib_ring
    rw [z] at hpw
    exact LibGaussTwo2.one_ne (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hpw.symm
  have hcr := (euler_criterion m hp (mk (k m) (k m * 2)) ha).1 (by rw [mk_m2 m]; exact hpw)
  have ht : QRChain.legB (k m + 1) (k m * 2) = true := (legB_sq_iff m (k m * 2)).2 hcr
  obtain ⟨x, hx⟩ := (QRChain.legB_iff (k m) (k m * 2)).1 ht
  rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at hx
  obtain ⟨c, hc'⟩ := LibThue.idv_of_md hx
  refine ⟨x, c + 2, ?_⟩
  have e1 : ((k m * 2 : Nat) : Int) = ((k m : Nat) : Int) * 2 := rfl
  have e2 : ((k m + 1 : Nat) : Int) = ((k m : Nat) : Int) + 1 := rfl
  have e3 : ((x * x : Nat) : Int) = (x : Int) * x := rfl
  rw [e1, e3] at hc'
  rw [e2] at hc' ⊢
  have : (x : Int) * x = ((k m : Nat) : Int) * 2 + (((k m : Nat) : Int) + 1) * c := by
    rw [← hc']; lib_int
  rw [this]; lib_int

end LibRoot2

#print axioms LibRoot2.mk_m2
#print axioms LibRoot2.pw_m2
#print axioms LibRoot2.root2
