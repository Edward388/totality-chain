/-
  lib/TwoSquare.lean — T46 shared library, cycle 316 (G4-3): the second supplementary law.

  p = 2m + 3 prime, h = m + 1 = (p − 1)/2, 𝔽_p = znR (k m):
    two_sq       h ≡ 0, 3 (mod 4)  (p ≡ ±1 mod 8) ⇒ ∃ y, y² = 2
    two_nonsq    h ≡ 1, 2 (mod 4)  (p ≡ ±3 mod 8) ⇒ ∀ y, y² ≠ 2
  (GaussTwo2.two_pow + EulerFF.euler_hard / euler_sq; 𝔽_p as FFSum data (FFInst).)
  Lean 4 core only, no axioms.
-/
import lib.GaussTwo2
import lib.EulerFF2
import lib.Wilson

namespace LibTwoSquare
open DetChain LibRing LibMod LibZp LibEulerCrit LibFFInst LibGaussTwo2 LibLegSum

variable (m : Nat) (hp : Prime1 (k m))

theorem neg_one_pow_even (K : CRing (ZN (k m))) (b : Nat) : pw K (K.neg K.one) (2 * b) = K.one := LibWilson.pw_neg_one_even K b

theorem neg_one_pow_odd (K : CRing (ZN (k m))) (b : Nat) : pw K (K.neg K.one) (2 * b + 1) = K.neg K.one := by
  show K.mul (pw K (K.neg K.one) (2 * b)) (K.neg K.one) = _
  rw [LibWilson.pw_neg_one_even]; lib_ring

include hp in
theorem pow_eq_one (b : Nat) (h : m + 1 = 4 * b ∨ m + 1 = 4 * b + 3) :
    pw (znR (k m)) (castN (znR (k m)) 2) (m + 1) = (znR (k m)).one := by
  cases h with
  | inl e =>
    rw [two_pow_even (m + 1) hp (2 * b) (by rw [e]; lib_nat) (Nat.succ_le_succ (Nat.zero_le m))]
    exact neg_one_pow_even m _ b
  | inr e =>
    rw [two_pow_odd (m + 1) hp (2 * b + 1) (by rw [e]; lib_nat), show 2 * b + 1 + 1 = 2 * (b + 1) by lib_nat]
    exact neg_one_pow_even m _ (b + 1)

include hp in
theorem pow_eq_neg (b : Nat) (h : m + 1 = 4 * b + 1 ∨ m + 1 = 4 * b + 2) :
    pw (znR (k m)) (castN (znR (k m)) 2) (m + 1) = (znR (k m)).neg (znR (k m)).one := by
  cases h with
  | inl e =>
    rw [two_pow_odd (m + 1) hp (2 * b) (by rw [e]; lib_nat)]
    exact neg_one_pow_odd m _ b
  | inr e =>
    rw [two_pow_even (m + 1) hp (2 * b + 1) (by rw [e]; lib_nat) (Nat.succ_le_succ (Nat.zero_le m))]
    exact neg_one_pow_odd m _ b

theorem hlen : (allZN m).length = 2 * m + 1 + 2 := by
  rw [LibJac.len_allZN m]; show 2 * (m + 1) + 1 = 2 * m + 1 + 2; lib_nat

include hp in
/-- **p ≡ ±1 (mod 8) ⇒ 2 is a square.** -/
theorem two_sq (b : Nat) (h : m + 1 = 4 * b ∨ m + 1 = 4 * b + 3) : ∃ y, (znR (k m)).mul y y = castN (znR (k m)) 2 :=
  LibEulerFF.euler_hard (znR (k m)) (zp_noZD (k m) hp) (LibCubicCrit.one_ne_zero' m) (allZN m) (dist_allZN m)
    (mem_allZN m) (2 * m + 1) (hlen m) (fun x hx => LibFermat.fermat_unit (k m) hp x hx) (m + 1) (by lib_nat)
    (castN (znR (k m)) 2) (pow_eq_one m hp b h)

include hp in
/-- **p ≡ ±3 (mod 8) ⇒ 2 is not a square.** -/
theorem two_nonsq (b : Nat) (h : m + 1 = 4 * b + 1 ∨ m + 1 = 4 * b + 2) (y : ZN (k m)) :
    (znR (k m)).mul y y ≠ castN (znR (k m)) 2 := fun e => by
  have hy : y ≠ (znR (k m)).zero := fun e0 => by
    rw [e0] at e
    have h2 : castN (znR (k m)) 2 = (znR (k m)).zero := by rw [← e]; lib_ring
    have := pow_eq_neg m hp b h
    rw [h2, show m + 1 = m + 1 from rfl] at this
    have z : pw (znR (k m)) (znR (k m)).zero (m + 1) = (znR (k m)).zero := by
      show (znR (k m)).mul (pw (znR (k m)) (znR (k m)).zero m) (znR (k m)).zero = _; lib_ring
    rw [z] at this
    exact LibCubicCrit.one_ne_zero' m (by
      have : (znR (k m)).one = (znR (k m)).neg (znR (k m)).zero := by rw [this]; lib_ring
      rw [this]; lib_ring)
  have h1 := LibEulerFF.euler_sq (znR (k m)) (2 * m + 1) (fun x hx => LibFermat.fermat_unit (k m) hp x hx) (m + 1)
    (by lib_nat) y hy
  rw [e, pow_eq_neg m hp b h] at h1
  exact LibEulerFF2.neg_ne_one (znR (k m)) (zp_noZD (k m) hp) (LibCubicCrit.one_ne_zero' m) (allZN m) (dist_allZN m)
    (mem_allZN m) (2 * m + 1) (hlen m) (fun x hx => LibFermat.fermat_unit (k m) hp x hx) (m + 1) (by lib_nat) h1

end LibTwoSquare
#print axioms LibTwoSquare.two_sq
#print axioms LibTwoSquare.two_nonsq

#print axioms LibTwoSquare.neg_one_pow_even
#print axioms LibTwoSquare.neg_one_pow_odd
#print axioms LibTwoSquare.pow_eq_one
#print axioms LibTwoSquare.pow_eq_neg
#print axioms LibTwoSquare.hlen
