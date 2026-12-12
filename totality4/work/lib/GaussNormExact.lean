/-
  lib/GaussNormExact.lean — T46 shared library (G1666): the norm of the quadratic Gauss sum is ±(ℓ*)^((ℓ−1)/2),
  ℓ* = (−1/ℓ)·ℓ (ℓ = n + 2 = k m + 1 prime, n ≥ 1).

    sq_eq_sq      x·x = y·y in ℤ ⇒ x = y ∨ x = −y
    pw_two_mul    s^(2j) = (s^j)·(s^j)
    gauss_norm_exact  N(g) = ±(ℓ*)^((ℓ−1)/2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussStar

namespace LibGaussNormExact
open DetChain LibRing LibInt

theorem sq_eq_sq (x y : Int) (h : intR.mul x x = intR.mul y y) : x = y ∨ x = intR.neg y := by
  have e : intR.mul (intR.add x (intR.neg y)) (intR.add x y) = intR.zero := by
    have : intR.mul (intR.add x (intR.neg y)) (intR.add x y) = intR.add (intR.mul x x) (intR.neg (intR.mul y y)) := by lib_ring
    rw [this, h]; lib_ring
  cases int_noZD _ _ e with
  | inl h1 => exact Or.inl (by
      have : x = intR.add (intR.add x (intR.neg y)) y := by lib_ring
      rw [this, h1]; lib_ring)
  | inr h2 => exact Or.inr (by
      have : x = intR.add (intR.add x y) (intR.neg y) := by lib_ring
      rw [this, h2]; lib_ring)

theorem pw_two_mul (s : Int) : ∀ j, pw intR s (2 * j) = intR.mul (pw intR s j) (pw intR s j)
  | 0 => by show intR.one = intR.mul intR.one intR.one; lib_ring
  | j + 1 => by
    show pw intR s (2 * j + 1 + 1) = intR.mul (intR.mul (pw intR s j) s) (intR.mul (pw intR s j) s)
    show intR.mul (intR.mul (pw intR s (2 * j)) s) s = _
    rw [pw_two_mul s j]; generalize pw intR s j = u; lib_ring

open LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibNormPhi in
/-- **N(g) = ±(ℓ*)^((ℓ−1)/2).** -/
theorem gauss_norm_exact (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (m : Nat) (hp : LibZp.Prime1 (LibEulerCrit.k m))
    (hm : n + 1 = LibEulerCrit.k m) :
    let s := intR.mul (LibLeg.leg m ((LibMod.znR (LibEulerCrit.k m)).neg (LibMod.znR (LibEulerCrit.k m)).one)) (Int.ofNat (LibEulerCrit.k m + 1))
    nP n (LibGaussSum.gsum m (phiR n) (tt intR n)) = pw intR s (m + 1) ∨
      nP n (LibGaussSum.gsum m (phiR n) (tt intR n)) = intR.neg (pw intR s (m + 1)) := by
  intro s
  have h := LibGaussStar.gauss_norm n hn hl m hp hm
  rw [show n + 1 = 2 * (m + 1) from hm, pw_two_mul] at h
  exact sq_eq_sq _ _ h

end LibGaussNormExact

#print axioms LibGaussNormExact.sq_eq_sq
#print axioms LibGaussNormExact.pw_two_mul
#print axioms LibGaussNormExact.gauss_norm_exact
