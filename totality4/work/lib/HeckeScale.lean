/-
  lib/HeckeScale.lean — T46 shared library (G1519a): simultaneous eigenvectors without the normalization a_1 = 1.

    hecke_scale   a, b simultaneous T_q eigenvectors with the same eigenvalues, b_1 = 1  ⇒  a(n) = a(1)·b(n), n > 0
    eis_scale     the same with b = χ₁ ⋆ χ₂ (LibEisGen.e)
  (theta series of forms with more than two units have a_1 = #units / 2 ≠ 1.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeUnique
import lib.HeckeLin
import lib.EisGen

namespace LibHeckeScale
open DetChain LibRing LibHeckeOp LibPrimePow

variable {R : Type} (K : CRing R)

theorem hecke_scale (c l : Nat → R) (a b : Nat → R)
    (ha : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (l q) (a n))
    (hb : ∀ q, Prime q → ∀ n, hk K q (c q) b n = K.mul (l q) (b n))
    (hb1 : b 1 = K.one) {n : Nat} (hn : 0 < n) : a n = K.mul (a 1) (b n) := by
  let f : Nat → R := fun i => K.add (b i) (K.add (a i) (K.mul (K.neg (a 1)) (b i)))
  have hf : ∀ q, Prime q → ∀ m, hk K q (c q) f m = K.mul (l q) (f m) := fun q hq m => by
    show hk K q (c q) (fun i => K.add (b i) (K.add (a i) (K.mul (K.neg (a 1)) (b i)))) m = _
    rw [LibHeckeLin.hk_add, LibHeckeLin.hk_add, LibHeckeLin.hk_smul, ha q hq, hb q hq]
    show K.add (K.mul (l q) (b m)) (K.add (K.mul (l q) (a m)) (K.mul (K.neg (a 1)) (K.mul (l q) (b m))))
      = K.mul (l q) (K.add (b m) (K.add (a m) (K.mul (K.neg (a 1)) (b m))))
    lib_ring
  have hf1 : f 1 = K.one := by
    show K.add (b 1) (K.add (a 1) (K.mul (K.neg (a 1)) (b 1))) = K.one
    rw [hb1]; lib_ring
  have e := LibHeckeUnique.hecke_unique K c l f b hf hb hf1 hb1 hn
  have e' : K.add (b n) (K.add (a n) (K.mul (K.neg (a 1)) (b n))) = b n := e
  have : a n = K.add (K.add (K.add (b n) (K.add (a n) (K.mul (K.neg (a 1)) (b n)))) (K.neg (b n))) (K.mul (a 1) (b n)) := by
    lib_ring
  rw [this, e']; lib_ring

theorem eis_scale (χ₁ χ₂ : Nat → R) (h₁ : LibDirTwist.CMult K χ₁) (h₂ : LibDirTwist.CMult K χ₂) (a : Nat → R)
    (heig : ∀ p, Prime p → ∀ n, hk K p (K.mul (χ₁ p) (χ₂ p)) a n = K.mul (K.add (χ₁ p) (χ₂ p)) (a n))
    {n : Nat} (hn : 0 < n) : a n = K.mul (a 1) (LibEisGen.e K χ₁ χ₂ n) :=
  hecke_scale K (fun p => K.mul (χ₁ p) (χ₂ p)) (fun p => K.add (χ₁ p) (χ₂ p)) a (LibEisGen.e K χ₁ χ₂) heig
    (fun p hp k => by rw [← LibEisGen.e_prime K χ₁ χ₂ h₁ h₂ hp]; exact LibEisGen.e_eig K χ₁ χ₂ h₁ h₂ p hp k)
    (LibEisGen.e_one K χ₁ χ₂ h₁ h₂) hn

end LibHeckeScale

#print axioms LibHeckeScale.hecke_scale
#print axioms LibHeckeScale.eis_scale
