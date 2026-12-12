/-
  lib/GaussFrobFF.lean — T46 shared library, cycle 359 (G31): Frobenius for Gauss sums over a general finite field.

  Finite field element list els, value ring E of characteristic ℓ = k + 1 (prime), ψ additive (ψ(0) = 1):
    psi_pow          ψ(x)^m = ψ(m·x)
    gauss_frob_ff    χ(x)^ℓ = χ'(x), χ' multiplicative (χ'χ̄' = 1), a = ℓ·1 ≠ 0 in 𝔽 ⇒ G(χ)^ℓ = χ̄'(a) G(χ')
    gauss_frob_quad  quadratic η (η^ℓ = η, η² = 1):  G(η)^ℓ = η(ℓ) G(η)
  (General finite field / general character version of GaussFrob (cycle 56, 𝔽_p and the Legendre symbol); Frob.frob_sum, JacobiNorm.gauss_shift.)
  Lean 4 core only, no axioms.
-/
import lib.TernaryZ
import lib.Frob

namespace LibGaussFrobFF
open DetChain LibRing LibSum LibSemi LibLegSum LibPoly LibGaussJacobi

variable {R : Type} [DecidableEq R] (K : CRing R) {E : Type} (KE : CRing E)
  (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (ψ : R → E)
  (hψ : ∀ x y, ψ (K.add x y) = KE.mul (ψ x) (ψ y)) (hψ0 : ψ K.zero = KE.one)

include hψ hψ0 in
omit [DecidableEq R] in
theorem psi_pow (x : R) : ∀ m, pw KE (ψ x) m = ψ (K.mul (castN K m) x)
  | 0 => by show KE.one = ψ (K.mul K.zero x); rw [show K.mul K.zero x = K.zero by lib_ring, hψ0]
  | m + 1 => by
    show KE.mul (pw KE (ψ x) m) (ψ x) = ψ (K.mul (K.add K.one (castN K m)) x)
    rw [psi_pow x m, ← hψ, show K.add (K.mul (castN K m) x) x = K.mul (K.add K.one (castN K m)) x by lib_ring]

include hd hall hψ hψ0 in
/-- **G(χ)^ℓ = χ̄'(ℓ) G(χ').** -/
theorem gauss_frob_ff (k : Nat) (hk : LibZp.Prime1 k) (hcE : castN KE (k + 1) = KE.zero)
    (χ χ' χb' : R → E) (hpow : ∀ x, pw KE (χ x) (k + 1) = χ' x)
    (hχ' : ∀ x y, χ' (K.mul x y) = KE.mul (χ' x) (χ' y)) (hinv' : ∀ x, x ≠ K.zero → KE.mul (χ' x) (χb' x) = KE.one)
    (h10 : K.one ≠ K.zero) (hl : castN K (k + 1) ≠ K.zero) (li : R) (hli : K.mul (castN K (k + 1)) li = K.one) :
    pw KE (G KE els ψ χ) (k + 1) = KE.mul (χb' (castN K (k + 1))) (G KE els ψ χ') := by
  unfold G
  rw [LibFrob.frob_sum KE k hk hcE]
  rw [sum_ext (toSemi KE) _ (fun x => KE.mul (χ' x) (ψ (K.mul (castN K (k + 1)) x))) (fun x => by
    rw [LibFrob.frob_mul, hpow, psi_pow K KE ψ hψ hψ0])]
  exact LibJacobiNorm.gauss_shift K KE els hd hall χ' χb' ψ hχ' hinv' h10 _ li hl hli

include hd hall hψ hψ0 in
/-- **Quadratic character: G(η)^ℓ = η(ℓ) G(η).** -/
theorem gauss_frob_quad (k : Nat) (hk : LibZp.Prime1 k) (hcE : castN KE (k + 1) = KE.zero)
    (η : R → E) (hpow : ∀ x, pw KE (η x) (k + 1) = η x)
    (hη : ∀ x y, η (K.mul x y) = KE.mul (η x) (η y)) (hηη : ∀ x, x ≠ K.zero → KE.mul (η x) (η x) = KE.one)
    (h10 : K.one ≠ K.zero) (hl : castN K (k + 1) ≠ K.zero) (li : R) (hli : K.mul (castN K (k + 1)) li = K.one) :
    pw KE (G KE els ψ η) (k + 1) = KE.mul (η (castN K (k + 1))) (G KE els ψ η) :=
  gauss_frob_ff K KE els hd hall ψ hψ hψ0 k hk hcE η η η hpow hη hηη h10 hl li hli

end LibGaussFrobFF

#print axioms LibGaussFrobFF.psi_pow
#print axioms LibGaussFrobFF.gauss_frob_ff
#print axioms LibGaussFrobFF.gauss_frob_quad
