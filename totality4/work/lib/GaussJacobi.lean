/-
  lib/GaussJacobi.lean — T46 shared library, cycle 344 (G19): Gauss sums and Jacobi sums.

  List els of finite-field elements (duplicate-free, complete), values in any commutative ring E:
    χ, λ : R → E   multiplicative, χ(0) = λ(0) = 0;   ψ : R → E   additive (ψ(x + y) = ψ(x)ψ(y))
    G(χ) = Σ_x χ(x)ψ(x),   J(χ, λ) = Σ_x χ(x)λ(1 − x)
    inner_ne      t ≠ 0 ⇒ Σ_x χ(x)λ(t − x) = χ(t)λ(t) J(χ, λ)          (x = t u)
    inner_zero    Σ_x χ(x)λ(x) = 0 ⇒ Σ_x χ(x)λ(−x) = 0
    gauss_jacobi  Σ_x χ(x)λ(x) = 0 ⇒ G(χ)G(λ) = J(χ, λ) G(χλ)
  Lean 4 core only, no axioms.
-/
import lib.CharCount

namespace LibGaussJacobi
open DetChain LibRing LibSum LibSemi LibLegSum LibPoly

variable {R : Type} [DecidableEq R] (K : CRing R) {E : Type} (KE : CRing E)
  (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els)
  (χ l ψ : R → E)

def G (c : R → E) : E := sum (toSemi KE) (fun x => KE.mul (c x) (ψ x)) els
def J : E := sum (toSemi KE) (fun x => KE.mul (χ x) (l (K.add K.one (K.neg x)))) els

include hd hall in
theorem oh : ∀ z, OneHotK (toSemi KE) els z := fun z => LibCharOrth.onehot_of_dist KE z els hd (hall z)

include hd hall in
/-- **t ≠ 0 ⇒ Σ_x χ(x)λ(t − x) = χ(t)λ(t) J.** -/
theorem inner_ne (hχ : ∀ x y, χ (K.mul x y) = KE.mul (χ x) (χ y)) (hl : ∀ x y, l (K.mul x y) = KE.mul (l x) (l y))
    (t ti : R) (htt : K.mul t ti = K.one) :
    sum (toSemi KE) (fun x => KE.mul (χ x) (l (K.add t (K.neg x)))) els = KE.mul (KE.mul (χ t) (l t)) (J K KE els χ l) := by
  have e := reindex_bij (toSemi KE) els (oh KE els hd hall) (fun u => K.mul t u) (fun x => K.mul ti x)
    (fun x => by show K.mul t (K.mul ti x) = x; rw [← K.mul_assoc, htt]; lib_ring)
    (fun x => by show K.mul ti (K.mul t x) = x; rw [← K.mul_assoc, K.mul_comm ti t, htt]; lib_ring)
    (fun x => KE.mul (χ x) (l (K.add t (K.neg x))))
  rw [← e]
  unfold J
  refine Eq.trans ?_ (mul_sum (toSemi KE) _ _ els).symm
  apply sum_ext (toSemi KE); intro u
  show KE.mul (χ (K.mul t u)) (l (K.add t (K.neg (K.mul t u)))) = KE.mul (KE.mul (χ t) (l t)) (KE.mul (χ u) (l (K.add K.one (K.neg u))))
  rw [show K.add t (K.neg (K.mul t u)) = K.mul t (K.add K.one (K.neg u)) by lib_ring, hχ, hl]
  lib_ring

include hd hall in
theorem inner_zero (hl : ∀ x y, l (K.mul x y) = KE.mul (l x) (l y)) (h0 : sum (toSemi KE) (fun x => KE.mul (χ x) (l x)) els = KE.zero) :
    sum (toSemi KE) (fun x => KE.mul (χ x) (l (K.add K.zero (K.neg x)))) els = KE.zero := by
  have pt : ∀ x, KE.mul (χ x) (l (K.add K.zero (K.neg x))) = KE.mul (l (K.neg K.one)) (KE.mul (χ x) (l x)) := by
    intro x
    rw [show K.add K.zero (K.neg x) = K.mul (K.neg K.one) x by lib_ring, hl]; lib_ring
  rw [sum_ext (toSemi KE) _ _ pt]
  refine Eq.trans (mul_sum (toSemi KE) _ _ els).symm ?_
  rw [h0]; show KE.mul _ KE.zero = KE.zero; lib_ring

include hd hall in
/-- **G(χ)G(λ) = J(χ, λ) G(χλ)** (Σ_x χ(x)λ(x) = 0). -/
theorem gauss_jacobi (hχ : ∀ x y, χ (K.mul x y) = KE.mul (χ x) (χ y)) (hl : ∀ x y, l (K.mul x y) = KE.mul (l x) (l y))
    (hχ0 : χ K.zero = KE.zero) (hψ : ∀ x y, ψ (K.add x y) = KE.mul (ψ x) (ψ y))
    (hinv : ∀ t, t ≠ K.zero → ∃ ti, K.mul t ti = K.one)
    (h0 : sum (toSemi KE) (fun x => KE.mul (χ x) (l x)) els = KE.zero) :
    KE.mul (G KE els ψ χ) (G KE els ψ l) = KE.mul (J K KE els χ l) (G KE els ψ (fun x => KE.mul (χ x) (l x))) := by
  unfold G
  -- Σ_x Σ_y
  have e1 : KE.mul (sum (toSemi KE) (fun x => KE.mul (χ x) (ψ x)) els) (sum (toSemi KE) (fun y => KE.mul (l y) (ψ y)) els)
      = sum (toSemi KE) (fun x => sum (toSemi KE) (fun t => KE.mul (ψ t) (KE.mul (χ x) (l (K.add t (K.neg x))))) els) els := by
    refine Eq.trans (sum_mul (toSemi KE) _ _ els) ?_
    apply sum_ext (toSemi KE); intro x
    refine Eq.trans (mul_sum (toSemi KE) _ _ els) ?_
    have e := reindex_bij (toSemi KE) els (oh KE els hd hall) (fun t => K.add t (K.neg x)) (fun y => K.add y x)
      (fun y => by show K.add (K.add y x) (K.neg x) = y; lib_ring) (fun t => by show K.add (K.add t (K.neg x)) x = t; lib_ring)
      (fun y => KE.mul (KE.mul (χ x) (ψ x)) (KE.mul (l y) (ψ y)))
    refine Eq.trans e.symm ?_
    apply sum_ext (toSemi KE); intro t
    show KE.mul (KE.mul (χ x) (ψ x)) (KE.mul (l (K.add t (K.neg x))) (ψ (K.add t (K.neg x)))) = _
    have hp : KE.mul (ψ x) (ψ (K.add t (K.neg x))) = ψ t := by
      rw [← hψ]; rw [show K.add x (K.add t (K.neg x)) = t by lib_ring]
    rw [← hp]; lib_ring
  rw [e1, sum_swap (toSemi KE)]
  refine Eq.trans ?_ (mul_sum (toSemi KE) _ _ els).symm
  apply sum_ext (toSemi KE); intro t
  show sum (toSemi KE) (fun x => KE.mul (ψ t) (KE.mul (χ x) (l (K.add t (K.neg x))))) els
    = KE.mul (J K KE els χ l) (KE.mul (KE.mul (χ t) (l t)) (ψ t))
  refine Eq.trans (mul_sum (toSemi KE) (ψ t) _ els).symm ?_
  by_cases ht : t = K.zero
  · rw [ht, inner_zero K KE els hd hall χ l hl h0, hχ0]
    show KE.mul (ψ K.zero) KE.zero = _; lib_ring
  · obtain ⟨ti, hti⟩ := hinv t ht
    rw [inner_ne K KE els hd hall χ l hχ hl t ti hti]
    show KE.mul (ψ t) _ = _; lib_ring

end LibGaussJacobi

#print axioms LibGaussJacobi.inner_ne
#print axioms LibGaussJacobi.inner_zero
#print axioms LibGaussJacobi.gauss_jacobi

#print axioms LibGaussJacobi.oh
