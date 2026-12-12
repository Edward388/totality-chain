/-
  ns/RealCoef.lean — T37 cycle 1872 (goal G860c3): every Fourier coefficient component of the step-halving sequence
  is a Cauchy sequence of the shared Cauchy-real library, in any Archimedean ordered field (in particular ℚ).
    comp_x/y/z     (v.x)², (v.y)², (v.z)² ≤ |v|²
    le_mu          μ ≥ 1, d ≥ 0  ⇒  d ≤ μ·d
    coef_real      with the hypotheses of DyadicCoef.coef_cauchy, h·2 = 1 and μ_r ≥ 1, for any component selector f
                   (f(a − b) = f a − f b, (f v)² ≤ |v|²): j ↦ f(x_j(r)) is Cauchy
    coef_real_x/y/z  the three components
  So the limit coefficients of NS_LOG cycle 1175 exist as elements of the Cauchy reals (lib/CReal) — no choice.
  Lean 4 core plus ns/DyadicCoef, ns/RealArch.
-/
import ns.DyadicCoef
import ns.RealArch

namespace RealCoef
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin ForceBound EnstDiff TimeLipN WCS EnstGronwall
  ForceBilin ForceDiff Dyadic LibCS LibGron LibCauchy RealBridge RealArch DyadicCoef

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem comp_x (v : V3 R) : Le K O.toCone (K.mul v.x v.x) (dot3 K v v) :=
  ⟨K.add (K.mul v.y v.y) (K.mul v.z v.z), O.nn_add _ _ (O.nn_sq _) (O.nn_sq _), by unfold dot3; lib_ring⟩
theorem comp_y (v : V3 R) : Le K O.toCone (K.mul v.y v.y) (dot3 K v v) :=
  ⟨K.add (K.mul v.x v.x) (K.mul v.z v.z), O.nn_add _ _ (O.nn_sq _) (O.nn_sq _), by unfold dot3; lib_ring⟩
theorem comp_z (v : V3 R) : Le K O.toCone (K.mul v.z v.z) (dot3 K v v) :=
  ⟨K.add (K.mul v.x v.x) (K.mul v.y v.y), O.nn_add _ _ (O.nn_sq _) (O.nn_sq _), by unfold dot3; lib_ring⟩

theorem le_mu (μ d : R) (hμ : Le K O.toCone K.one μ) (hd : O.nn d) : Le K O.toCone d (K.mul μ d) := by
  cases hμ with
  | intro e he =>
    refine ⟨K.mul e d, O.nn_mul _ _ he.1 hd, ?_⟩
    rw [← he.2]; lib_ring

variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem coef_real (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n))
    (f : V3 R → R) (hf : ∀ a b, f (sub3 K a b) = sub K (f a) (f b)) (hfc : ∀ v, Le K O.toCone (K.mul (f v) (f v)) (dot3 K v v))
    (l : List I) (μ : I → R) (hμ : ∀ r, O.nn (μ r)) (x : Nat → I → V3 R) (C k0 h p q cp cr : R)
    (hC : O.nn C) (hk0 : O.nn k0) (hh : O.nn h) (hp : O.nn p) (hq : O.nn q) (hcp : O.nn cp) (hcr : O.nn cr)
    (hpq : K.mul p q = K.one) (hgp : K.mul cp (K.add K.one (K.neg p)) = K.one)
    (hgr : K.mul cr (K.add K.one (K.neg (K.mul q h))) = K.one)
    (hd : ∀ i, Le K O.toCone (lsum K (fun r => K.mul (μ r) (dot3 K (dF K (x (i + 1)) (x i) r) (dF K (x (i + 1)) (x i) r))) l)
      (K.mul C (K.mul k0 (pwr K h i))))
    (hh2 : K.mul h (tw K) = K.one) (r : I) (hr : r ∈ l) (hμ1 : Le K O.toCone K.one (μ r)) :
    Cauchy K (posO K O) (fun j => f (x j r)) := by
  refine cauchy_half K O inv mul_inv h10 arch (K.mul (K.mul (K.mul cp C) k0) cr) h hh hh2 (fun j => f (x j r)) ?_
  intro j J
  have c := coef_cauchy K O l μ hμ x C k0 h p q cp cr hC hk0 hh hp hq hcp hcr hpq hgp hgr hd j J r hr
  have s1 := hfc (sub3 K (x (j + J) r) (x j r))
  rw [hf] at s1
  have s2 := le_mu K O (μ r) _ hμ1 (dot3_nn K O.toCone (sub3 K (x (j + J) r) (x j r)))
  refine le_trans' K O.toCone _ _ _ s1 (le_trans' K O.toCone _ _ _ s2 (le_trans' K O.toCone _ _ _ c ⟨K.zero, O.nn_zero, ?_⟩))
  lib_ring

include mul_inv h10 in
theorem coef_real_x (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n))
    (l : List I) (μ : I → R) (hμ : ∀ r, O.nn (μ r)) (x : Nat → I → V3 R) (C k0 h p q cp cr : R)
    (hC : O.nn C) (hk0 : O.nn k0) (hh : O.nn h) (hp : O.nn p) (hq : O.nn q) (hcp : O.nn cp) (hcr : O.nn cr)
    (hpq : K.mul p q = K.one) (hgp : K.mul cp (K.add K.one (K.neg p)) = K.one)
    (hgr : K.mul cr (K.add K.one (K.neg (K.mul q h))) = K.one)
    (hd : ∀ i, Le K O.toCone (lsum K (fun r => K.mul (μ r) (dot3 K (dF K (x (i + 1)) (x i) r) (dF K (x (i + 1)) (x i) r))) l)
      (K.mul C (K.mul k0 (pwr K h i))))
    (hh2 : K.mul h (tw K) = K.one) (r : I) (hr : r ∈ l) (hμ1 : Le K O.toCone K.one (μ r)) :
    Cauchy K (posO K O) (fun j => (x j r).x) :=
  coef_real K O inv mul_inv h10 arch (fun v => v.x) (fun _ _ => rfl) (comp_x K O) l μ hμ x C k0 h p q cp cr
    hC hk0 hh hp hq hcp hcr hpq hgp hgr hd hh2 r hr hμ1

include mul_inv h10 in
theorem coef_real_y (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n))
    (l : List I) (μ : I → R) (hμ : ∀ r, O.nn (μ r)) (x : Nat → I → V3 R) (C k0 h p q cp cr : R)
    (hC : O.nn C) (hk0 : O.nn k0) (hh : O.nn h) (hp : O.nn p) (hq : O.nn q) (hcp : O.nn cp) (hcr : O.nn cr)
    (hpq : K.mul p q = K.one) (hgp : K.mul cp (K.add K.one (K.neg p)) = K.one)
    (hgr : K.mul cr (K.add K.one (K.neg (K.mul q h))) = K.one)
    (hd : ∀ i, Le K O.toCone (lsum K (fun r => K.mul (μ r) (dot3 K (dF K (x (i + 1)) (x i) r) (dF K (x (i + 1)) (x i) r))) l)
      (K.mul C (K.mul k0 (pwr K h i))))
    (hh2 : K.mul h (tw K) = K.one) (r : I) (hr : r ∈ l) (hμ1 : Le K O.toCone K.one (μ r)) :
    Cauchy K (posO K O) (fun j => (x j r).y) :=
  coef_real K O inv mul_inv h10 arch (fun v => v.y) (fun _ _ => rfl) (comp_y K O) l μ hμ x C k0 h p q cp cr
    hC hk0 hh hp hq hcp hcr hpq hgp hgr hd hh2 r hr hμ1

include mul_inv h10 in
theorem coef_real_z (arch : ∀ x, ∃ n, Le K O.toCone x (castN K n))
    (l : List I) (μ : I → R) (hμ : ∀ r, O.nn (μ r)) (x : Nat → I → V3 R) (C k0 h p q cp cr : R)
    (hC : O.nn C) (hk0 : O.nn k0) (hh : O.nn h) (hp : O.nn p) (hq : O.nn q) (hcp : O.nn cp) (hcr : O.nn cr)
    (hpq : K.mul p q = K.one) (hgp : K.mul cp (K.add K.one (K.neg p)) = K.one)
    (hgr : K.mul cr (K.add K.one (K.neg (K.mul q h))) = K.one)
    (hd : ∀ i, Le K O.toCone (lsum K (fun r => K.mul (μ r) (dot3 K (dF K (x (i + 1)) (x i) r) (dF K (x (i + 1)) (x i) r))) l)
      (K.mul C (K.mul k0 (pwr K h i))))
    (hh2 : K.mul h (tw K) = K.one) (r : I) (hr : r ∈ l) (hμ1 : Le K O.toCone K.one (μ r)) :
    Cauchy K (posO K O) (fun j => (x j r).z) :=
  coef_real K O inv mul_inv h10 arch (fun v => v.z) (fun _ _ => rfl) (comp_z K O) l μ hμ x C k0 h p q cp cr
    hC hk0 hh hp hq hcp hcr hpq hgp hgr hd hh2 r hr hμ1

end Gen
end RealCoef

#print axioms RealCoef.comp_x
#print axioms RealCoef.le_mu
#print axioms RealCoef.coef_real
#print axioms RealCoef.coef_real_x
#print axioms RealCoef.coef_real_y
#print axioms RealCoef.coef_real_z
