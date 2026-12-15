/-
  ym/IrrBound — T45C-CL1-G-e, first step of IrrSearch: the search for polynomials of small norm in a lattice of
  characters is finite.  The Haar integral satisfies the Cauchy–Schwarz inequality h(v q)² ≤ h(v v) h(q q).  If
  χ_0 … χ_{L−1} have dual polynomials θ_k, h(χ_i θ_k) = δ_ik, then the coefficients of f = Σ x_i χ_i are
  x_k = h(f θ_k), so x_k² ≤ h(f f) h(θ_k θ_k); for h(f f) = 1 (the irreducibility criterion) the coefficient x_k is
  confined to x_k² ≤ h(θ_k θ_k), a bound that does not depend on f.  For integer coefficients this is a finite box.
    h_cs        Cauchy–Schwarz for the Haar integral of every gauge group
    dual_coef   x_k = h(f θ_k)
    coef_sq     x_k² ≤ h(f f) h(θ_k θ_k)
    irr_box     h(f f) = 1 ⇒ x_k² ≤ h(θ_k θ_k)
  Lean 4 core only, no axioms.
-/
import ym.GSNull

namespace IrrBound

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **Cauchy–Schwarz for the Haar integral** -/
theorem h_cs (v q : MP) (hv : OnlyX G.N v) (hq : OnlyX G.N q) :
    ratPos.nn (ratR.add (ratR.mul (h (mpMul v v)) (h (mpMul q q)))
      (ratR.neg (ratR.mul (h (mpMul v q)) (h (mpMul v q))))) := by
  have hqq : ratPos.nn (h (mpMul q q)) := nn_of_eq (by unfold sub; q_ring) (GSIter.norm_nn G h hh q hq)
  cases HaarGenS.q_dec (h (mpMul q q)) with
  | inl z =>
    have z' : h (mpMul q q) = ratR.zero := z
    have o := GSNull.null_orth G h hh q v hq hv z'
    rw [GSIter.h_comm G h hh v q hv hq, o, z']
    exact nn_of_eq (by lib_ring) (ratPos.nn_sq ratR.zero)
  | inr ne =>
    have hall : ∀ t, ratPos.nn (ratR.add (ratR.add (ratR.mul (h (mpMul q q)) (ratR.mul t t))
        (ratR.mul (castZ ratR 2) (ratR.mul (h (mpMul v q)) t))) (h (mpMul v v))) := fun t => by
      have p := GSIter.norm_nn G h hh _ (HaarGenS.onlyX_app G.N _ _ hv (HaarGenI.only_scale G t q hq))
      rw [GSNull.pd_sq G h hh v q hv hq t] at p
      have p' : ratPos.nn (ratR.add (ratR.add (h (mpMul v v)) (ratR.mul (ratR.add t t) (h (mpMul v q))))
          (ratR.mul t (ratR.mul t (h (mpMul q q))))) := nn_of_eq (by unfold sub; q_ring) p
      exact nn_of_eq (by lib_ring) p'
    have d := LibOF.discriminant ratR ratPos ratOF _ _ _ hqq ne hall
    exact nn_of_eq (by unfold sub; lib_ring) d

include hh in
theorem dual_coef (x : Nat → Q) (χ θ : Nat → MP) (hχ : ∀ i, OnlyX G.N (χ i)) (hθ : ∀ i, OnlyX G.N (θ i)) (L : Nat)
    (hd : ∀ i k, i < L → k < L → h (mpMul (χ i) (θ k)) = cond (Nat.beq i k) ratR.one ratR.zero) (k : Nat) (hk : k < L) :
    h (mpMul (GCharP.wsum x χ L) (θ k)) = x k := by
  rw [GSBessel.h_wsumQ G h hh x χ hχ (θ k) (hθ k) L]
  refine Eq.trans (GChar.sumR_congr_lt ratR _ _ L (fun i hi => by rw [hd i k hi hk])) ?_
  exact GChar.sum_delta ratR x k L hk

include hh in
/-- **the coefficients of f = Σ x_i χ_i are bounded by the norm of f** -/
theorem coef_sq (x : Nat → Q) (χ θ : Nat → MP) (hχ : ∀ i, OnlyX G.N (χ i)) (hθ : ∀ i, OnlyX G.N (θ i)) (L : Nat)
    (hd : ∀ i k, i < L → k < L → h (mpMul (χ i) (θ k)) = cond (Nat.beq i k) ratR.one ratR.zero) (k : Nat) (hk : k < L) :
    ratPos.nn (ratR.add (ratR.mul (h (mpMul (GCharP.wsum x χ L) (GCharP.wsum x χ L))) (h (mpMul (θ k) (θ k))))
      (ratR.neg (ratR.mul (x k) (x k)))) := by
  have c := h_cs G h hh (GCharP.wsum x χ L) (θ k) (GCharP.only_wsum G x χ hχ L) (hθ k)
  rw [dual_coef G h hh x χ θ hχ hθ L hd k hk] at c
  exact c

include hh in
/-- **norm one confines every coefficient to a fixed box** -/
theorem irr_box (x : Nat → Q) (χ θ : Nat → MP) (hχ : ∀ i, OnlyX G.N (χ i)) (hθ : ∀ i, OnlyX G.N (θ i)) (L : Nat)
    (hd : ∀ i k, i < L → k < L → h (mpMul (χ i) (θ k)) = cond (Nat.beq i k) ratR.one ratR.zero)
    (h1 : h (mpMul (GCharP.wsum x χ L) (GCharP.wsum x χ L)) = ratR.one) (k : Nat) (hk : k < L) :
    ratPos.nn (ratR.add (h (mpMul (θ k) (θ k))) (ratR.neg (ratR.mul (x k) (x k)))) := by
  have c := coef_sq G h hh x χ θ hχ hθ L hd k hk
  rw [h1] at c
  exact nn_of_eq (by lib_ring) c

end

end IrrBound

#print axioms IrrBound.h_cs
#print axioms IrrBound.dual_coef
#print axioms IrrBound.coef_sq
#print axioms IrrBound.irr_box
