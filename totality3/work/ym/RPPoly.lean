/-
  ym/RPPoly — T45C-g7d step 5a: reflection positivity for a substitution.  Let θ F = F[v ↦ s v] preserve the
  n-link Haar integral, fix the variables of the plane links SP, and send the variables of the lower links SL to
  polynomials of the upper links SR.  Then for every polynomial F in the variables of the plane and lower links
      ∫ F · θF ≥ 0.
  (F is split monomial by monomial into a plane part times a lower part, BlkDep.splitD, and SwapTheta.site_gen
  is applied.)
    rp_subst   the statement above
  Lean 4 core only, no axioms.
-/
import ym.ThetaPlane

namespace RPPoly

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI SiteRP SwapTheta BlkDep
  ThetaVal ThetaPlane
  Open.YangMillsC.RatORing

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **reflection positivity for a plane-fixing, lower-to-upper substitution** -/
theorem rp_subst (n : Nat) (s : Nat → MP) (hθ : ∀ F, integN G h n (subst s F) = integN G h n F)
    (SP SL SR SLR : List Bool) (hP : SP.length = n) (hL : SL.length = n)
    (hR : SR.length = n) (hLR : SLR.length = n) (dPLR : Factor.disjM SP SLR) (dLR : Factor.disjM SL SR)
    (cL : ∀ l, Seeds.nthB SL l = true → Seeds.nthB SLR l = true) (cR : ∀ l, Seeds.nthB SR l = true → Seeds.nthB SLR l = true)
    (hfix : ∀ v, blkOK (2 * G.N * G.N) SP v = true → PEq (s v) (mpV v))
    (hmove : ∀ v, blkOK (2 * G.N * G.N) SL v = true → depOnN n SR (evC G.N (s v)))
    (F : MP) (hvars : ∀ t, t ∈ F → ∀ v, v ∈ t.2 → blkOK (2 * G.N * G.N) SP v = true ∨ blkOK (2 * G.N * G.N) SL v = true) :
    ratO.le ratR.zero (integN G h n (mpMul F (subst s F))) := by
  let pl : Nat → Bool := fun v => blkOK (2 * G.N * G.N) SP v
  have h1 : ∀ d, d ∈ splitD pl F → ∀ t, t ∈ d.1 → ∀ v, v ∈ t.2 → blkOK (2 * G.N * G.N) SP v = true := fun d hd t ht v hv => by
    obtain ⟨m, _, hm⟩ := vars_split1 pl F d hd
    exact (hm t ht v hv).1
  have h2 : ∀ d, d ∈ splitD pl F → ∀ t, t ∈ d.2 → ∀ v, v ∈ t.2 → blkOK (2 * G.N * G.N) SL v = true := fun d hd t ht v hv => by
    obtain ⟨m, ⟨c, hcm⟩, hm⟩ := vars_split2 pl F d hd
    obtain ⟨hpv, hvm⟩ := hm t ht v hv
    cases hvars (c, m) hcm v hvm with
    | inl hP' =>
      have e : pl v = true := hP'
      rw [hpv] at e
      exact Bool.noConfusion e
    | inr hL' => exact hL'
  refine site_gen G h hh n (subst s) hθ SP SL SR SLR hP hL hR hLR dPLR dLR cL cR F (subst s F) (splitD pl F)
    (peq_split pl F) ?_ ?_ ?_ ?_
  · exact theta_split s F (splitD pl F) (peq_split pl F) (fun d hd t ht v hv => hfix v (h1 d hd t ht v hv))
  · exact fun d hd => dep_vars G.N n SP hP d.1 (h1 d hd)
  · exact fun d hd => dep_vars G.N n SL hL d.2 (h2 d hd)
  · exact fun d hd => dep_subst G.N n SR s d.2 (fun t ht v hv => hmove v (h2 d hd t ht v hv))

end

end RPPoly

#print axioms RPPoly.rp_subst
