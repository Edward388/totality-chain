/-
  ym/SiteTheta — T45C-g7c step 7c: reflection positivity through a plane of shared links for the lattice reflection
  θ = thetaP (reversal of the first 2k link blocks, conjugation U ↦ U* of the listed blocks).  The links are laid
  out as [lower k | upper k | plane p]; if F = Σ_j a_j b_j with a_j on the plane and b_j on the lower half, and
  the reflected factors θ b_j live on the upper half, then
      ∫ F · (Σ_j a_j θb_j) ≥ 0,
  for every Haar integral h of a gauge group G: SiteRP.site_rp with ∫ θb_j = ∫ b_j from StarBlk.integN_theta.
    site_theta    the positivity above
  Lean 4 core only, no axioms.
-/
import ym.SiteRP
import ym.StarBlk

namespace SiteTheta

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI SiteRP StarBlk
  Open.YangMillsC.RatORing

/-- the triple (a, b, θb) -/
def g3 (N k : Nat) (bs : List Nat) (d : MP × MP) : MP × MP × MP := (d.1, d.2, thetaP N k bs d.2)

theorem sumP_map (f : MP × MP × MP → MP) (g : MP × MP → MP × MP × MP) :
    ∀ D : List (MP × MP), sumP f (D.map g) = sumP (fun d => f (g d)) D
  | [] => rfl
  | d :: D => congrArg (mpAdd (f (g d))) (sumP_map f g D)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **reflection positivity for the lattice reflection θ through a plane of links** -/
theorem site_theta (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (k p : Nat) (bs : List Nat)
    (hbs : ∀ b, b ∈ bs → b < k + k + p)
    (SP SL SR SLR : List Bool) (hP : SP.length = k + k + p) (hL : SL.length = k + k + p)
    (hR : SR.length = k + k + p) (hLR : SLR.length = k + k + p) (dPLR : Factor.disjM SP SLR) (dLR : Factor.disjM SL SR)
    (cL : ∀ l, Seeds.nthB SL l = true → Seeds.nthB SLR l = true) (cR : ∀ l, Seeds.nthB SR l = true → Seeds.nthB SLR l = true)
    (F Fθ : MP) (D : List (MP × MP))
    (hF : PEq F (sumP (fun d => mpMul d.1 d.2) D)) (hFθ : PEq Fθ (sumP (fun d => mpMul d.1 (thetaP G.N k bs d.2)) D))
    (hA : ∀ d, d ∈ D → depOnN (k + k + p) SP (evC G.N d.1)) (hB : ∀ d, d ∈ D → depOnN (k + k + p) SL (evC G.N d.2))
    (hB' : ∀ d, d ∈ D → depOnN (k + k + p) SR (evC G.N (thetaP G.N k bs d.2))) :
    ratO.le ratR.zero (integN G h (k + k + p) (mpMul F Fθ)) := by
  have mem3 : ∀ e, e ∈ D.map (g3 G.N k bs) → ∃ d, d ∈ D ∧ e = g3 G.N k bs d := fun e he => by
    obtain ⟨d, hd, ed⟩ := DupGenM.mem_map' (g3 G.N k bs) D e he
    exact ⟨d, hd, ed.symm⟩
  refine site_rp G h hh (k + k + p) SP SL SR SLR hP hL hR hLR dPLR dLR cL cR F Fθ (D.map (g3 G.N k bs)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [sumP_map]; exact hF
  · rw [sumP_map]; exact hFθ
  · intro e he; obtain ⟨d, hd, rfl⟩ := mem3 e he; exact hA d hd
  · intro e he; obtain ⟨d, hd, rfl⟩ := mem3 e he; exact hB d hd
  · intro e he; obtain ⟨d, hd, rfl⟩ := mem3 e he; exact hB' d hd
  · intro e he; obtain ⟨d, hd, rfl⟩ := mem3 e he; exact integN_theta G h hh hgrp hOX k p bs hbs d.2

end

end SiteTheta

#print axioms SiteTheta.sumP_map
#print axioms SiteTheta.site_theta
