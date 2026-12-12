/-
  ym/SwapTheta — T45C-g7c step 8c: the lattice reflection in the native link order.  θ exchanges each lower link
  with its mirror upper link (a list of pairs a < b, SwapBlk) and then conjugates the listed (time-like) links
  (StarBlk); it preserves the n-link Haar integral, and reflection positivity through a plane of shared links
  holds for every θ with this property (SiteRP).
    swapL, integN_swapL   a list of link exchanges preserves the integral
    thetaS, integN_thetaS the reflection (exchanges, then conjugations) preserves the integral
    site_gen              ∫ F · (Σ_j a_j θb_j) ≥ 0 for every integral-preserving θ
    site_thetaS           the same for θ = thetaS
  Lean 4 core only, no axioms.
-/
import ym.SwapBlk
import ym.SiteTheta

namespace SwapTheta

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenI SiteRP StarBlk SwapBlk
  SiteTheta
  Open.YangMillsC.RatORing

/-- the exchanges of a list of link pairs -/
def swapL (B : Nat) : List (Nat × Nat) → MP → MP
  | [], F => F
  | p :: ps, F => swapP B p.1 p.2 (swapL B ps F)

/-- the reflection: link exchanges, then conjugation of the listed links -/
def thetaS (N : Nat) (ps : List (Nat × Nat)) (bs : List Nat) (F : MP) : MP := starL N bs (swapL (2 * N * N) ps F)

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem integN_swapL (n : Nat) : ∀ (ps : List (Nat × Nat)), (∀ p, p ∈ ps → p.1 < p.2 ∧ p.2 < n) →
    ∀ F : MP, integN G h n (swapL (2 * G.N * G.N) ps F) = integN G h n F
  | [], _, _ => rfl
  | p :: ps, hps, F => by
    show integN G h n (swapP (2 * G.N * G.N) p.1 p.2 (swapL (2 * G.N * G.N) ps F)) = _
    have hp := hps p (List.Mem.head _)
    rw [integN_swapP G h n p.1 p.2 hp.1 hp.2, integN_swapL n ps (fun q hq => hps q (List.Mem.tail _ hq)) F]

include hh in
/-- **the lattice reflection θ preserves the product Haar integral** -/
theorem integN_thetaS (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (n : Nat) (ps : List (Nat × Nat))
    (hps : ∀ p, p ∈ ps → p.1 < p.2 ∧ p.2 < n) (bs : List Nat) (hbs : ∀ b, b ∈ bs → b < n) (F : MP) :
    integN G h n (thetaS G.N ps bs F) = integN G h n F := by
  unfold thetaS
  rw [integN_starL G h hh hgrp hOX n bs hbs, integN_swapL G h n ps hps]

include hh in
/-- **reflection positivity through a plane of links for every integral-preserving θ** -/
theorem site_gen (n : Nat) (θ : MP → MP) (hθ : ∀ F, integN G h n (θ F) = integN G h n F)
    (SP SL SR SLR : List Bool) (hP : SP.length = n) (hL : SL.length = n)
    (hR : SR.length = n) (hLR : SLR.length = n) (dPLR : Factor.disjM SP SLR) (dLR : Factor.disjM SL SR)
    (cL : ∀ l, Seeds.nthB SL l = true → Seeds.nthB SLR l = true) (cR : ∀ l, Seeds.nthB SR l = true → Seeds.nthB SLR l = true)
    (F Fθ : MP) (D : List (MP × MP))
    (hF : PEq F (sumP (fun d => mpMul d.1 d.2) D)) (hFθ : PEq Fθ (sumP (fun d => mpMul d.1 (θ d.2)) D))
    (hA : ∀ d, d ∈ D → depOnN n SP (evC G.N d.1)) (hB : ∀ d, d ∈ D → depOnN n SL (evC G.N d.2))
    (hB' : ∀ d, d ∈ D → depOnN n SR (evC G.N (θ d.2))) :
    ratO.le ratR.zero (integN G h n (mpMul F Fθ)) := by
  let g : MP × MP → MP × MP × MP := fun d => (d.1, d.2, θ d.2)
  have mem3 : ∀ e, e ∈ D.map g → ∃ d, d ∈ D ∧ e = g d := fun e he => by
    obtain ⟨d, hd, ed⟩ := DupGenM.mem_map' g D e he
    exact ⟨d, hd, ed.symm⟩
  refine site_rp G h hh n SP SL SR SLR hP hL hR hLR dPLR dLR cL cR F Fθ (D.map g) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [sumP_map]; exact hF
  · rw [sumP_map]; exact hFθ
  · intro e he; obtain ⟨d, hd, rfl⟩ := mem3 e he; exact hA d hd
  · intro e he; obtain ⟨d, hd, rfl⟩ := mem3 e he; exact hB d hd
  · intro e he; obtain ⟨d, hd, rfl⟩ := mem3 e he; exact hB' d hd
  · intro e he; obtain ⟨d, hd, rfl⟩ := mem3 e he; exact hθ d.2

include hh in
/-- **reflection positivity for the lattice reflection in the native link order** -/
theorem site_thetaS (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (n : Nat) (ps : List (Nat × Nat))
    (hps : ∀ p, p ∈ ps → p.1 < p.2 ∧ p.2 < n) (bs : List Nat) (hbs : ∀ b, b ∈ bs → b < n)
    (SP SL SR SLR : List Bool) (hP : SP.length = n) (hL : SL.length = n)
    (hR : SR.length = n) (hLR : SLR.length = n) (dPLR : Factor.disjM SP SLR) (dLR : Factor.disjM SL SR)
    (cL : ∀ l, Seeds.nthB SL l = true → Seeds.nthB SLR l = true) (cR : ∀ l, Seeds.nthB SR l = true → Seeds.nthB SLR l = true)
    (F Fθ : MP) (D : List (MP × MP))
    (hF : PEq F (sumP (fun d => mpMul d.1 d.2) D)) (hFθ : PEq Fθ (sumP (fun d => mpMul d.1 (thetaS G.N ps bs d.2)) D))
    (hA : ∀ d, d ∈ D → depOnN n SP (evC G.N d.1)) (hB : ∀ d, d ∈ D → depOnN n SL (evC G.N d.2))
    (hB' : ∀ d, d ∈ D → depOnN n SR (evC G.N (thetaS G.N ps bs d.2))) :
    ratO.le ratR.zero (integN G h n (mpMul F Fθ)) :=
  site_gen G h hh n (thetaS G.N ps bs) (integN_thetaS G h hh hgrp hOX n ps hps bs hbs)
    SP SL SR SLR hP hL hR hLR dPLR dLR cL cR F Fθ D hF hFθ hA hB hB'

end

end SwapTheta

#print axioms SwapTheta.integN_swapL
#print axioms SwapTheta.integN_thetaS
#print axioms SwapTheta.site_gen
#print axioms SwapTheta.site_thetaS
