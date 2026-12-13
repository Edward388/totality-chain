/-
  ym/FamCen — T45C-g5 step 9 (route (1)): the centred reflection form of a finite family at every truncation order.
  For F = lin A on the plane and lower links, z = Z_N(1), m = Z_N(F), the centred observable zF − m·1 gives
  (ym/ZCenter.zng_cen, Z_N(θF) = Z_N(F)) and ym/LatLimU.rp_wilsonU
      Γ(F, θF) = z (z Z_N(F · θF) − m²) ≥ −C T_N        (|cen · θ cen| ≤ C certified),
  and Z_N(F · θF) is the pair sum of the members (ym/FamRP.peq_mulθ, ym/FamLin.zng_pair).
    cen_alg    z² c + z(−m)(m + m) + m² z = z (z c − m m)
    cen_fam    the centred reflection form for a family
  Lean 4 core only, no axioms.
-/
import ym.FamRP
import ym.ZCenter
import ym.CSPlaq
import ym.CSCen

namespace FamCen

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP FamLin FamShift
  Open.YangMillsC.RatORing ThetaDep LatVars LatLim QForm

theorem cen_alg (z m c : Q) :
    ratR.add (ratR.add (ratR.mul (ratR.mul z z) c) (ratR.mul (ratR.mul z (ratR.neg m)) (ratR.add m m)))
      (ratR.mul (ratR.mul (ratR.neg m) (ratR.neg m)) z) = CSCen.gam z m m c := by
  unfold CSCen.gam; lib_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the centred reflection form of a family** -/
theorem cen_fam (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (hN : 0 < G.N) (H : Nat)
    (hB : 0 < 2 * G.N * G.N) (β : Q) (hβ : ratPos.nn β) (A : List (Q × MP))
    (hA : ∀ u, u ∈ A → VarsIn (PL G.N H) u.2) (C : Q) (N : Nat)
    (hC : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) C
      (mpMul (lin2 (ZNG G h H β (mpC oneQ) N) (ratR.neg (ZNG G h H β (linF A) N)) (linF A) (mpC oneQ))
        (subst (sθL G.N H) (lin2 (ZNG G h H β (mpC oneQ) N) (ratR.neg (ZNG G h H β (linF A) N)) (linF A) (mpC oneQ))))) :
    ratO.le (ratR.neg (ratR.mul C (LatLimU.TN H β N)))
      (CSCen.gam (ZNG G h H β (mpC oneQ) N) (ZNG G h H β (linF A) N) (ZNG G h H β (linF A) N)
        (sumZ G h H β N (pairF A (substF (sθL G.N H) A)))) := by
  have hF : VarsIn (PL G.N H) (linF A) := FamRP.vars_linF _ A hA
  have hF2 : VarsIn (PL G.N H) (lin2 (ZNG G h H β (mpC oneQ) N) (ratR.neg (ZNG G h H β (linF A) N)) (linF A) (mpC oneQ)) :=
    CSPlaq.vars_lin2 _ _ _ _ _ hF (FamRP.vars_C _ oneQ)
  have r := LatLimU.rp_wilsonU G h hh hgrp hOX hN H β hβ _ hF2 C hC N
  have zc := ZCenter.zng_cen G h hh hgrp hOX H hB β (linF A) hF (ZNG G h H β (mpC oneQ) N)
    (ratR.neg (ZNG G h H β (linF A) N)) N
  have zp : ZNG G h H β (mpMul (linF A) (subst (sθL G.N H) (linF A))) N = sumZ G h H β N (pairF A (substF (sθL G.N H) A)) := by
    rw [PlaqShift.zng_peq G h hh H β _ _ (FamRP.peq_mulθ (sθL G.N H) A) N]
    exact zng_pair G h hh H β N A _
  have r' : ratO.le (ratR.neg (ratR.mul C (LatLimU.TN H β N)))
      (ZNG G h H β (mpMul (lin2 (ZNG G h H β (mpC oneQ) N) (ratR.neg (ZNG G h H β (linF A) N)) (linF A) (mpC oneQ))
        (subst (sθ G.N (TorusRefl.mirrorPairs H) (MirrorBs.bsT H))
          (lin2 (ZNG G h H β (mpC oneQ) N) (ratR.neg (ZNG G h H β (linF A) N)) (linF A) (mpC oneQ)))) N) := r
  rw [zc] at r'
  have zp' : ZNG G h H β (mpMul (linF A) (subst (sθ G.N (TorusRefl.mirrorPairs H) (MirrorBs.bsT H)) (linF A))) N =
      sumZ G h H β N (pairF A (substF (sθL G.N H) A)) := zp
  rw [zp', cen_alg] at r'
  exact r'

end

end FamCen

#print axioms FamCen.cen_alg
#print axioms FamCen.cen_fam
