/-
  lang/NormalSplit — splitting fields over ℚ are normal (LGL P2d-0, T4, Tr23f-2, normality route (d), step d-4).
  Let F = ℚ[w]/(H) with H = k ++ [1] irreducible, and suppose f^ι = ∏_{a ∈ as}(x − a) in F and θ = Σ ι(c_i) a_i
  (as lang/SimpleSplitLin provides). Then H splits into linear factors over F (normal_split).
  Proof: take a field L over ℚ in which H splits (SplitField) and a root b0 of H in L, σ0 = σ_(b0) : F → L. For
  every root b of H in L, σ_b(θ) = b = Σ φ(c_i) σ_b(a_i), and each σ_b(a_i) is a root of f^φ = ∏(x − σ0(a)), so it is
  σ0 of some root (ProdRoot.root_mem); hence b ∈ σ0(F). All roots of H in L lie in σ0(F), and σ0 is injective on
  polynomials (a map out of a field), so H^ι = ∏(x − a′) in F.
    normal_split
  Lean 4 core plus lang/SimpleSplitLin; proofs by hand, no axioms.
-/
import lang.SimpleSplitLin

namespace NormalSplit

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open HenselDeg (ext_of_mk)
open LibRat (Q ratR)
open RatFieldT (ratFT)
open MonicD (MonicD)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open SplitField (prodLin Splits)
open QuotMap (polMapH)
open QuotEval (sigH)
open SimpleSplit (mem_map_rev img_list pm_mk pm_prodLin pm_inj)
open SimpleSplitLin (lc lc_map)

/-- **a splitting field written as ℚ[w]/(H), with w a ℚ-linear combination of the roots, is normal**: H splits. -/
theorem normal_split (f : List Q) (k0 : Q) (ks : List Q)
    (hI : LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0 :: ks) ++ [ratR.one])))
    (as : List (QT ratR ratFT.Z (k0 :: ks))) (cs : List Q)
    (hfa : mk (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks))
        (f.map (iota ratR ratFT.Z (k0 :: ks)).f)
      = prodLin (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) as)
    (hθ : theta ratR ratFT.Z (k0 :: ks) = lc (qRing ratR ratFT.Z (k0 :: ks)) (cs.map (iota ratR ratFT.Z (k0 :: ks)).f) as) :
    Splits ratR (qRing ratR ratFT.Z (k0 :: ks)) (iota ratR ratFT.Z (k0 :: ks))
      (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) ((k0 :: ks) ++ [ratR.one]) := by
  obtain ⟨aH, cH, hBH⟩ := GoodField.sep_D ratR ratFT RatGood.char0_Q k0 ks hI
  have hGm : MonicD ratR ((k0 :: ks) ++ [ratR.one]) (ks.length + 1) :=
    ⟨NormCoprime.coef_app_len ratR ratR.one (k0 :: ks), NormCoprime.coef_app_gt ratR ratR.one (k0 :: ks)⟩
  obtain ⟨T, L, FL, φ, hG, bs, hbs⟩ := SplitField.split_field (ks.length + 1) Q ratR ratFT RatGood.good_Q
    ((k0 :: ks) ++ [ratR.one]) hGm ⟨aH, cH, hBH⟩
  have hroot : ∀ b, b ∈ bs → ev L (((k0 :: ks) ++ [ratR.one]).map φ.f) b = L.zero := fun b hb => by
    rw [← ProdRoot.ev_id L FL b _, hbs]
    exact ProdRoot.mem_root L FL bs b hb
  have hfb : ∀ (b : T) (hb : ev L (((k0 :: ks) ++ [ratR.one]).map φ.f) b = L.zero),
      mk L FL.Z (f.map φ.f) = prodLin L FL.Z (as.map (sigH ratR ratFT.Z L φ (k0 :: ks) b hb).f) := by
    intro b hb
    have e := congrArg (polMapH (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) L FL.Z
      (sigH ratR ratFT.Z L φ (k0 :: ks) b hb)).f hfa
    rw [pm_mk, pm_prodLin, PrimQ.map_iota_sig L φ (k0 :: ks) b hb f] at e
    exact e
  have hθb : ∀ (b : T) (hb : ev L (((k0 :: ks) ++ [ratR.one]).map φ.f) b = L.zero),
      b = lc L (cs.map φ.f) (as.map (sigH ratR ratFT.Z L φ (k0 :: ks) b hb).f) := by
    intro b hb
    have e := congrArg (sigH ratR ratFT.Z L φ (k0 :: ks) b hb).f hθ
    have eθ : (sigH ratR ratFT.Z L φ (k0 :: ks) b hb).f (theta ratR ratFT.Z (k0 :: ks)) = b :=
      QuotEval.sig_theta ratR ratFT.Z L φ (k0 :: ks) b hb
    rw [eθ, lc_map, PrimQ.map_iota_sig L φ (k0 :: ks) b hb cs] at e
    exact e
  cases bs with
  | nil =>
    exfalso
    have e := ext_of_mk L FL.Z (((k0 :: ks) ++ [ratR.one]).map φ.f) [L.one] hbs (ks.length + 1)
    rw [FactorRoot.coef_mapH ratR L φ _ (ks.length + 1), hGm.1, φ.one] at e
    exact hG.2.1 e
  | cons b0 rest =>
    have hb0 := hroot b0 (List.Mem.head _)
    have himg : ∀ b, b ∈ b0 :: rest → Exists fun a => (sigH ratR ratFT.Z L φ (k0 :: ks) b0 hb0).f a = b := by
      intro b hb
      have hbr := hroot b hb
      have hsub : ∀ x, x ∈ as.map (sigH ratR ratFT.Z L φ (k0 :: ks) b hbr).f →
          Exists fun a => (sigH ratR ratFT.Z L φ (k0 :: ks) b0 hb0).f a = x := by
        intro x hx
        have hev : FactorRoot.EV L L (SplitRing.idH L) FL.Z x
            (prodLin L FL.Z (as.map (sigH ratR ratFT.Z L φ (k0 :: ks) b0 hb0).f)) = L.zero := by
          rw [← hfb b0 hb0, hfb b hbr]
          exact ProdRoot.mem_root L FL _ x hx
        obtain ⟨y, hy, hxy⟩ := ProdRoot.root_mem L FL hG.2.1 hG.1 x _ hev
        obtain ⟨a, _, hay⟩ := mem_map_rev _ y as hy
        exact ⟨a, hay.trans hxy.symm⟩
      obtain ⟨ys, hys⟩ := img_list _ _ hsub
      refine ⟨lc (qRing ratR ratFT.Z (k0 :: ks)) (cs.map (iota ratR ratFT.Z (k0 :: ks)).f) ys, ?_⟩
      rw [lc_map, PrimQ.map_iota_sig L φ (k0 :: ks) b0 hb0 cs, ← hys]
      exact (hθb b hbr).symm
    obtain ⟨l', hl'⟩ := img_list _ _ himg
    refine ⟨l', ?_⟩
    apply pm_inj (qRing ratR ratFT.Z (k0 :: ks)) L FL.Z (sigH ratR ratFT.Z L φ (k0 :: ks) b0 hb0)
      (QuotField.quotField ratR ratFT (k0 :: ks) (SepIrr.irr_res ratR ratFT (k0 :: ks) hI)) hG.2.1
    show (polMapH (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) L FL.Z
        (sigH ratR ratFT.Z L φ (k0 :: ks) b0 hb0)).f
        (mk (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks))
          (((k0 :: ks) ++ [ratR.one]).map (iota ratR ratFT.Z (k0 :: ks)).f))
      = (polMapH (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) L FL.Z
        (sigH ratR ratFT.Z L φ (k0 :: ks) b0 hb0)).f
        (prodLin (qRing ratR ratFT.Z (k0 :: ks)) (QuotZT.qTestZ ratR ratFT.Z (k0 :: ks)) l')
    rw [pm_mk, PrimQ.map_iota_sig L φ (k0 :: ks) b0 hb0 _, hbs, hl', pm_prodLin]

end NormalSplit

#print axioms NormalSplit.normal_split
