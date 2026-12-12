/-
  lang/PrimQLin — the primitive element theorem over ℚ with the primitive element exposed (LGL P2d-0, T4, Tr23f-2,
  normality route (d), step d-1). Same hypotheses as lang/PrimQ.prim_Q; besides the irreducible H with root γ and
  α, β ∈ σ_γ(ℚ[w]/(H)), the root is γ = α + φ(c) β for some c ∈ ℚ (prim_QL). Iterated in a splitting-field
  induction this writes the primitive element as a ℚ-linear combination of the roots of f, which is what makes the
  splitting field normal.
    prim_QL
  Lean 4 core plus lang/PrimQ; proofs by hand (lib_ring), no axioms.
-/
import lang.PrimQ

namespace PrimQLin

open DetChain
open LibPoly (ev)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val ext_mk)
open ResEuclid (FieldT)
open LibRat (Q ratR)
open RatFieldT (ratFT)
open MonicD (MonicD)
open DerProd (Sep)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open SplitField (prodLin)
open SplitRing (idH)
open FactorRoot (EV EV_mk EV_mul)
open PrimC (nK)
open PrimQ (prs nthO nth_mem prs_mem mem_nth mem_prs aD bD char0_L prim_step)

section
variable {T : Type} (L : CRing T) (FL : FieldT L) (φ : RHom ratR L)

/-- **prim_Q with the primitive element exposed**: γ = α + φ(c) β. -/
theorem prim_QL (h10 : L.one = L.zero → False) (hL : NoZD L)
    (f : List Q) (nf : Nat) (hf : MonicD ratR f nf) (as : List T) (hfs : mk L FL.Z (f.map φ.f) = prodLin L FL.Z as)
    (h0 : Q) (hs : List Q) (hsep : Sep ratR ((h0 :: hs) ++ [ratR.one])) (bs : List T)
    (hgs : mk L FL.Z (((h0 :: hs) ++ [ratR.one]).map φ.f) = prodLin L FL.Z bs)
    (α β : T) (hα : ev L (f.map φ.f) α = L.zero) (hβ : ev L (((h0 :: hs) ++ [ratR.one]).map φ.f) β = L.zero) :
    Exists fun k0 : Q => Exists fun ks : List Q =>
      LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0 :: ks) ++ [ratR.one])) ∧
      Exists fun γ : T => Exists fun hγ : ev L (((k0 :: ks) ++ [ratR.one]).map φ.f) γ = L.zero =>
        (Exists fun c : Q => γ = L.add α (L.mul (φ.f c) β)) ∧
        (Exists fun a : QT ratR ratFT.Z (k0 :: ks) => (QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f a = α) ∧
        (Exists fun b : QT ratR ratFT.Z (k0 :: ks) => (QuotEval.sigH ratR ratFT.Z L φ (k0 :: ks) γ hγ).f b = β) := by
  obtain ⟨aG, cG, hB⟩ := hsep
  have hβ' : EV L L (idH L) FL.Z β (prodLin L FL.Z bs) = L.zero := by
    rw [← hgs, ProdRoot.ev_id L FL β]
    exact hβ
  obtain ⟨rs, hrs⟩ := ProdRoot.extract L FL h10 hL β bs hβ'
  have hsplit := hgs.trans hrs
  have hdist := ProdRoot.distinct L FL h10 hL ratR φ _ ⟨aG, cG, hB⟩ β rs hsplit
  have hb : ∀ t, FL.Z.isZ (bD L β (nthO (prs as rs) t)) = false := fun t => by
    cases e : nthO (prs as rs) t with
    | none =>
      show FL.Z.isZ L.one = false
      cases hz : FL.Z.isZ L.one with
      | false => rfl
      | true => exact (h10 (FL.Z.sound _ hz)).elim
    | some p => exact hdist p.2 (prs_mem p as rs (nth_mem _ t p e)).2
  obtain ⟨n, _, hn⟩ := PrimC.good_c L FL (char0_L L φ h10) (prs as rs).length
    (fun t => aD L α (nthO (prs as rs) t)) (fun t => bD L β (nthO (prs as rs) t)) hb
  have hφc : φ.f (nK ratR n) = nK L n := QFac.nK_map ratR L φ n
  obtain ⟨P, nP, hP, hPγ⟩ := PrimQ.norm_root L φ h0 hs aG cG hB f nf hf (nK ratR n) β α hβ hα
  obtain ⟨H, e, hH, hirr, hHγ⟩ := QFac.irr_root_Q L φ h10 hL P nP hP _ hPγ
  have hGD : mk ratR ratFT.Z ((coef ratR H.1 0 :: MonicD.firstN ratR H.1.tail e) ++ [ratR.one]) = H :=
    (mk_eq ratR ratFT.Z _ _ (ext_symm ratR _ _ (MonicD.monic_split ratR (e + 1) H.1 hH))).trans (mk_val ratR ratFT.Z H)
  generalize coef ratR H.1 0 = k0 at hGD
  generalize MonicD.firstN ratR H.1.tail e = ks at hGD
  have hI : LibIrrDomain.Irr (polRing ratR ratFT.Z) (mk ratR ratFT.Z ((k0 :: ks) ++ [ratR.one])) := by
    rw [hGD]
    exact hirr
  have hγ : ev L (((k0 :: ks) ++ [ratR.one]).map φ.f) (L.add α (L.mul (φ.f (nK ratR n)) β)) = L.zero := by
    have e2 := FactorRoot.EV_mk ratR L φ ratFT.Z (L.add α (L.mul (φ.f (nK ratR n)) β)) ((k0 :: ks) ++ [ratR.one])
    rw [hGD] at e2
    exact e2.symm.trans hHγ
  have hGm : MonicD ratR ((h0 :: hs) ++ [ratR.one]) (hs.length + 1) :=
    ⟨NormCoprime.coef_app_len ratR ratR.one (h0 :: hs), NormCoprime.coef_app_gt ratR ratR.one (h0 :: hs)⟩
  have hnz : ∀ b, b ∈ rs → FL.Z.isZ (ev L (f.map φ.f)
      (L.add (L.add α (L.mul (φ.f (nK ratR n)) β)) (L.neg (L.mul (φ.f (nK ratR n)) b)))) = false := fun b hb' => by
    rw [← ProdRoot.ev_id L FL _ (f.map φ.f), hfs]
    apply ProdRoot.nonroot L FL h10 hL as
    intro t ht
    obtain ⟨i, hi, hti⟩ := mem_nth (prs as rs) (t, b) (mem_prs t b as rs ht hb')
    have h1 : FL.Z.isZ (L.add (aD L α (nthO (prs as rs) i)) (L.mul (nK L n) (bD L β (nthO (prs as rs) i)))) = false :=
      hn i hi
    rw [hti] at h1
    have e2 : L.add (L.add (L.add α (L.mul (φ.f (nK ratR n)) β)) (L.neg (L.mul (φ.f (nK ratR n)) b))) (L.neg t)
        = L.add (L.add α (L.neg t)) (L.mul (nK L n) (L.add β (L.neg b))) := by
      rw [hφc]
      lib_ring
    rw [e2]
    exact h1
  exact ⟨k0, ks, hI, _, hγ, ⟨nK ratR n, rfl⟩, prim_step L FL φ h10 k0 ks hI _ hγ f ((h0 :: hs) ++ [ratR.one]) (hs.length + 1) hGm
    (nK ratR n) α β rs hsplit hβ (by lib_ring) hα hnz⟩

end

end PrimQLin

#print axioms PrimQLin.prim_QL
