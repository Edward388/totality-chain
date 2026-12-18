/-
  lang/WGalN — the precision of the local factorization fixed before the layer (LGL P2d-0, T4, K7c, MG9d-3c-3h).
  The step constants of lang/WGalU.w_gal_u, cG + 1 = X^tri(deg G + 1) and cB + 1 = X^tri(dq + 1) with
  X = D (2δ+1) + 2δ + 1, are bounded by M = X^tri(deg H + 1) since tri and X^(·) are monotone (tri_mono, pow_mono),
  so n = M + M satisfies δ + δ + 1 + n = cG + cB + 2 + c for some c (prec_ok). Hence one n, depending only on h,
  the polynomial H = C0 :: Cs ++ [1], its roots and δ, serves every Dedekind layer G and every factorization
  H = G b + M_n e1 (w_gal_n).
    le_ex', tri_mono, pow_mono, prec_ok, w_gal_n
  Lean 4 core plus lang/WGalU; proofs by hand, no axioms.
-/
import lang.WGalU

namespace WGalN

open DetChain LibRing HomVal
open LibInt (intR)
open LibRat (Q ratR)
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest PolT mk polRing)
open PolQuotZ (QT qRing qred Gm)
open AdjRootZ (iota)
open QuotMap (psi quotMapH)
open KronDivZ (castH)
open RatFieldT (ratFT)
open LocDich (intZT)
open HqEv (rv)
open ConjList (CD)
open FiltCount (filt)
open MonicD (MonicD)
open RootDichM (pm2)
open RootFix (pT)
open LocFirst (Mn HB)
open WPickC (GwL)
open HSplitD (tri)

theorem le_ex' {a b : Nat} (h : a ≤ b) : Exists fun c => b = a + c := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, by rw [hc]; rfl⟩

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (Nat.le_add_right (tri m) m)

theorem pow_mono (X : Nat) {a b : Nat} (h : a ≤ b) : (X + 1) ^ a ≤ (X + 1) ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (Nat.le_add_left ((X + 1) ^ m) ((X + 1) ^ m * X))

/-- **one precision for all degree splits.** -/
theorem prec_ok (X t a b δ cG cB : Nat) (hcG : (X + 1) ^ tri a = cG + 1) (hcB : (X + 1) ^ tri b = cB + 1)
    (ha : a ≤ t) (hb : b ≤ t) :
    Exists fun c => δ + δ + 1 + ((X + 1) ^ tri t + (X + 1) ^ tri t) = cG + 0 + 1 + (cB + 0 + 1) + c := by
  have h1 : cG + 1 ≤ (X + 1) ^ tri t := by
    rw [← hcG]
    exact pow_mono X (tri_mono ha)
  have h2 : cB + 1 ≤ (X + 1) ^ tri t := by
    rw [← hcB]
    exact pow_mono X (tri_mono hb)
  exact le_ex' (Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_add_left _ _))

/-- **the layer polynomial G with the precision n fixed before the layer.** -/
theorem w_gal_n (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (C0 : Int) (Cs : List Int) (as : List (QT ratR ratFT.Z (h.map castH.f)))
    (has : ∀ i : Nat, ∀ hi : i < as.length, ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) (as.get ⟨i, hi⟩) = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : ∀ i i2 : Nat, ∀ hi : i < as.length, ∀ hi2 : i2 < as.length, (i = i2 → False) →
      (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ ((qRing ratR ratFT.Z (h.map castH.f)).add (as.get ⟨i, hi⟩)
        ((qRing ratR ratFT.Z (h.map castH.f)).neg (as.get ⟨i2, hi2⟩))) = false) :
    Exists fun cs : List (CD h) => cs.length = as.length ∧ ∀ δ : Nat, Exists fun n : Nat =>
    ∀ (g0 : Int) (gs p F : List Int) (e' : Nat), ConjBothU.LayH j hpr g0 gs p F e' →
    ∀ r0 : Nat → List Int, AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r0 →
    ∀ (_ : 1 ≤ (g0 :: gs).length) (_ : ZTest (qRing intR intZT (g0 :: gs)))
      (f' : Nat) (_ : MonicD intR (p ++ [intR.one]) (f' + 1)) (_ : (e' + 1) * (f' + 1) ≤ (g0 :: gs).length)
      (FL U V W : QT intR intZT (g0 :: gs))
      (_ : (qRing intR intZT (g0 :: gs)).add (pw (qRing intR intZT (g0 :: gs)) (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) (e' + 1))
        ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) FL) = (qRing intR intZT (g0 :: gs)).zero)
      (_ : (qRing intR intZT (g0 :: gs)).add ((qRing intR intZT (g0 :: gs)).mul FL U) ((qRing intR intZT (g0 :: gs)).mul (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) V)
        = (qRing intR intZT (g0 :: gs)).add (qRing intR intZT (g0 :: gs)).one ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) W))
      (dq : Nat) (_ : gs.length + 1 + dq = as.length)
      (_ : ∀ d, d ∣ (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (wd : Nat) (_ : FTAChain.Dv (j + 1 + 1) wd → False)
      (A B E : List Int) (_ : HB j δ wd (rv (C0 :: Cs) ++ [intR.one]) A B E) (_ : MonicD intR (rv (C0 :: Cs) ++ [intR.one]) (dq + (gs.length + 1))),
      ∀ (b e1 : PolT intR intZT),
      mk intR intZT (rv (C0 :: Cs) ++ [intR.one]) = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT ((g0 :: gs) ++ [intR.one])) b)
        ((polRing intR intZT).mul (mk intR intZT [Mn j δ n]) e1) →
      Exists fun rs : List (Nat → List Int) => rs.length = gs.length + 1 ∧
        (∀ r', r' ∈ rs → AlgClos.RootSeq (j + 1 + 1) ((g0 :: gs) ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r') ∧
        ∀ a b : Nat, ∀ ha : a < rs.length, ∀ hb : b < rs.length, a ≠ b →
          AlgClos.DistinctSeq (j + 1 + 1) ((g0 :: gs) ++ [intR.one]) (rs.get ⟨a, ha⟩) (rs.get ⟨b, hb⟩) := by
  obtain ⟨cs, hl, D, hW⟩ := WGalU.w_gal_u j hpr h hIq C0 Cs as has hne
  refine ⟨cs, hl, fun δ => ⟨(D * (δ + δ + 1) + (δ + δ) + 1) ^ tri (as.length + 1) + (D * (δ + δ + 1) + (δ + δ) + 1) ^ tri (as.length + 1),
    fun g0 gs p F e' hL r0 hr0 hw Zq f' hφ' hdeg FL U V W hG hB dq hab hp wd hnd A B E hBH hm b e1 hH => ?_⟩⟩
  obtain ⟨cG, cB, hcG, hcB, hW2⟩ := hW g0 gs p F e' hL r0 hr0 hw Zq f' hφ' hdeg FL U V W hG hB dq δ hab hp wd hnd A B E hBH hm
  have le1 : gs.length + 1 + 1 ≤ as.length + 1 := by
    rw [← hab]
    exact Nat.succ_le_succ (Nat.le_add_right _ _)
  have le2 : dq + 1 ≤ as.length + 1 := by
    rw [← hab]
    exact Nat.succ_le_succ (Nat.le_add_left dq (gs.length + 1))
  obtain ⟨c, hc⟩ := prec_ok (D * (δ + δ + 1) + (δ + δ)) (as.length + 1) (gs.length + 1 + 1) (dq + 1) δ cG cB hcG hcB le1 le2
  exact hW2 _ c hc b e1 hH

end WGalN

#print axioms WGalN.le_ex'
#print axioms WGalN.tri_mono
#print axioms WGalN.pow_mono
#print axioms WGalN.prec_ok
#print axioms WGalN.w_gal_n
