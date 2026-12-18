/-
  lang/WConjE — lang/WConjD.w_conj_d with the constants exposed (LGL P2d-0, T4, K7c, MG9d-3c-3h, toward
  Tower.galois): the pair constant D of the conjugates (lang/ConjBoth.conj_total) and the step constants
  cG + 1 = (D′+1)^tri(deg w + 1), cB + 1 = (D′+1)^tri(dq + 1), D′ = D (2δ+1) + 2δ (lang/WRootsFE.w_roots_fe), so that
  the precision of the local factorization can be bounded in terms of D, δ and deg H (w_conj_e).
    w_conj_e
  Lean 4 core plus lang/WConjD, lang/WRootsFE; proofs by hand, no axioms.
-/
import lang.WConjD
import lang.WRootsFE

namespace WConjE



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

/-- **the same with the pair constant D and the step constants exposed.** -/
theorem w_conj_e (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g0 : Int) (gs p F : List Int)
    (e' : Nat)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (hGm : Gm intR intZT (g0 :: gs) = (polRing intR intZT).add
      (pw (polRing intR intZT) (mk intR intZT (p ++ [intR.one])) (e' + 1))
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat (j + 1 + 1)]) (mk intR intZT F)))
    (hF : LayerM.inM j (g0 :: gs) p (qred intR intZT (g0 :: gs) (mk intR intZT F)) = false)
    (h : List Int) (hIq : ResField.Irr ratR ratFT (h.map castH.f))
    (r0 : Nat → List Int) (hr0 : AlgClos.RootSeq (j + 2) (h ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r0)
    (C0 : Int) (Cs : List Int) (as : List (QT ratR ratFT.Z (h.map castH.f)))
    (has : ∀ i : Nat, ∀ hi : i < as.length, ev (qRing ratR ratFT.Z (h.map castH.f))
      (rv (((C0 :: Cs).map (iota intR intZT h).f).map (quotMapH intR intZT ratR ratFT.Z castH h).f)
        ++ [(qRing ratR ratFT.Z (h.map castH.f)).one]) (as.get ⟨i, hi⟩) = (qRing ratR ratFT.Z (h.map castH.f)).zero)
    (hne : ∀ i i2 : Nat, ∀ hi : i < as.length, ∀ hi2 : i2 < as.length, (i = i2 → False) →
      (QuotZT.qTestZ ratR ratFT.Z (h.map castH.f)).isZ ((qRing ratR ratFT.Z (h.map castH.f)).add (as.get ⟨i, hi⟩)
        ((qRing ratR ratFT.Z (h.map castH.f)).neg (as.get ⟨i2, hi2⟩))) = false)
    (hw : 1 ≤ (g0 :: gs).length) (Zq : ZTest (qRing intR intZT (g0 :: gs)))
    (f' : Nat) (hφ' : MonicD intR (p ++ [intR.one]) (f' + 1)) (hdeg : (e' + 1) * (f' + 1) ≤ (g0 :: gs).length)
    (FL U V W : QT intR intZT (g0 :: gs))
    (hG : (qRing intR intZT (g0 :: gs)).add (pw (qRing intR intZT (g0 :: gs)) (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) FL) = (qRing intR intZT (g0 :: gs)).zero)
    (hB : (qRing intR intZT (g0 :: gs)).add ((qRing intR intZT (g0 :: gs)).mul FL U) ((qRing intR intZT (g0 :: gs)).mul (qred intR intZT (g0 :: gs) (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT (g0 :: gs)).add (qRing intR intZT (g0 :: gs)).one ((qRing intR intZT (g0 :: gs)).mul ((iota intR intZT (g0 :: gs)).f (Int.ofNat (j + 1 + 1))) W))
    (rw' dq δ : Nat) (hab : rw' + 1 + dq = as.length)
    (hp : ∀ d, d ∣ (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (wd : Nat) (hnd : FTAChain.Dv (j + 1 + 1) wd → False)
    (A B E : List Int) (hBH : HB j δ wd (rv (C0 :: Cs) ++ [intR.one]) A B E) (hm : MonicD intR (rv (C0 :: Cs) ++ [intR.one]) (dq + (rw' + 1))) :
    Exists fun cs : List (CD h) => cs.length = as.length ∧ Exists fun D : Nat => Exists fun cG : Nat => Exists fun cB : Nat =>
      (D * (δ + δ + 1) + (δ + δ) + 1) ^ tri (rw' + 1 + 1) = cG + 1 ∧ (D * (δ + δ + 1) + (δ + δ) + 1) ^ tri (dq + 1) = cB + 1 ∧
      ∀ n c : Nat, δ + δ + 1 + n = cG + 0 + 1 + (cB + 0 + 1) + c →
      ∀ (w0 : List Int) (b e1 : PolT intR intZT), w0.length = rw' + 1 →
      mk intR intZT (rv (C0 :: Cs) ++ [intR.one]) = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT (w0 ++ [intR.one])) b)
        ((polRing intR intZT).mul (mk intR intZT [Mn j δ n]) e1) →
      Exists fun rs : List (Nat → List Int) => rs.length = w0.length ∧
        DistList.All (fun r' => AlgClos.RootSeq (j + 1 + 1) (w0 ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r') rs ∧
        DistList.PairD (j + 1 + 1) ((g0 :: gs) ++ [intR.one]) rs := by
  obtain ⟨cs, hlen, hroot, D, hD⟩ := ConjBoth.conj_total j hpr g0 gs p F e' hI hGm hF h hIq r0 hr0 C0 Cs as has hne
  have hab' : rw' + 1 + dq = (ConjPick.dl cs.length).length := by
    rw [ConjPick.dl_len, hlen]
    exact hab
  have hn : 0 < cs.length := by
    rw [hlen, ← hab]
    exact Nat.lt_of_lt_of_le (Nat.succ_pos rw') (Nat.le_add_right (rw' + 1) dq)
  obtain ⟨s, _, cG, cB, hcG, hcB, hW⟩ := WRootsFE.w_roots_fe j hpr (g0 :: gs) p hI f' hφ' e' hdeg FL U V W hG hB hw Zq (rv (C0 :: Cs) ++ [intR.one]) (rw' + 1) dq δ
    (D * (δ + δ + 1) + (δ + δ)) rw' rfl (PairScale.big_exp D δ rw') (ConjBoth.rsT (g0 :: gs) j Cs r0 cs) cs.length hn hroot
    (ConjPick.dl cs.length) (ConjPick.dl_lt cs.length) (ConjPick.dl_dist cs.length)
    (fun i i2 hi hi2 hne N => PairScale.pair_scale (g0 :: gs) j D (D * (δ + δ + 1) + (δ + δ)) (δ + δ + 1)
      (PairScale.dp_eq D δ) _ _ N
      (hD i i2 (ConjPick.dl_lt cs.length i hi) (ConjPick.dl_lt cs.length i2 hi2) hne N))
    hab' hp wd hnd A B E hBH hm
  refine ⟨cs, hlen, D, cG, cB, hcG, hcB, fun n c hK w0 b e1 hw0 hH => ?_⟩
  obtain ⟨rs, hl, hA, hP⟩ := hW n c 0 hK w0 b e1 hw0 hH
  exact ⟨rs, hl, DistList.all_imp _ _ (fun r' hr' => hr'.1) rs hA, hP⟩



end WConjE

#print axioms WConjE.w_conj_e
