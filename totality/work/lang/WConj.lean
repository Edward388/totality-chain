/-
  lang/WConj — the roots of the layer polynomial among the conjugates of a number field (LGL P2d-0, T4, K7c,
  MG9d-3c-3h, toward Tower.galois). For the n pairwise distinct roots of the monic integer polynomial
  H = rv (C0 :: Cs) ++ [1] in the number field, one choice of conjugate data gives root sequences over the Dedekind
  layer and pair relations with one constant D (lang/ConjBoth.conj_total). Enlarging the pair constant to
  D′ = D (2δ+1) + 2δ (lang/PairScale.pair_scale, dp_eq) makes the root bound at least ℓ^(2δ+1) (big_exp), and with
  the index list dl n (lang/ConjPick) lang/WRootsF.w_roots_f gives: there are step constants such that for every
  precision of a local factorization H = w b + M_n e′ with deg w = r + 1, exactly deg w of the n conjugate samples
  pass the root test of w and each starts a root sequence of w (w_conj).
    w_conj
  Lean 4 core plus lang/WRootsF, lang/PairScale, lang/ConjPick; proofs by hand, no axioms.
-/
import lang.WRootsF
import lang.PairScale
import lang.ConjPick

namespace WConj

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

/-- **among the n conjugates, deg w pass the root test of the layer polynomial w, each starting a root sequence.** -/
theorem w_conj (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g0 : Int) (gs p F : List Int)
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
    Exists fun cs : List (CD h) => cs.length = as.length ∧ Exists fun cG : Nat => Exists fun cB : Nat =>
      ∀ n c a : Nat, δ + δ + 1 + n = cG + 0 + 1 + (cB + 0 + 1) + c →
      ∀ (w0 : List Int) (b e1 : PolT intR intZT), w0.length = rw' + 1 →
      mk intR intZT (rv (C0 :: Cs) ++ [intR.one]) = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT (w0 ++ [intR.one])) b)
        ((polRing intR intZT).mul (mk intR intZT [Mn j δ n]) e1) →
      (filt (pT (fun _ => pm2 j (cG + 0)) (g0 :: gs) (GwL (g0 :: gs) w0) 0) ((ConjPick.dl cs.length).map fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (cG + 0 + 1 + (cB + 0 + 1) + a))))).length = w0.length ∧
        ∀ x, x ∈ ((ConjPick.dl cs.length).map fun i => qred intR intZT (g0 :: gs) (mk intR intZT (ConjBoth.rsT (g0 :: gs) j Cs r0 cs i (cG + 0 + 1 + (cB + 0 + 1) + a)))) → pT (fun _ => pm2 j (cG + 0)) (g0 :: gs) (GwL (g0 :: gs) w0) 0 x = true →
          Exists fun r' : Nat → List Int =>
            AlgClos.RootSeq (j + 1 + 1) (w0 ++ [intR.one]) ((g0 :: gs) ++ [intR.one]) r' ∧ r' 0 = x.1.1 := by
  obtain ⟨cs, hlen, hroot, D, hD⟩ := ConjBoth.conj_total j hpr g0 gs p F e' hI hGm hF h hIq r0 hr0 C0 Cs as has hne
  have hab' : rw' + 1 + dq = (ConjPick.dl cs.length).length := by
    rw [ConjPick.dl_len, hlen]
    exact hab
  have hn : 0 < cs.length := by
    rw [hlen, ← hab]
    exact Nat.lt_of_lt_of_le (Nat.succ_pos rw') (Nat.le_add_right (rw' + 1) dq)
  exact ⟨cs, hlen, WRootsF.w_roots_f j hpr (g0 :: gs) p hI f' hφ' e' hdeg FL U V W hG hB hw Zq (rv (C0 :: Cs) ++ [intR.one]) (rw' + 1) dq δ
    (D * (δ + δ + 1) + (δ + δ)) (PairScale.big_exp D δ rw') (ConjBoth.rsT (g0 :: gs) j Cs r0 cs) cs.length hn hroot
    (ConjPick.dl cs.length) (ConjPick.dl_lt cs.length) (ConjPick.dl_dist cs.length)
    (fun i i2 hi hi2 hne N => PairScale.pair_scale (g0 :: gs) j D (D * (δ + δ + 1) + (δ + δ)) (δ + δ + 1)
      (PairScale.dp_eq D δ) _ _ N
      (hD i i2 (ConjPick.dl_lt cs.length i hi) (ConjPick.dl_lt cs.length i2 hi2) hne N))
    hab' hp wd hnd A B E hBH hm⟩

end WConj

#print axioms WConj.w_conj
