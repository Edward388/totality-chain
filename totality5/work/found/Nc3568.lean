/-
  T330 generated piece Nc3568 (gen_noclock.py from found/Pnp3568, blocks with no clock of Pnp3585). found/Nc3568 -- H67 route (i), step 8f-5c-5: the decider program with the final phase plugged in.
  In the run theorem dec_runH of Pnp3554 take the prep map hPf (domain: round states InR), the string scan hFs d and
  the output map hOq d of Pnp3565, the empty start pair list, and k = |d|. Three of its conditions are now theorems:
  the state after N rounds is a round state (hPP, by round_end of Pnp3566); the scan meets the step conditions
  (hG, by hPf_gap of Pnp3562 and scan_good of Pnp3564, with the bounds bS uN QN k <= LF and pe eF (bS uN QN k + 1) <= mF,
  where uN, QN are the prefix and query field of the gap argument after N rounds); and the output map's domain holds
  (hPO). The decider program then runs from the input to its end within the bound of dec_runH, and its output
  register holds the output map's value (dec_runF), which out_yes / out_no of Pnp3567 evaluate.
    * psN, uN, QN, dec_runF.
  CIC dependence: none.
-/
import found.Nc3567
import found.Pnp3585
import found.Pnp3593
import found.Nc3554
import found.Nc3566
namespace Found.Nc3568
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Runs)
open Found.Pnp3352 (CompRMD)
open Found.Nc3455 (srcF v0F LmF)
open Found.Pnp3436 (StIn6 stepH6)
open Found.Pnp3440 (h2)
open Found.Nc3415 (itG)
open Found.Pnp3366 (foldS)
open Found.Pnp2290 (lgF)
open Found.Pnp59 (inpR)
open Found.Nc3497 (hB lB)
open Found.Nc3553 (zH decProgH)
open Found.Nc3552 (hBG)
open Found.Pnp8 (allBits)
open Found.Pnp2673 (pairsOf)
open Found.Pnp2638 (iterP)
open Found.Pnp3562 (hPf InR)
open Found.Nc3565 (hOq)

/-- the gap argument's points after N rounds. -/
def psN (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool) (N : Nat) : List (List Bool) :=
  iterP (fun ps => Found.Pnp2636.amin (Found.Pnp2685.ctrH n L l M c hh f g ps) d (allBits d.length)) N []

/-- the prefix after N rounds. -/
def uN (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool) (N : Nat) : List Bool :=
  Found.Pnp2759.srch (Found.Pnp2762.Pq n L f (psN n L l M c hh g f d N)) L []

/-- the query field after N rounds. -/
def QN (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool) (N : Nat) : List Bool :=
  Found.Pnp3559.qF n L (pairsOf f (psN n L l M c hh g f d N)).length (Found.Pnp2629.pchain (pairsOf f (psN n L l M c hh g f d N)))

/-- **the decider program with the final phase plugged in.** -/
theorem dec_runF (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (cK : CompRMD PK FK eK hK)
    (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (cV : CompRMD PV FV eV hV)
    (FP : List Ins) (eP : PE) (cP : CompRMD InR FP eP hPf)
    (FF : List Ins) (eF : PE) (cF : CompRMD (Found.Pnp3591.ScanIn d.length) FF eF (Found.Pnp3557.hFs d))
    (FO : List Ins) (eO : PE) (cO : CompRMD (Found.Pnp3591.ScanIn d.length) FO eO (hOq d))
    (mK mV m m2 mP mF mF2 N LF La Lb : Nat)
    (hPK : PK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true))
    (hPV : PV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true))
    (hmK : pe eK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mK)
    (hmV : pe eV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mV)
    (eK0 : hK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = List.replicate N false)
    (eV0 : hV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = v0F n L l M hh g d.length (pairsOf f []))
    (hm : pe e (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m)
    (hm2 : pe e2 (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m2)
    (hmP : pe eP (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f []))).length <= mP)
    (hLF : Found.Pnp3564.bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length <= LF)
    (hmF : pe eF (Found.Pnp3564.bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= mF)
    (hmO : pe eO (false :: foldS (Found.Pnp3557.hFs d) (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) (srcF d.length f)).length <= mF2)
    (hLa : (foldS (Found.Pnp3557.hFs d) (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) (srcF d.length f)).length <= La)
    (hLb : (hOq d (false :: foldS (Found.Pnp3557.hFs d) (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) (srcF d.length f))).length <= Lb) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= hB (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])) mK mV FK FV +
        lB (srcF d.length f).length (LmF n L l M hh g d.length (pairsOf f []).length N) N m m2 F F2 +
        Found.Nc3554.cPB (itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))
          (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) mP FP +
        hBG (srcF d.length f) La Lb FF FO mF LF mF2
          (hOq d (false :: foldS (Found.Pnp3557.hFs d) (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) (srcF d.length f))) /\
      Runs (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) NN 0 (inpR (srcF d.length f))
        (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5) y /\
      y 16 = revApp (hOq d (false :: foldS (Found.Pnp3557.hFs d) (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) (srcF d.length f))) [] :=
  match Found.Nc3566.round_end n L l M c hh g f d.length d hg [] N with
  | ⟨c', er⟩ => by
    have hPP : InR (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f []))) := by
      rw [er]; exact ⟨false, c', [], _, _, _, n, L, l, hh, _, rfl⟩
    have hG : Found.Pnp3366.GoodF (Found.Pnp3591.ScanIn d.length) eF (Found.Pnp3557.hFs d) mF LF
        (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) (srcF d.length f) := by
      rw [er, Found.Pnp3562.hPf_gap]
      exact Found.Pnp3591.scan_goodD d (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) L d.length eF mF LF
        (by show (Found.Pnp2759.srch _ L []).length = L; rw [Found.Pnp2759.srch_len]; exact Nat.zero_add L)
        hLF hmF _ _ (Found.Pnp3440.len_zs d.length) (Nat.zero_le _)
    exact Found.Nc3554.dec_runH n L l M hh g f d.length (pairsOf f []) (fun p h => by cases h)
      F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV InR FP eP hPf cP (Found.Pnp3591.ScanIn d.length) FF eF (Found.Pnp3557.hFs d) cF
      (Found.Pnp3591.ScanIn d.length) FO eO (hOq d) cO mK mV m m2 mP mF mF2 N LF La Lb hPK hPV hmK hmV eK0 eV0 hm hm2 hPP hmP hG
      (Found.Pnp3593.end_in n L l M c hh g f d hg N) hmO hLa hLb

end Found.Nc3568

#print axioms Found.Nc3568.dec_runF
