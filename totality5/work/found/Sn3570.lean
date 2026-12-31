/-
  T330 generated piece Sn3570 (gen_seedless.py from found/Nc3570, seedless count of Pnp3613/Pnp3614). found/Sn3570 -- H67 route (i), step 8f-5c-7: the decider program accepts tables with a good circuit.
  The round loop's end state has at most 168 S^2 bits once n, L, l, hh, |d|, the seed count and N are at most S
  (len_loop_sq of Pnp3524), so the prep budget condition of dec_runL (Pnp3569) holds once pe eP (168 S^2 + 1) <= mP
  (dec_runP). The step bound of the run is named decB. If the table f agrees with a good vote circuit of size s0 on
  every point of length |d| = n + 1, the decider program stops within decB steps with output register [true]
  (dec_yesR, by out_yes of Pnp3567).
    * decB, dec_runP, dec_yesR.
  CIC dependence: none.
-/
import found.Sn3569
import found.Sn3524
import found.Sl3585
import found.Sn3554
import found.Sn3567
import found.Pnp3614
namespace Found.Sn3570
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Runs)
open Found.Pnp3352 (CompRMD)
open Found.Sn3455 (srcF v0F LmF IcF)
open Found.Sl3436 (StIn6 stepH6)
open Found.Sl3440 (h2)
open Found.Sn3415 (itG)
open Found.Pnp3366 (foldS)
open Found.Pnp2290 (lgF)
open Found.Pnp59 (inpR)
open Found.Sn3497 (hB lB)
open Found.Sn3553 (zH decProgH)
open Found.Sn3552 (hBG)
open Found.Pnp2673 (pairsOf)
open Found.Sl3562 (hPf InR)
open Found.Sn3565 (hOq)
open Found.Sl3564 (bS)
open Found.Sn3568 (uN QN)

/-- the step bound of the decider run. -/
def decB (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (F F2 FK FV FP FF FO : List Ins) (mK mV m m2 mP mF mF2 N LF : Nat) : Nat :=
  hB (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])) mK mV FK FV +
    lB (srcF d.length f).length (LmF n L l M hh g d.length (pairsOf f []).length N) N m m2 F F2 +
    Found.Sn3554.cPB (itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))
      (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) mP FP +
    hBG (srcF d.length f) (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length) 1 FF FO mF LF mF2
      (hOq d (false :: foldS (Found.Sl3557.hFs d) (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) (srcF d.length f)))

/-- **the decider run with the prep budget from one size bound S.** -/
theorem dec_runP (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (cK : CompRMD PK FK eK hK)
    (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (cV : CompRMD PV FV eV hV)
    (FP : List Ins) (eP : PE) (cP : CompRMD InR FP eP hPf)
    (FF : List Ins) (eF : PE) (cF : CompRMD (Found.Sl3591.ScanIn d.length) FF eF (Found.Sl3557.hFs d))
    (FO : List Ins) (eO : PE) (cO : CompRMD (Found.Sl3591.ScanIn d.length) FO eO (hOq d))
    (mK mV m m2 mP mF mF2 N LF S : Nat)
    (hPK : PK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true))
    (hPV : PV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true))
    (hmK : pe eK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mK)
    (hmV : pe eV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mV)
    (eK0 : hK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = List.replicate N false)
    (eV0 : hV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = v0F n L l M hh g d.length (pairsOf f []))
    (hm : pe e (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m)
    (hm2 : pe e2 (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m2)
    (hS : 1 <= S) (hn : n <= S) (hL : L <= S) (hl : l <= S) (hhh : hh <= S) (hk : d.length <= S)
    (hI : IcF L l M g <= S) (hp : (pairsOf f []).length + N <= S)
    (hmP : pe eP (168 * (S * S) + 1) <= mP)
    (hLF : bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length <= LF)
    (hmF : pe eF (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= mF)
    (hmO : pe eO (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= mF2) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= decB n L l M c hh g f d F F2 FK FV FP FF FO mK mV m m2 mP mF mF2 N LF /\
      Runs (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) NN 0 (inpR (srcF d.length f))
        (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5) y /\
      y 16 = revApp (hOq d (false :: foldS (Found.Sl3557.hFs d) (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) (srcF d.length f))) [] :=
  have hE := (Found.Sn3524.len_loop_sq n L l M hh g f d.length (pairsOf f []) (fun p h => by cases h) N S hS hn hL hl hhh hk hI hp).2.2
  Found.Sn3569.dec_runL n L l M c hh g f d hg F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV FP eP cP FF eF cF FO eO cO
    mK mV m m2 mP mF mF2 N LF hPK hPV hmK hmV eK0 eV0 hm hm2
    (Nat.le_trans (Found.Pnp3.pe_mono _ _ (Nat.succ_le_succ hE) eP) hmP) hLF hmF hmO

/-- **yes: a table with a good vote circuit makes the decider program output true.** -/
theorem dec_yesR (n L l M c hh s0 : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (hd : d.length = n + 1)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (cK : CompRMD PK FK eK hK)
    (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (cV : CompRMD PV FV eV hV)
    (FP : List Ins) (eP : PE) (cP : CompRMD InR FP eP hPf)
    (FF : List Ins) (eF : PE) (cF : CompRMD (Found.Sl3591.ScanIn d.length) FF eF (Found.Sl3557.hFs d))
    (FO : List Ins) (eO : PE) (cO : CompRMD (Found.Sl3591.ScanIn d.length) FO eO (hOq d))
    (mK mV m m2 mP mF mF2 N LF S : Nat)
    (hPK : PK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true))
    (hPV : PV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true))
    (hmK : pe eK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mK)
    (hmV : pe eV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mV)
    (eK0 : hK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = List.replicate N false)
    (eV0 : hV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = v0F n L l M hh g d.length (pairsOf f []))
    (hm : pe e (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m)
    (hm2 : pe e2 (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m2)
    (hS : 1 <= S) (hn : n <= S) (hL : L <= S) (hl : l <= S) (hhh : hh <= S) (hk : d.length <= S)
    (hI : IcF L l M g <= S) (hp : (pairsOf f []).length + N <= S)
    (hmP : pe eP (168 * (S * S) + 1) <= mP)
    (hLF : bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length <= LF)
    (hmF : pe eF (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= mF)
    (hmO : pe eO (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= mF2)
    (hL0 : (2 * s0 + 1) * (n + 1 + s0) <= L)
    (V : Prod (List Found.Pnp2512.NG) Nat) (hV0 : Found.Pnp2603.GoodR (n + 1) s0 V)
    (hf : forall y : List Bool, y.length = n + 1 -> Found.Pnp2600.votes y V = f y) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= decB n L l M c hh g f d F F2 FK FV FP FF FO mK mV m m2 mP mF mF2 N LF /\
      Runs (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) NN 0 (inpR (srcF d.length f))
        (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5) y /\ y 16 = [true] :=
  match dec_runP n L l M c hh g f d hg F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV FP eP cP FF eF cF FO eO cO
      mK mV m m2 mP mF mF2 N LF S hPK hPV hmK hmV eK0 eV0 hm hm2 hS hn hL hl hhh hk hI hp hmP hLF hmF hmO with
  | ⟨NN, y, hN, hR, hy⟩ => ⟨NN, y, hN, hR, by
      rw [hy]; exact Found.Sn3567.out_yes n L l M c hh s0 g f d hd hg N hL0 V hV0 hf⟩

end Found.Sn3570

#print axioms Found.Sn3570.dec_runP
#print axioms Found.Sn3570.dec_yesR
