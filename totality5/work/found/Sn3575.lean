/-
  T330 generated piece Sn3575 (gen_seedless.py from found/Nc3575, seedless count of Pnp3613/Pnp3614). found/Sn3575 -- H67 route (i), step 8f-5d-4: the decider accepts good tables in linearly many steps.
  The prep call's result is a scan start state, so its length is at most the scan state bound (wS_len, by lenE of
  Pnp3564). With one size bound S on n, L, l, hh, |d|, the seed count and N, every size the step bound needs is at most
  168 S^2 (len_loop_sq of Pnp3524, bS_le of Pnp3572). So if also the budgets, the register counts plus 17, the log
  length and N are at most Y >= 168 S^2, the decider program accepts every table with a good vote circuit within
  Tb * aD Y + bD Y steps, Tb a bound on the table length (dec_linYes, from dec_yesR, decB_le and decXY_lin).
    * wS_len, dec_linYes.
  CIC dependence: none.
-/
import found.Sn3574
import found.Sl3585
import found.Sn3524
import found.Sn3566
import found.Sn3570
import found.Sn3572
import found.Sn3573
import found.Pnp3614
namespace Found.Sn3575
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Runs)
open Found.Owf127 (maxR)
open Found.Pnp3352 (CompRMD)
open Found.Sn3455 (srcF v0F LmF IcF)
open Found.Sl3436 (StIn6 stepH6)
open Found.Sl3440 (h2)
open Found.Sn3415 (itG)
open Found.Pnp2290 (lgF)
open Found.Pnp59 (inpR)
open Found.Sn3553 (zH decProgH)
open Found.Pnp2673 (pairsOf)
open Found.Sl3562 (hPf InR)
open Found.Sn3565 (hOq)
open Found.Sl3564 (bS)
open Found.Sn3568 (uN QN)
open Found.Sn3574 (aD bD)

/-- **the prep call's result is within the scan state bound.** -/
theorem wS_len (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) (N : Nat) :
    (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))).length <=
      bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length :=
  match Found.Sn3566.round_end n L l M c hh g f d.length d hg [] N with
  | ⟨_, er⟩ => by
    rw [er, Found.Sl3562.hPf_gap]
    exact Found.Sl3564.lenE _ _ d.length _ (Found.Sl3440.len_zs d.length) (Nat.zero_le _)

/-- **yes, in linearly many steps.** -/
theorem dec_linYes (n L l M c hh s0 : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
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
    (hf : forall y : List Bool, y.length = n + 1 -> Found.Pnp2600.votes y V = f y)
    (Tb Y : Nat) (hT : (srcF d.length f).length <= Tb) (hlg : lgF (srcF d.length f).length (srcF d.length f).length <= Y)
    (hY : 168 * (S * S) <= Y) (hNY : N <= Y) (h1 : 1 <= Y)
    (hmKY : mK <= Y) (hmVY : mV <= Y) (hmY : m <= Y) (hm2Y : m2 <= Y) (hmPY : mP <= Y) (hmFY : mF <= Y) (hLFY : LF <= Y)
    (hmF2Y : mF2 <= Y)
    (hRF : maxR F + 17 <= Y) (hRF2 : maxR F2 + 17 <= Y) (hRFK : maxR FK + 17 <= Y) (hRFV : maxR FV + 17 <= Y)
    (hRFP : maxR FP + 17 <= Y) (hRFF : maxR FF + 17 <= Y) (hRFO : maxR FO + 17 <= Y) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= Tb * aD Y + bD Y /\
      Runs (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) NN 0 (inpR (srcF d.length f))
        (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5) y /\ y 16 = [true] :=
  match Found.Sn3570.dec_yesR n L l M c hh s0 g f d hd hg F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV FP eP cP FF eF cF FO eO cO
      mK mV m m2 mP mF mF2 N LF S hPK hPV hmK hmV eK0 eV0 hm hm2 hS hn hL hl hhh hk hI hp hmP hLF hmF hmO hL0 V hV0 hf with
  | ⟨NN, y, hN', hR, hy⟩ => by
    have hLS := Found.Sn3524.len_loop_sq n L l M hh g f d.length (pairsOf f []) (fun p h => by cases h) N S hS hn hL hl hhh hk hI hp
    have hNS : N <= S := Nat.le_trans (Nat.le_of_eq (Nat.zero_add N).symm) (hp : 0 + N <= S)
    have h126 : 126 * (S * S) <= Y := Nat.le_trans (Nat.mul_le_mul_right (S * S) (Nat.le_add_right 126 42 : 126 <= 168)) hY
    have hBS : bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length <= Y :=
      Nat.le_trans (Found.Sn3572.bS_le n L l M c hh g f d N S hd hS hn hL hNS) h126
    have hb := Found.Sn3573.decB_le n L l M c hh g f d F F2 FK FV FP FF FO mK mV m m2 mP mF mF2 N LF Tb Y hT hlg hNY
      (Nat.le_trans hLS.2.1 hY) (Nat.le_trans hLS.1 hY) (Nat.le_trans hLS.2.2 hY)
      (Nat.le_trans (wS_len n L l M c hh g f d hg N) hBS) hBS
      hmKY hmVY hmY hm2Y hmPY hmFY hLFY hmF2Y h1 hRF hRF2 hRFK hRFV hRFP hRFF hRFO
    rw [Found.Sn3574.decXY_lin] at hb
    exact ⟨NN, y, Nat.le_trans hN' hb, hR, hy⟩

end Found.Sn3575

#print axioms Found.Sn3575.wS_len
#print axioms Found.Sn3575.dec_linYes
