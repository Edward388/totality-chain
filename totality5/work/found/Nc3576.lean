/-
  T330 generated piece Nc3576 (gen_noclock.py from found/Pnp3576, blocks with no clock of Pnp3585). found/Nc3576 -- H67 route (i), step 8f-5d-5: the decider rejects hard tables in linearly many steps.
  The step bound decB is at most Tb * aD Y + bD Y under the size bounds S and Y of dec_linYes (decB_lin, from
  len_loop_sq, bS_le, wS_len, decB_le and decXY_lin). So with the seed family of dec_noR (Pnp3571) every hard table makes
  the decider program stop within Tb * aD Y + bD Y steps with output register [false] (dec_linNo).
    * decB_lin, dec_linNo.
  CIC dependence: none.
-/
import found.Nc3575
import found.Pnp3585
import found.Nc3524
import found.Nc3571
import found.Nc3572
import found.Nc3573
import found.Nc3574
namespace Found.Nc3576
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Runs)
open Found.Owf127 (maxR)
open Found.Pnp3352 (CompRMD)
open Found.Nc3455 (srcF v0F LmF IcF)
open Found.Pnp3436 (StIn6 stepH6)
open Found.Pnp3440 (h2)
open Found.Nc3415 (itG)
open Found.Pnp2290 (lgF)
open Found.Pnp59 (inpR)
open Found.Nc3553 (zH decProgH)
open Found.Pnp2673 (pairsOf)
open Found.Pnp3562 (hPf InR)
open Found.Nc3565 (hOq)
open Found.Pnp3564 (bS)
open Found.Nc3568 (uN QN)
open Found.Nc3570 (decB)
open Found.Nc3574 (aD bD)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)

/-- **the step bound is linear in the table length.** -/
theorem decB_lin (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (hd : d.length = n + 1) (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (F F2 FK FV FP FF FO : List Ins) (mK mV m m2 mP mF mF2 N LF S : Nat)
    (hS : 1 <= S) (hn : n <= S) (hL : L <= S) (hl : l <= S) (hhh : hh <= S) (hk : d.length <= S)
    (hI : IcF L l M g <= S) (hp : (pairsOf f []).length + N <= S)
    (Tb Y : Nat) (hT : (srcF d.length f).length <= Tb) (hlg : lgF (srcF d.length f).length (srcF d.length f).length <= Y)
    (hY : 168 * (S * S) <= Y) (hNY : N <= Y) (h1 : 1 <= Y)
    (hmKY : mK <= Y) (hmVY : mV <= Y) (hmY : m <= Y) (hm2Y : m2 <= Y) (hmPY : mP <= Y) (hmFY : mF <= Y) (hLFY : LF <= Y)
    (hmF2Y : mF2 <= Y)
    (hRF : maxR F + 17 <= Y) (hRF2 : maxR F2 + 17 <= Y) (hRFK : maxR FK + 17 <= Y) (hRFV : maxR FV + 17 <= Y)
    (hRFP : maxR FP + 17 <= Y) (hRFF : maxR FF + 17 <= Y) (hRFO : maxR FO + 17 <= Y) :
    decB n L l M c hh g f d F F2 FK FV FP FF FO mK mV m m2 mP mF mF2 N LF <= Tb * aD Y + bD Y := by
  have hLS := Found.Nc3524.len_loop_sq n L l M hh g f d.length (pairsOf f []) (fun p h => by cases h) N S hS hn hL hl hhh hk hI hp
  have hNS : N <= S := Nat.le_trans (Nat.le_of_eq (Nat.zero_add N).symm) (hp : 0 + N <= S)
  have h126 : 126 * (S * S) <= Y := Nat.le_trans (Nat.mul_le_mul_right (S * S) (Nat.le_add_right 126 42 : 126 <= 168)) hY
  have hBS : bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length <= Y :=
    Nat.le_trans (Found.Nc3572.bS_le n L l M c hh g f d N S hd hS hn hL hNS) h126
  have hb := Found.Nc3573.decB_le n L l M c hh g f d F F2 FK FV FP FF FO mK mV m m2 mP mF mF2 N LF Tb Y hT hlg hNY
    (Nat.le_trans hLS.2.1 hY) (Nat.le_trans hLS.1 hY) (Nat.le_trans hLS.2.2 hY)
    (Nat.le_trans (Found.Nc3575.wS_len n L l M c hh g f d hg N) hBS) hBS
    hmKY hmVY hmY hm2Y hmPY hmFY hLFY hmF2Y h1 hRF hRF2 hRFK hRFV hRFP hRFF hRFO
  rw [Found.Nc3574.decXY_lin] at hb
  exact hb

/-- **no, in linearly many steps.** -/
theorem dec_linNo (n k h E s0 L : Nat) (hkh : k + 1 = (h + 1) + (h + 1)) (hN0 : (allBits (n + 1)).length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M kk hh N : Nat) (hc : 1 <= c) (hkk : kk + 1 = hh + hh)
    (hNN : (Found.Pnp2806.qbL (Found.Pnp2655.pairsW (allBits (n + 1)) N)).length * 2 ^ kk < pow2 c ^ hh)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c <= pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l <= (E + 1) ^ l) (d : List Bool)
    (hRl : (2 ^ L) ^ l <= 2 ^ N) (hl0 : 2 * (pow2 c * pow2 c * 2) + 1 <= 2 ^ l)
    (hd : d.length = n + 1) (hL0 : (2 * s0 + 1) * (n + 1 + s0) <= L) :
    Exists fun g : Nat -> List (List Bool) => (forall m, m < M -> forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) /\
      forall f : List Bool -> Bool,
      (forall (C : List Found.Pnp2512.NG) (o : Nat), Found.Pnp2512.WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length <= 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y (allBits (n + 1)) /\ Found.Pnp679.rdW (Found.Pnp2512.runN y C) o ≠ f y) ->
      (forall V, Found.Pnp2603.GoodR (n + 1) L V -> Exists fun y => List.Mem y (allBits (n + 1)) /\ Found.Pnp2600.votes y V ≠ f y) ->
      forall (F : List Ins) (e : PE) (_ : CompRMD StIn6 F e stepH6) (F2 : List Ins) (e2 : PE) (_ : CompRMD (fun _ => True) F2 e2 h2) (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (_ : CompRMD PK FK eK hK) (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (_ : CompRMD PV FV eV hV) (FP : List Ins) (eP : PE) (_ : CompRMD InR FP eP hPf) (FF : List Ins) (eF : PE) (_ : CompRMD (Found.Pnp3591.ScanIn d.length) FF eF (Found.Pnp3557.hFs d)) (FO : List Ins) (eO : PE) (_ : CompRMD (Found.Pnp3591.ScanIn d.length) FO eO (hOq d)) (mK mV m m2 mP mF mF2 LF S : Nat) (_ : PK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true)) (_ : PV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true)) (_ : pe eK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mK) (_ : pe eV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mV) (_ : hK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = List.replicate N false) (_ : hV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = v0F n L l M hh g d.length (pairsOf f [])) (_ : pe e (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m) (_ : pe e2 (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m2) (_ : 1 <= S) (_ : n <= S) (_ : L <= S) (_ : l <= S) (_ : hh <= S) (_ : d.length <= S) (_ : IcF L l M g <= S) (_ : (pairsOf f []).length + N <= S) (_ : pe eP (168 * (S * S) + 1) <= mP) (_ : bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length <= LF) (_ : pe eF (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= mF) (_ : pe eO (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= mF2) (Tb Y : Nat) (_ : (srcF d.length f).length <= Tb) (_ : lgF (srcF d.length f).length (srcF d.length f).length <= Y) (_ : 168 * (S * S) <= Y) (_ : N <= Y) (_ : 1 <= Y) (_ : mK <= Y) (_ : mV <= Y) (_ : m <= Y) (_ : m2 <= Y) (_ : mP <= Y) (_ : mF <= Y) (_ : LF <= Y) (_ : mF2 <= Y) (_ : maxR F + 17 <= Y) (_ : maxR F2 + 17 <= Y) (_ : maxR FK + 17 <= Y) (_ : maxR FV + 17 <= Y) (_ : maxR FP + 17 <= Y) (_ : maxR FF + 17 <= Y) (_ : maxR FO + 17 <= Y),
      Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= Tb * aD Y + bD Y /\
      Runs (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) NN 0 (inpR (srcF d.length f))
        (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5) y /\ y 16 = [false] :=
  match Found.Nc3571.dec_noR n k h E s0 L hkh hN0 l c M kk hh N hc hkk hNN hM hb d hRl hl0 hd hL0 with
  | ⟨g, hT, hg⟩ => ⟨g, hT, fun f hno hno2 F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV FP eP cP FF eF cF FO eO cO mK mV m m2 mP mF mF2 LF S hPK hPV hmK hmV eK0 eV0 hm hm2 hS hn hL hl hhh hk hI hp hmP hLF hmF hmO Tb Y hTb hlg hY hNY h1 hmKY hmVY hmY hm2Y hmPY hmFY hLFY hmF2Y hRF hRF2 hRFK hRFV hRFP hRFF hRFO => by
      have hg' : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length := fun m hm z hz => by
        rw [hT m hm z hz]; exact Nat.le_add_right _ _
      match hg f hno hno2 F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV FP eP cP FF eF cF FO eO cO mK mV m m2 mP mF mF2 LF S hPK hPV hmK hmV eK0 eV0 hm hm2 hS hn hL hl hhh hk hI hp hmP hLF hmF hmO with
      | ⟨NN, y, hN', hR, hy⟩ => exact ⟨NN, y, Nat.le_trans hN' (decB_lin n L l M c hh g f d hd hg' F F2 FK FV FP FF FO
          mK mV m m2 mP mF mF2 N LF S hS hn hL hl hhh hk hI hp Tb Y hTb hlg hY hNY h1 hmKY hmVY hmY hm2Y hmPY hmFY hLFY hmF2Y
          hRF hRF2 hRFK hRFV hRFP hRFF hRFO), hR, hy⟩⟩

end Found.Nc3576

#print axioms Found.Nc3576.decB_lin
#print axioms Found.Nc3576.dec_linNo
