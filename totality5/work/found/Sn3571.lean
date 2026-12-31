/-
  T330 generated piece Sn3571 (gen_seedless.py from found/Nc3571, seedless count of Pnp3613/Pnp3614). found/Sn3571 -- H67 route (i), step 8f-5c-8: the decider program rejects hard tables.
  For the parameters of the gap argument, every seed list g with the seed lengths the decider needs (the seedless
  count does not use it), and every table f with no small circuit and no good vote circuit of size L, and for any programs and budgets
  meeting the conditions of dec_runP (Pnp3570), the decider program stops within decB steps with output register
  [false] (dec_noR, by out_no of Pnp3567).
    * dec_noR.
  CIC dependence: none.
-/
import found.Sn3570
import found.Sl3585
import found.Sn3567
import found.Pnp3614
namespace Found.Sn3571
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Runs)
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
open Found.Sn3570 (decB)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)

/-- **no: for every seed list, every hard table makes the decider program output false (seedless count).** -/
theorem dec_noR (n k h E s0 L : Nat) (hkh : k + 1 = (h + 1) + (h + 1)) (hN0 : (allBits (n + 1)).length * 2 ^ k < (E + 1) ^ (h + 1))
    (l c M hh N : Nat) (hc : 1 <= c)
    (hcM : forall m, m < M -> (Found.Pnp3610.lwF l L m + 1) * Found.Pnp3610.lwF l L m + 1 < 2 ^ c)
    (hM : ((2 ^ L) ^ l + 1) * pow2 c <= pow2 M)
    (hb : 2 * (pow2 c * pow2 c * 2) * E ^ l <= (E + 1) ^ l) (d : List Bool)
    (hRl : (2 ^ L) ^ l <= 2 ^ N) (hl0 : 2 * (pow2 c * pow2 c * 2) + 1 <= 2 ^ l)
    (hd : d.length = n + 1) (hL0 : (2 * s0 + 1) * (n + 1 + s0) <= L) :
    forall g : Nat -> List (List Bool), (forall m, m < M -> forall z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m) ->
      forall f : List Bool -> Bool,
      (forall (C : List Found.Pnp2512.NG) (o : Nat), Found.Pnp2512.WFC (n + 1) 0 C -> o < n + 1 + C.length -> C.length <= 3 + k * L + 3 * (h + 1) * k ->
        Exists fun y => List.Mem y (allBits (n + 1)) /\ Found.Pnp679.rdW (Found.Pnp2512.runN y C) o ≠ f y) ->
      (forall V, Found.Pnp2603.GoodR (n + 1) L V -> Exists fun y => List.Mem y (allBits (n + 1)) /\ Found.Pnp2600.votes y V ≠ f y) ->
      forall (F : List Ins) (e : PE) (_ : CompRMD StIn6 F e stepH6) (F2 : List Ins) (e2 : PE) (_ : CompRMD (fun _ => True) F2 e2 h2) (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (_ : CompRMD PK FK eK hK) (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (_ : CompRMD PV FV eV hV) (FP : List Ins) (eP : PE) (_ : CompRMD InR FP eP hPf) (FF : List Ins) (eF : PE) (_ : CompRMD (Found.Sl3591.ScanIn d.length) FF eF (Found.Sl3557.hFs d)) (FO : List Ins) (eO : PE) (_ : CompRMD (Found.Sl3591.ScanIn d.length) FO eO (hOq d)) (mK mV m m2 mP mF mF2 LF S : Nat) (_ : PK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true)) (_ : PV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true)) (_ : pe eK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mK) (_ : pe eV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mV) (_ : hK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = List.replicate N false) (_ : hV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = v0F n L l M hh g d.length (pairsOf f [])) (_ : pe e (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m) (_ : pe e2 (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m2) (_ : 1 <= S) (_ : n <= S) (_ : L <= S) (_ : l <= S) (_ : hh <= S) (_ : d.length <= S) (_ : IcF L l M g <= S) (_ : (pairsOf f []).length + N <= S) (_ : pe eP (168 * (S * S) + 1) <= mP) (_ : bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length <= LF) (_ : pe eF (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= mF) (_ : pe eO (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= mF2),
      Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= decB n L l M c hh g f d F F2 FK FV FP FF FO mK mV m m2 mP mF mF2 N LF /\
      Runs (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) NN 0 (inpR (srcF d.length f))
        (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5) y /\ y 16 = [false] :=
  fun g hT => let hg := Found.Sn3567.out_no n k h E s0 L hkh hN0 l c M hh N hc hcM hM hb d hRl hl0 hd hL0 g hT
  fun f hno hno2 F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV FP eP cP FF eF cF FO eO cO mK mV m m2 mP mF mF2 LF S hPK hPV hmK hmV eK0 eV0 hm hm2 hS hn hL hl hhh hk hI hp hmP hLF hmF hmO => by
      have hg' : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length := fun m hm z hz => by
        rw [hT m hm z hz]; exact Nat.le_add_right _ _
      match Found.Sn3570.dec_runP n L l M c hh g f d hg' F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV FP eP cP FF eF cF FO eO cO mK mV m m2 mP mF mF2 N LF S hPK hPV hmK hmV eK0 eV0 hm hm2 hS hn hL hl hhh hk hI hp hmP hLF hmF hmO with
      | ⟨NN, y, hN', hR, hy⟩ => exact ⟨NN, y, hN', hR, by rw [hy]; exact hg f hno hno2⟩

end Found.Sn3571

#print axioms Found.Sn3571.dec_noR
