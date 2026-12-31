/-
  T330 piece 3628. found/Pnp3628 -- H67 route (i), step 8f-8h (path P6, wrapping): the yes run of the budget-free
  decider.
  With the call budgets set to the exact values the run theorem asks for (pe of the relevant lengths), the yes run of
  the seedless decider (Sn3575.dec_linYes) is a run of the one budget-free program D0 = decProgH 0 ... 0 (Pnp3626) to
  its end, inside the program (Pnp3589.decH_inside), within T aD Y + bD Y steps, with output [true] (yes_fix).
  The remaining hypotheses are bounds by Y on those exact budgets.
    * sn_nc, zh_nc, yes_fix.
  CIC dependence: none.
-/
import found.Pnp3627
import found.Sn3575
import found.Pnp3589
namespace Found.Pnp3628
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)
open Found.Owf127 (maxR)
open Found.Pnp3352 (CompRMD)
open Found.Pnp2367 (closedB)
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

/-- the seedless decider and its clock-free copy are the same program. -/
theorem sn_nc (mK mV m m2 mP mF mF2 : Nat) (FK FV F F2 FP FF FO : List Ins) :
    decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO = Found.Nc3553.decProgH 0 0 0 0 0 0 0 FK FV F F2 FP FF FO := rfl

theorem zh_nc (mK mV m m2 mP mF mF2 : Nat) (FK FV F F2 FP FF FO : List Ins) :
    zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO = Found.Nc3553.zH 0 0 0 0 0 0 0 FK FV F F2 FP FF FO := rfl

/-- **the yes run of the budget-free decider.** -/
theorem yes_fix (n L l M c hh s0 : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (hd : d.length = n + 1)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (cK : CompRMD PK FK eK hK)
    (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (cV : CompRMD PV FV eV hV)
    (FP : List Ins) (eP : PE) (cP : CompRMD InR FP eP hPf)
    (FF : List Ins) (eF : PE) (cF : CompRMD (Found.Sl3591.ScanIn d.length) FF eF (Found.Sl3557.hFs d))
    (FO : List Ins) (eO : PE) (cO : CompRMD (Found.Sl3591.ScanIn d.length) FO eO (hOq d))
    (clK : closedB FK.length FK = true) (clV : closedB FV.length FV = true) (cl1 : closedB F.length F = true)
    (cl2 : closedB F2.length F2 = true) (clP : closedB FP.length FP = true) (clF : closedB FF.length FF = true)
    (clO : closedB FO.length FO = true)
    (N S : Nat)
    (hPK : PK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true))
    (hPV : PV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true))
    (eK0 : hK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = List.replicate N false)
    (eV0 : hV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = v0F n L l M hh g d.length (pairsOf f []))
    (hS : 1 <= S) (hn : n <= S) (hL : L <= S) (hl : l <= S) (hhh : hh <= S) (hk : d.length <= S)
    (hI : IcF L l M g <= S) (hp : (pairsOf f []).length + N <= S)
    (hL0 : (2 * s0 + 1) * (n + 1 + s0) <= L)
    (V : Prod (List Found.Pnp2512.NG) Nat) (hV0 : Found.Pnp2603.GoodR (n + 1) s0 V)
    (hf : forall y : List Bool, y.length = n + 1 -> Found.Pnp2600.votes y V = f y)
    (Tb Y : Nat) (hT : (srcF d.length f).length <= Tb) (hlg : lgF (srcF d.length f).length (srcF d.length f).length <= Y)
    (hY : 168 * (S * S) <= Y) (hNY : N <= Y) (h1 : 1 <= Y)
    (hmKY : pe eK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= Y)
    (hmVY : pe eV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= Y)
    (hmY : pe e (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= Y)
    (hm2Y : pe e2 (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= Y)
    (hmPY : pe eP (168 * (S * S) + 1) <= Y)
    (hLFY : bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length <= Y)
    (hmFY : pe eF (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= Y)
    (hmF2Y : pe eO (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= Y)
    (hRF : maxR F + 17 <= Y) (hRF2 : maxR F2 + 17 <= Y) (hRFK : maxR FK + 17 <= Y) (hRFV : maxR FV + 17 <= Y)
    (hRFP : maxR FP + 17 <= Y) (hRFF : maxR FF + 17 <= Y) (hRFO : maxR FO + 17 <= Y) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= Tb * aD Y + bD Y /\
      Runs (decProgH 0 0 0 0 0 0 0 FK FV F F2 FP FF FO) NN 0 (inpR (srcF d.length f))
        (decProgH 0 0 0 0 0 0 0 FK FV F F2 FP FF FO).length y /\
      Inside (decProgH 0 0 0 0 0 0 0 FK FV F F2 FP FF FO) NN (Found.Pnp20.Cfg.mk 0 (inpR (srcF d.length f))) /\
      y 16 = [true] :=
  match Found.Sn3575.dec_linYes n L l M c hh s0 g f d hd hg F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV FP eP cP FF eF cF
      FO eO cO _ _ _ _ _ _ _ N _ S hPK hPV (Nat.le_refl _) (Nat.le_refl _) eK0 eV0 (Nat.le_refl _) (Nat.le_refl _)
      hS hn hL hl hhh hk hI hp (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hL0 V hV0 hf Tb Y hT hlg hY hNY h1
      hmKY hmVY hmY hm2Y hmPY hmFY hLFY hmF2Y hRF hRF2 hRFK hRFV hRFP hRFF hRFO with
  | ⟨NN, y, hN, hR, hy⟩ =>
    have hR2 : Runs (Found.Nc3553.decProgH 0 0 0 0 0 0 0 FK FV F F2 FP FF FO) NN 0 (inpR (srcF d.length f))
        (Found.Nc3553.zH 0 0 0 0 0 0 0 FK FV F F2 FP FF FO + 5) y := by
      rw [← sn_nc 0 0 0 0 0 0 0, ← zh_nc 0 0 0 0 0 0 0]
      exact hR
    match Found.Pnp3589.decH_inside 0 0 0 0 0 0 0 FK FV F F2 FP FF FO clK clV cl1 cl2 clP clF clO NN _ y hR2 with
    | ⟨N', hN', hR', hI'⟩ => by
      rw [← sn_nc 0 0 0 0 0 0 0] at hR' hI'
      exact ⟨N', y, Nat.le_trans hN' hN, hR', hI', hy⟩

end Found.Pnp3628

#print axioms Found.Pnp3628.sn_nc
#print axioms Found.Pnp3628.zh_nc
#print axioms Found.Pnp3628.yes_fix
