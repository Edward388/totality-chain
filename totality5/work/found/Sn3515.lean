/-
  T330 generated piece Sn3515 (gen_seedless.py from found/Nc3515, seedless count of Pnp3613/Pnp3614). found/Sn3515 -- H67 route (i), step 8f-4f: the decider's steps are linear in the table length.
  In dec_runX (Pnp3503) the table length was bounded by the same X as every other size, which only gives a polynomial
  in |T|. The table is scanned once per round and once in the head block, so with |T| <= Tb and every other size
  (log, rounds, call budgets, registers, state lengths) at most Y, the run takes at most dXY Tb Y steps (dec_runXY),
  and dXY Tb Y = Tb * aY Y + bY Y with aY, bY fixed polynomials in Y (dXY_lin). With Y polylogarithmic in |T| this
  is |T| times a polylogarithmic factor.
    * hBXY, cBXY, lBXY, dXY, aY, bY, hB_XY, cB_XY, lB_XY, dec_runXY, dXY_lin.
  CIC dependence: none.
-/
import found.Sn3503
import lib.Semi
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3515
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Runs)
open Found.Owf127 (maxR)
open Found.Pnp3352 (CompRMD)
open Found.Sn3424 (cB)
open Found.Pnp3366 (bodyB)
open Found.Sn3455 (srcF v0F LmF)
open Found.Sl3436 (StIn6 stepH6)
open Found.Sl3440 (h2)
open Found.Sn3415 (itG)
open Found.Pnp2290 (lgF)
open Found.Pnp59 (inpR)
open Found.Sn3484 (decProg zM)
open Found.Sn3497 (hB lB oB dec_run)
open Found.Sn3503 (cX t3 cAX bX oBX len_repl t3_X cAB_X bodyB_X callB_X oB_X)

def hBXY (T Y : Nat) : Nat := 10 * T + 3 + (Y + 1) * (5 * T + 12) + (10 * Y + 3 + (3 * Y + 1)) + cAX Y + cAX Y
def cBXY (T Y : Nat) : Nat := 10 * T + 3 + ((bX Y + 2) * T + 1) + ((t3 Y + 1 + Y) + cX Y + t3 Y + 1)
def lBXY (T Y : Nat) : Nat := Y * (cBXY T Y + 2) + 1
/-- the step bound with the table length Tb apart from the other sizes Y. -/
def dXY (T Y : Nat) : Nat := hBXY T Y + lBXY T Y + oBX Y
def aY (Y : Nat) : Nat := 10 + (Y + 1) * 5 + Y * (10 + (bX Y + 2))
def bY (Y : Nat) : Nat := 3 + (Y + 1) * 12 + (10 * Y + 3 + (3 * Y + 1)) + cAX Y + cAX Y +
  Y * (3 + 1 + ((t3 Y + 1 + Y) + cX Y + t3 Y + 1) + 2) + 1 + oBX Y

theorem lin_id (T Y A B C t O : Nat) :
    10 * T + 3 + (Y + 1) * (5 * T + 12) + (10 * Y + 3 + (3 * Y + 1)) + A + A +
      (Y * ((10 * T + 3 + ((B + 2) * T + 1) + ((t + 1 + Y) + C + t + 1)) + 2) + 1) + O =
    T * (10 + (Y + 1) * 5 + Y * (10 + (B + 2))) +
      (3 + (Y + 1) * 12 + (10 * Y + 3 + (3 * Y + 1)) + A + A + Y * (3 + 1 + ((t + 1 + Y) + C + t + 1) + 2) + 1 + O) := by
  lib_nat

/-- **the step bound is linear in the table length.** -/
theorem dXY_lin (T Y : Nat) : dXY T Y = T * aY Y + bY Y :=
  lin_id T Y (cAX Y) (bX Y) (cX Y) (t3 Y) (oBX Y)

theorem hB_XY (T : List Bool) (N : Nat) (v0 : List Bool) (mK mV : Nat) (FK FV : List Ins) (Tb Y : Nat)
    (hT : T.length <= Tb) (hlg : lgF T.length T.length <= Y) (hN : N <= Y) (hv : v0.length <= Y)
    (hmK : mK <= Y) (hmV : mV <= Y) (hFK : maxR FK + 17 <= Y) (hFV : maxR FV + 17 <= Y) :
    hB T N v0 mK mV FK FV <= hBXY Tb Y := by
  have hr : (List.replicate (lgF T.length T.length) true).length <= Y := (len_repl true _).symm ▸ hlg
  have hn : (List.replicate N false).length <= Y := (len_repl false N).symm ▸ hN
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hT) 3)
      (Nat.mul_le_mul (Nat.add_le_add_right hlg 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hT) 12)))
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hlg) 3)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hlg) 1)))
      (cAB_X _ _ mK FK Y hr hn hmK hFK)) (cAB_X _ _ mV FV Y hr hv hmV hFV)

theorem cB_XY (N La Lb : Nat) (F F2 : List Ins) (m L m2 Tb Y : Nat) (hN : N <= Tb) (hLa : La <= Y) (hLb : Lb <= Y)
    (hm : m <= Y) (hL : L <= Y) (hm2 : m2 <= Y) (hF : maxR F + 17 <= Y) (hF2 : maxR F2 + 17 <= Y) :
    cB N La Lb F F2 m L m2 <= cBXY Tb Y :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hN) 3)
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (bodyB_X L m L _ Y hL hm hL hF) 2) hN) 1))
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (t3_X La Y hLa) 1) hm2)
      (callB_X (La + 1) m2 _ Y (Nat.succ_le_succ hLa) hm2 hF2)) (t3_X Lb Y hLb)) 1)

theorem lB_XY (sL Lm N m m2 : Nat) (F F2 : List Ins) (Tb Y : Nat) (hs : sL <= Tb) (hLm : Lm <= Y) (hN : N <= Y)
    (hm : m <= Y) (hm2 : m2 <= Y) (hF : maxR F + 17 <= Y) (hF2 : maxR F2 + 17 <= Y) : lB sL Lm N m m2 F F2 <= lBXY Tb Y :=
  Nat.add_le_add_right (Nat.mul_le_mul hN (Nat.add_le_add_right (cB_XY sL Lm Lm F F2 m Lm m2 Tb Y hs hLm hLm hm hLm hm2 hF hF2) 2)) 1

/-- **the decider runs within dXY Tb Y steps.** -/
theorem dec_runXY (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (cK : CompRMD PK FK eK hK)
    (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (cV : CompRMD PV FV eV hV)
    (PO : List Bool -> Prop) (FO : List Ins) (eO : PE) (hO : List Bool -> List Bool) (cO : CompRMD PO FO eO hO)
    (mK mV m m2 mO N : Nat)
    (hPK : PK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true))
    (hPV : PV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true))
    (hmK : pe eK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true).length <= mK)
    (hmV : pe eV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true).length <= mV)
    (eK0 : hK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true) = List.replicate N false)
    (eV0 : hV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true) = v0F n Lq l M hh g k P0)
    (hm : pe e (LmF n Lq l M hh g k P0.length N + 1) <= m) (hm2 : pe e2 (LmF n Lq l M hh g k P0.length N + 1) <= m2)
    (hPO : PO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)))
    (hmO : pe eO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)).length <= mO)
    (Tb Y : Nat) (xT : (srcF k f).length <= Tb) (xlg : lgF (srcF k f).length (srcF k f).length <= Y) (xN : N <= Y)
    (xv0 : (v0F n Lq l M hh g k P0).length <= Y) (xLm : LmF n Lq l M hh g k P0.length N <= Y)
    (xm : m <= Y) (xm2 : m2 <= Y) (xmK : mK <= Y) (xmV : mV <= Y) (xmO : mO <= Y)
    (xF : maxR F + 17 <= Y) (xF2 : maxR F2 + 17 <= Y) (xFK : maxR FK + 17 <= Y) (xFV : maxR FV + 17 <= Y)
    (xFO : maxR FO + 17 <= Y) (xvN : (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)).length <= Y)
    (xo : (hO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))).length <= Y) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= dXY Tb Y /\
      Runs (decProg mK mV m m2 mO FK FV F F2 FO) NN 0 (inpR (srcF k f)) (zM mK mV m m2 mO FK FV F F2 FO + 5) y /\
      y 16 = revApp (hO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) [] :=
  match dec_run n Lq l M hh g f k P0 h0 F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV PO FO eO hO cO mK mV m m2 mO N
    hPK hPV hmK hmV eK0 eV0 hm hm2 hPO hmO with
  | ⟨NN, y, hNN, hR, h16⟩ =>
    ⟨NN, y, Nat.le_trans hNN (Nat.add_le_add (Nat.add_le_add
      (hB_XY _ N _ mK mV FK FV Tb Y xT xlg xN xv0 xmK xmV xFK xFV)
      (lB_XY _ _ N m m2 F F2 Tb Y xT xLm xN xm xm2 xF xF2))
      (oB_X _ hO mO FO Y xvN xo xmO xFO)), hR, h16⟩

end Found.Sn3515

#print axioms Found.Sn3515.lin_id
#print axioms Found.Sn3515.dXY_lin
#print axioms Found.Sn3515.hB_XY
#print axioms Found.Sn3515.cB_XY
#print axioms Found.Sn3515.lB_XY
#print axioms Found.Sn3515.dec_runXY
