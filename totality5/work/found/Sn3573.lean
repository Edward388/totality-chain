/-
  T330 generated piece Sn3573 (gen_seedless.py from found/Nc3573, seedless count of Pnp3613/Pnp3614). found/Sn3573 -- H67 route (i), step 8f-5d-2: the step bound of the decider run is linear in the table.
  If the table bits have length at most Tb and every other size of the run (log length, round count, budgets, state
  lengths, register counts of the programs plus 17) is at most Y, then the step bound decB of Pnp3570 is at most
  decXY Tb Y (decB_le). The four parts are bounded by hB_XY, lB_XY, cB_XY of Pnp3515 and the prep call by cPB_X.
    * cPY, cPB_X, decXY, decB_le.
  CIC dependence: none.
-/
import found.Sn3572
import found.Sn3515
import found.Sl3585
import found.Sn3554
import found.Sn3569
import found.Pnp3614
namespace Found.Sn3573
set_option autoImplicit false
open Found.Pnp20 (Ins)
open Found.Owf127 (maxR)
open Found.Sn3424 (cB)
open Found.Sn3455 (srcF v0F LmF)
open Found.Sl3436 (stepH6)
open Found.Sl3440 (h2)
open Found.Sn3415 (itG)
open Found.Pnp3366 (foldS)
open Found.Pnp2290 (lgF)
open Found.Sn3497 (hB lB)
open Found.Sn3503 (cX t3 t3_X callB_X)
open Found.Sn3515 (hBXY cBXY lBXY hB_XY cB_XY lB_XY)
open Found.Pnp2673 (pairsOf)
open Found.Sl3562 (hPf)
open Found.Sn3565 (hOq)
open Found.Sl3564 (bS)
open Found.Sn3568 (uN QN)
open Found.Sn3570 (decB)

/-- the bound for the prep call. -/
def cPY (Y : Nat) : Nat := t3 Y + 1 + Y + cX Y + t3 Y + 1

theorem cPB_X (v w : List Bool) (mP : Nat) (FP : List Ins) (Y : Nat) (hv : v.length <= Y) (hw : w.length <= Y)
    (hm : mP <= Y) (hF : maxR FP + 17 <= Y) : Found.Sn3554.cPB v w mP FP <= cPY Y :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (t3_X v.length Y hv) 1) hm)
    (callB_X (false :: v).length mP (maxR FP + 17) Y (Nat.succ_le_succ hv) hm hF)) (t3_X w.length Y hw)) 1

/-- the step bound of the decider run in Tb and Y. -/
def decXY (Tb Y : Nat) : Nat :=
  hBXY Tb Y + lBXY Tb Y + cPY Y + (1 + 1 + (1 * (cBXY Tb Y + 2) + 1) + (3 * 1 + 1))

/-- **the step bound of the decider run is at most decXY Tb Y.** -/
theorem decB_le (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (F F2 FK FV FP FF FO : List Ins) (mK mV m m2 mP mF mF2 N LF Tb Y : Nat)
    (hT : (srcF d.length f).length <= Tb) (hlg : lgF (srcF d.length f).length (srcF d.length f).length <= Y)
    (hN : N <= Y) (hv0 : (v0F n L l M hh g d.length (pairsOf f [])).length <= Y)
    (hLm : LmF n L l M hh g d.length (pairsOf f []).length N <= Y)
    (hv : (itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f []))).length <= Y)
    (hw : (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))).length <= Y)
    (hBS : bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length <= Y)
    (hmK : mK <= Y) (hmV : mV <= Y) (hm : m <= Y) (hm2 : m2 <= Y) (hmP : mP <= Y) (hmF : mF <= Y) (hLF : LF <= Y)
    (hmF2 : mF2 <= Y) (h1 : 1 <= Y)
    (hF : maxR F + 17 <= Y) (hF2 : maxR F2 + 17 <= Y) (hFK : maxR FK + 17 <= Y) (hFV : maxR FV + 17 <= Y)
    (hFP : maxR FP + 17 <= Y) (hFF : maxR FF + 17 <= Y) (hFO : maxR FO + 17 <= Y) :
    decB n L l M c hh g f d F F2 FK FV FP FF FO mK mV m m2 mP mF mF2 N LF <= decXY Tb Y :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (hB_XY (srcF d.length f) N _ mK mV FK FV Tb Y hT hlg hN hv0 hmK hmV hFK hFV)
    (lB_XY (srcF d.length f).length _ N m m2 F F2 Tb Y hT hLm hN hm hm2 hF hF2))
    (cPB_X _ _ mP FP Y hv hw hmP hFP))
    (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 1 (Nat.add_le_add_right
      (cB_XY (srcF d.length f).length _ 1 FF FO mF LF mF2 Tb Y hT hBS h1 hmF hLF hmF2 hFF hFO) 2)) 1) _)
      (Nat.le_of_eq (congrArg (fun x => 3 * x + 1) (Found.Sn3569.hOq_len d _))))

end Found.Sn3573

#print axioms Found.Sn3573.cPB_X
#print axioms Found.Sn3573.decB_le
