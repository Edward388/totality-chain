/-
  T330 generated piece Sn3503 (gen_seedless.py from found/Nc3503, seedless count of Pnp3613/Pnp3614). found/Sn3503 -- H67 route (i), step 8f-4d: one polynomial bound on the decider's steps.
  The three step bounds of dec_run (Pnp3497: hB head, lB loop, oB output) are sums and products of the table length,
  the number of rounds, the call budgets m, the maximal registers of the called programs and the lengths of the values
  passed. When every one of them is at most X, each bound is at most a fixed polynomial in X: callB (Owf181.callB_le)
  at most cX X, one call at most cAX X, the round body at most bX X, one round at most cBX X, so the whole run takes at
  most dX X = hBX X + lBX X + oBX X steps (dec_runX).
    * len_repl, cX, t3, cAX, bX, cBX, hBX, lBX, oBX, dX, callB_X, cAB_X, bodyB_X, cB_X, hB_X, lB_X, oB_X, dec_runX.
  CIC dependence: none.
-/
import found.Sn3497
import found.Pnp3366
import found.Owf181
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3503
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Runs)
open Found.Owf127 (maxR)
open Found.Owf170 (callB)
open Found.Pnp3352 (CompRMD)
open Found.Sn3424 (cB)
open Found.Pnp3366 (bodyB t3_mono)
open Found.Sn3455 (srcF v0F LmF)
open Found.Sl3436 (StIn6 stepH6)
open Found.Sl3440 (h2)
open Found.Sn3415 (itG)
open Found.Pnp2290 (lgF)
open Found.Pnp59 (inpR)
open Found.Sn3476 (cAB)
open Found.Sn3484 (decProg zM)
open Found.Sn3497 (hB lB oB dec_run)

theorem len_repl {A : Type} (b : A) : forall n : Nat, (List.replicate n b).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_repl b n)

def cX (X : Nat) : Nat := 8 * X + 4 + ((X + 1) + 3 * X + 3) * (X + 1)
def t3 (X : Nat) : Nat := (3 * X + 1) + (3 * X + 1)
def cAX (X : Nat) : Nat := (t3 X + 1 + X) + cX X + t3 X + 1
def bX (X : Nat) : Nat := (t3 X + 1 + X) + cX X + t3 X
def cBX (X : Nat) : Nat := 10 * X + 3 + ((bX X + 2) * X + 1) + ((t3 X + 1 + X) + cX X + t3 X + 1)
def hBX (X : Nat) : Nat := 10 * X + 3 + (X + 1) * (5 * X + 12) + (10 * X + 3 + (3 * X + 1)) + cAX X + cAX X
def lBX (X : Nat) : Nat := X * (cBX X + 2) + 1
def oBX (X : Nat) : Nat := cAX X + (3 * X + 1)
/-- the step bound of the whole decider in one size parameter. -/
def dX (X : Nat) : Nat := hBX X + lBX X + oBX X

theorem callB_X (Y m K X : Nat) (hY : Y <= X + 1) (hm : m <= X) (hK : K <= X) : callB Y m K <= cX X :=
  Found.Owf181.callB_le Y m K X (X + 1) hY hm hK

theorem t3_X (a X : Nat) (h : a <= X) : (3 * a + 1) + (3 * a + 1) <= t3 X := t3_mono a X h

theorem cAB_X (v w : List Bool) (m : Nat) (F : List Ins) (X : Nat) (hv : v.length <= X) (hw : w.length <= X)
    (hm : m <= X) (hF : maxR F + 17 <= X) : cAB v w m F <= cAX X :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (t3_X _ X hv) 1) hm)
    (callB_X _ m _ X (Nat.succ_le_succ hv) hm hF)) (t3_X _ X hw)) 1

theorem bodyB_X (L m H K X : Nat) (hL : L <= X) (hm : m <= X) (hH : H <= X) (hK : K <= X) : bodyB L m H K <= bX X :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (t3_X L X hL) 1) hm)
    (callB_X (L + 1) m K X (Nat.succ_le_succ hL) hm hK)) (t3_X H X hH)

theorem cB_X (N La Lb : Nat) (F F2 : List Ins) (m L m2 X : Nat) (hN : N <= X) (hLa : La <= X) (hLb : Lb <= X)
    (hm : m <= X) (hL : L <= X) (hm2 : m2 <= X) (hF : maxR F + 17 <= X) (hF2 : maxR F2 + 17 <= X) :
    cB N La Lb F F2 m L m2 <= cBX X :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hN) 3)
      (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (bodyB_X L m L _ X hL hm hL hF) 2) hN) 1))
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (t3_X La X hLa) 1) hm2)
      (callB_X (La + 1) m2 _ X (Nat.succ_le_succ hLa) hm2 hF2)) (t3_X Lb X hLb)) 1)

theorem hB_X (T : List Bool) (N : Nat) (v0 : List Bool) (mK mV : Nat) (FK FV : List Ins) (X : Nat)
    (hT : T.length <= X) (hlg : lgF T.length T.length <= X) (hN : N <= X) (hv : v0.length <= X)
    (hmK : mK <= X) (hmV : mV <= X) (hFK : maxR FK + 17 <= X) (hFV : maxR FV + 17 <= X) :
    hB T N v0 mK mV FK FV <= hBX X := by
  have hr : (List.replicate (lgF T.length T.length) true).length <= X := (len_repl true _).symm ▸ hlg
  have hn : (List.replicate N false).length <= X := (len_repl false N).symm ▸ hN
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hT) 3)
      (Nat.mul_le_mul (Nat.add_le_add_right hlg 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hT) 12)))
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hlg) 3)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hlg) 1)))
      (cAB_X _ _ mK FK X hr hn hmK hFK)) (cAB_X _ _ mV FV X hr hv hmV hFV)

theorem lB_X (sL Lm N m m2 : Nat) (F F2 : List Ins) (X : Nat) (hs : sL <= X) (hLm : Lm <= X) (hN : N <= X)
    (hm : m <= X) (hm2 : m2 <= X) (hF : maxR F + 17 <= X) (hF2 : maxR F2 + 17 <= X) : lB sL Lm N m m2 F F2 <= lBX X :=
  Nat.add_le_add_right (Nat.mul_le_mul hN (Nat.add_le_add_right (cB_X sL Lm Lm F F2 m Lm m2 X hs hLm hLm hm hLm hm2 hF hF2) 2)) 1

theorem oB_X (v : List Bool) (hO : List Bool -> List Bool) (m : Nat) (FO : List Ins) (X : Nat) (hv : v.length <= X)
    (hw : (hO (false :: v)).length <= X) (hm : m <= X) (hF : maxR FO + 17 <= X) : oB v hO m FO <= oBX X :=
  Nat.add_le_add (cAB_X v (hO (false :: v)) m FO X hv hw hm hF)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hw) 1)

/-- **the whole decider runs within dX X steps.** -/
theorem dec_runX (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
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
    (X : Nat) (xT : (srcF k f).length <= X) (xlg : lgF (srcF k f).length (srcF k f).length <= X) (xN : N <= X)
    (xv0 : (v0F n Lq l M hh g k P0).length <= X) (xLm : LmF n Lq l M hh g k P0.length N <= X)
    (xm : m <= X) (xm2 : m2 <= X) (xmK : mK <= X) (xmV : mV <= X) (xmO : mO <= X)
    (xF : maxR F + 17 <= X) (xF2 : maxR F2 + 17 <= X) (xFK : maxR FK + 17 <= X) (xFV : maxR FV + 17 <= X)
    (xFO : maxR FO + 17 <= X) (xvN : (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)).length <= X)
    (xo : (hO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))).length <= X) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= dX X /\
      Runs (decProg mK mV m m2 mO FK FV F F2 FO) NN 0 (inpR (srcF k f)) (zM mK mV m m2 mO FK FV F F2 FO + 5) y /\
      y 16 = revApp (hO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) [] :=
  match dec_run n Lq l M hh g f k P0 h0 F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV PO FO eO hO cO mK mV m m2 mO N
    hPK hPV hmK hmV eK0 eV0 hm hm2 hPO hmO with
  | ⟨NN, y, hNN, hR, h16⟩ =>
    ⟨NN, y, Nat.le_trans hNN (Nat.add_le_add (Nat.add_le_add
      (hB_X _ N _ mK mV FK FV X xT xlg xN xv0 xmK xmV xFK xFV)
      (lB_X _ _ N m m2 F F2 X xT xLm xN xm xm2 xF xF2))
      (oB_X _ hO mO FO X xvN xo xmO xFO)), hR, h16⟩

end Found.Sn3503

#print axioms Found.Sn3503.len_repl
#print axioms Found.Sn3503.callB_X
#print axioms Found.Sn3503.t3_X
#print axioms Found.Sn3503.cAB_X
#print axioms Found.Sn3503.bodyB_X
#print axioms Found.Sn3503.cB_X
#print axioms Found.Sn3503.hB_X
#print axioms Found.Sn3503.lB_X
#print axioms Found.Sn3503.oB_X
#print axioms Found.Sn3503.dec_runX
