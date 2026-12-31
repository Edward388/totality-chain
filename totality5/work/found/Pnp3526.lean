/-
  T330 piece 3526. found/Pnp3526 -- H67 route (i), step 8f-4j: the decider bound with the loop states discharged.
  In dec_runK (Pnp3517) the hypotheses on the start state, the state bound LmF and the final state (xv0, xLm, xvN) all
  follow from len_loop_sq (Pnp3524) once 168 S^2 <= Y for a common bound S >= 1 of the parameters n, Lq, l, hh, k,
  the number of seed items IcF and P0.length + N (dec_runS). The remaining sizes are the program constants and the
  call budgets.
    * dec_runS.
  CIC dependence: none.
-/
import found.Pnp3517
import found.Pnp3524
namespace Found.Pnp3526
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Runs)
open Found.Owf127 (maxR)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3455 (srcF v0F LmF IcF)
open Found.Pnp3436 (StIn6 stepH6)
open Found.Pnp3440 (h2)
open Found.Pnp3415 (itG)
open Found.Pnp2290 (lgF)
open Found.Pnp59 (inpR)
open Found.Pnp3484 (decProg zM)
open Found.Pnp3515 (aY bY)

/-- **the decider bound with the loop state sizes discharged by one quadratic bound.** -/
theorem dec_runS (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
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
    (Y : Nat) (xk : k <= Y) (xN : N <= Y)
    (S : Nat) (hS : 1 <= S) (sn : n <= S) (sL : Lq <= S) (sl : l <= S) (sh : hh <= S) (sk : k <= S)
    (sI : IcF Lq l M g <= S) (sp : P0.length + N <= S) (hY : 168 * (S * S) <= Y)
    (xm : m <= Y) (xm2 : m2 <= Y) (xmK : mK <= Y) (xmV : mV <= Y) (xmO : mO <= Y)
    (xF : maxR F + 17 <= Y) (xF2 : maxR F2 + 17 <= Y) (xFK : maxR FK + 17 <= Y) (xFV : maxR FV + 17 <= Y)
    (xFO : maxR FO + 17 <= Y)
    (xo : (hO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))).length <= Y) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= 2 ^ k * aY Y + bY Y /\
      Runs (decProg mK mV m m2 mO FK FV F F2 FO) NN 0 (inpR (srcF k f)) (zM mK mV m m2 mO FK FV F F2 FO + 5) y /\
      y 16 = revApp (hO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) [] :=
  match Found.Pnp3524.len_loop_sq n Lq l M hh g f k P0 h0 N S hS sn sL sl sh sk sI sp with
  | ⟨b1, b2, b3⟩ =>
    Found.Pnp3517.dec_runK n Lq l M hh g f k P0 h0 F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV PO FO eO hO cO
      mK mV m m2 mO N hPK hPV hmK hmV eK0 eV0 hm hm2 hPO hmO Y xk xN (Nat.le_trans b2 hY) (Nat.le_trans b1 hY)
      xm xm2 xmK xmV xmO xF xF2 xFK xFV xFO (Nat.le_trans b3 hY) xo

end Found.Pnp3526

#print axioms Found.Pnp3526.dec_runS
