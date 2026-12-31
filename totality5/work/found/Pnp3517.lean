/-
  T330 piece 3517. found/Pnp3517 -- H67 route (i), step 8f-4g: the decider on a table of 2^k entries.
  The table srcF k f has 2^k entries (len_src) and its logarithm lgF is exactly k (lg_src). So in dec_runXY (Pnp3515)
  the table bound is Tb = 2^k and the log condition is k <= Y: the decider takes at most 2^k * aY Y + bY Y steps
  when every other size is at most Y (dec_runK).
    * len_src, lg_src, dec_runK.
  CIC dependence: none.
-/
import found.Pnp3515
import found.Pnp3463
import found.Pnp2266
import found.Pnp2549
namespace Found.Pnp3517
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Runs)
open Found.Owf127 (maxR)
open Found.Pnp3352 (CompRMD)
open Found.Pnp3455 (srcF v0F LmF)
open Found.Pnp3436 (StIn6 stepH6)
open Found.Pnp3440 (h2)
open Found.Pnp3415 (itG)
open Found.Pnp2290 (lgF)
open Found.Pnp59 (inpR)
open Found.Pnp3484 (decProg zM)
open Found.Pnp3515 (aY bY dXY dXY_lin dec_runXY)

theorem len_src (k : Nat) (f : List Bool -> Bool) : (srcF k f).length = 2 ^ k :=
  (Found.Pnp2694.len_map' f (Found.Pnp8.allBits k)).trans
    ((Found.Pnp9.length_allBits k).trans (Found.Pnp2266.pow2_two k))

theorem lg_src (k : Nat) (f : List Bool -> Bool) : lgF (srcF k f).length (srcF k f).length = k := by
  rw [len_src]
  exact Found.Pnp3463.lgF_pow k (2 ^ k) (Nat.le_of_lt (Found.Pnp2549.lt_pow2 k))

/-- **the decider on a table of 2^k entries runs within 2^k * aY Y + bY Y steps.** -/
theorem dec_runK (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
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
    (xv0 : (v0F n Lq l M hh g k P0).length <= Y) (xLm : LmF n Lq l M hh g k P0.length N <= Y)
    (xm : m <= Y) (xm2 : m2 <= Y) (xmK : mK <= Y) (xmV : mV <= Y) (xmO : mO <= Y)
    (xF : maxR F + 17 <= Y) (xF2 : maxR F2 + 17 <= Y) (xFK : maxR FK + 17 <= Y) (xFV : maxR FV + 17 <= Y)
    (xFO : maxR FO + 17 <= Y) (xvN : (itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)).length <= Y)
    (xo : (hO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))).length <= Y) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= 2 ^ k * aY Y + bY Y /\
      Runs (decProg mK mV m m2 mO FK FV F F2 FO) NN 0 (inpR (srcF k f)) (zM mK mV m m2 mO FK FV F F2 FO + 5) y /\
      y 16 = revApp (hO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) [] :=
  match dec_runXY n Lq l M hh g f k P0 h0 F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV PO FO eO hO cO mK mV m m2 mO N hPK hPV hmK hmV eK0 eV0 hm hm2 hPO hmO (2 ^ k) Y (Nat.le_of_eq (len_src k f)) (Nat.le_trans (Nat.le_of_eq (lg_src k f)) xk) xN xv0 xLm
    xm xm2 xmK xmV xmO xF xF2 xFK xFV xFO xvN xo with
  | ⟨NN, y, hNN, hR, h16⟩ => ⟨NN, y, Nat.le_trans hNN (Nat.le_of_eq (dXY_lin (2 ^ k) Y)), hR, h16⟩

end Found.Pnp3517

#print axioms Found.Pnp3517.len_src
#print axioms Found.Pnp3517.lg_src
#print axioms Found.Pnp3517.dec_runK
