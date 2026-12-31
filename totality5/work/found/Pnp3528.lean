/-
  T330 piece 3528. found/Pnp3528 -- H67 route (i), step 8f-4k: the call budgets set to their natural values.
  In dec_runS (Pnp3526) the budgets m, m2, mK, mV, mO are free numbers with lower bounds. Taking them equal to the
  polynomial bounds they must meet, m = pe e (LmF + 1), m2 = pe e2 (LmF + 1), mK = pe eK (k + 1), mV = pe eV (k + 1)
  and mO = pe eO (|itG N v0| + 1), their lower bounds hold by definition (the mark input has length k + 1: lg_src,
  rep_len) and their upper bounds by Y follow from pe e (168 S^2 + 1) <= Y and the like (pe_mono, len_loop_sq)
  (dec_runB). The remaining sizes are the register counts of the five programs and the output length.
    * rep_len, mk_len, dec_runB.
  CIC dependence: none.
-/
import found.Pnp3526
import found.Pnp2849
namespace Found.Pnp3528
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

theorem rep_len {a : Type} (x : a) : forall n, (List.replicate n x).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (rep_len x n)

theorem mk_len (k : Nat) (f : List Bool -> Bool) :
    (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true).length = k + 1 :=
  congrArg Nat.succ ((rep_len true _).trans (Found.Pnp3517.lg_src k f))

/-- **the decider bound with the call budgets set to their natural values.** -/
theorem dec_runB (n Lq l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (cK : CompRMD PK FK eK hK)
    (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (cV : CompRMD PV FV eV hV)
    (PO : List Bool -> Prop) (FO : List Ins) (eO : PE) (hO : List Bool -> List Bool) (cO : CompRMD PO FO eO hO)
    (N : Nat)
    (hPK : PK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true))
    (hPV : PV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true))
    (eK0 : hK (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true) = List.replicate N false)
    (eV0 : hV (false :: List.replicate (lgF (srcF k f).length (srcF k f).length) true) = v0F n Lq l M hh g k P0)
    (hPO : PO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)))
    (Y : Nat) (xk : k <= Y) (xN : N <= Y)
    (S : Nat) (hS : 1 <= S) (sn : n <= S) (sL : Lq <= S) (sl : l <= S) (sh : hh <= S) (sk : k <= S)
    (sI : IcF Lq l M g <= S) (sp : P0.length + N <= S) (hY : 168 * (S * S) <= Y)
    (ye : pe e (168 * (S * S) + 1) <= Y) (ye2 : pe e2 (168 * (S * S) + 1) <= Y)
    (yeO : pe eO (168 * (S * S) + 1) <= Y) (yeK : pe eK (k + 1) <= Y) (yeV : pe eV (k + 1) <= Y)
    (xF : maxR F + 17 <= Y) (xF2 : maxR F2 + 17 <= Y) (xFK : maxR FK + 17 <= Y) (xFV : maxR FV + 17 <= Y)
    (xFO : maxR FO + 17 <= Y)
    (xo : (hO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))).length <= Y) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= 2 ^ k * aY Y + bY Y /\
      Runs (decProg (pe eK (k + 1)) (pe eV (k + 1)) (pe e (LmF n Lq l M hh g k P0.length N + 1))
        (pe e2 (LmF n Lq l M hh g k P0.length N + 1))
        (pe eO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)).length) FK FV F F2 FO) NN 0
        (inpR (srcF k f))
        (zM (pe eK (k + 1)) (pe eV (k + 1)) (pe e (LmF n Lq l M hh g k P0.length N + 1))
          (pe e2 (LmF n Lq l M hh g k P0.length N + 1))
          (pe eO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)).length) FK FV F F2 FO + 5) y /\
      y 16 = revApp (hO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0))) [] :=
  match Found.Pnp3524.len_loop_sq n Lq l M hh g f k P0 h0 N S hS sn sL sl sh sk sI sp with
  | ⟨b1, _, b3⟩ =>
    Found.Pnp3526.dec_runS n Lq l M hh g f k P0 h0 F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV PO FO eO hO cO
      (pe eK (k + 1)) (pe eV (k + 1)) (pe e (LmF n Lq l M hh g k P0.length N + 1))
      (pe e2 (LmF n Lq l M hh g k P0.length N + 1))
      (pe eO (false :: itG stepH6 h2 (srcF k f) N (v0F n Lq l M hh g k P0)).length) N hPK hPV
      (Nat.le_of_eq (congrArg (pe eK) (mk_len k f))) (Nat.le_of_eq (congrArg (pe eV) (mk_len k f))) eK0 eV0
      (Nat.le_refl _) (Nat.le_refl _) hPO (Nat.le_refl _) Y xk xN S hS sn sL sl sh sk sI sp hY
      (Nat.le_trans (Found.Pnp2849.pe_mono _ _ (Nat.succ_le_succ b1) e) ye)
      (Nat.le_trans (Found.Pnp2849.pe_mono _ _ (Nat.succ_le_succ b1) e2) ye2)
      yeK yeV
      (Nat.le_trans (Found.Pnp2849.pe_mono _ _ (Nat.succ_le_succ b3) eO) yeO)
      xF xF2 xFK xFV xFO xo

end Found.Pnp3528

#print axioms Found.Pnp3528.rep_len
#print axioms Found.Pnp3528.mk_len
#print axioms Found.Pnp3528.dec_runB
