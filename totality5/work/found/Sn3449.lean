/-
  T330 generated piece Sn3449 (gen_seedless.py from found/Nc3449, seedless count of Pnp3613/Pnp3614). found/Sn3449 -- H67 route (i), near-linear decider, step (c4g-14c-8c): the round hypotheses of the
  phase loop.
  Starting from the count |it| + 1, every round state is stT (|it| + 1) [] (zs k) (cSP (Pseq j)) it (enc [] [])
  (round_stateE). The fold of the steps keeps any invariant kept by one step (fold_Q). The state length bound LS6B
  only depends on the lengths (LSn, LSn_mono), so with the context bound of Pnp3447 one bound LmaxF covers all rounds
  j <= N (len_round). Hence, for j < N: GoodF of the round program (hall_good), the fold result (hLa_round) and the
  next round state (hLb_round) are within LmaxF, and the clock of the update fits (hm2_round). These are the
  hypotheses hall, hLa, hLb of the phase loop loop_boundB (Pnp3444).
    * round_stateE, fold_Q, LSn, LSn_mono, LmaxF, len_round, hall_good, hLa_round, hLb_round, hm2_round.
  CIC dependence: none.
-/
import found.Sn3447
import found.Sl3446
import found.Pnp2849
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3449
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp3 (PE pe)
open Found.Pnp614 (cList)
open Found.Pnp8 (allBits)
open Found.Pnp3112 (seedL)
open Found.Pnp3379 (cSP)
open Found.Pnp3614 (itemM)
open Found.Pnp3366 (GoodF foldS)
open Found.Sl3389 (good_inv)
open Found.Sn3415 (itG)
open Found.Sl3436 (stT stepH6 StIn6)
open Found.Sl3440 (h2 it_len len_zs)
open Found.Sn3442 (bpt Pseq round_step)
open Found.Sl3446 (QS6B LS6B len_QS6B step_QS6B)
open Found.Sn3447 (cspL cSP_Pseq)
open Found.Pnp625 (zs)

/-- **every round state from the count |it| + 1.** -/
theorem round_stateE (n L l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
    (P0 : List (Prod (List Bool) Bool)) : forall j : Nat,
    itG stepH6 h2 ((allBits k).map f) j (stT ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) [] (zs k)
      (cSP n L l hh P0) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] [])) =
    stT ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) [] (zs k)
      (cSP n L l hh (Pseq n L l M hh g f k P0 j)) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] [])
  | 0 => rfl
  | j + 1 => by
    show h2 (false :: foldS stepH6 (itG stepH6 h2 ((allBits k).map f) j _) ((allBits k).map f)) = _
    rw [round_stateE n L l M hh g f k P0 j]
    exact round_step n L l M hh g f k (Pseq n L l M hh g f k P0 j) _ (Nat.succ_le_succ (it_len _ M))

/-- the fold keeps an invariant kept by one step. -/
theorem fold_Q (Q : List Bool -> Prop) (h : List Bool -> List Bool) (hq : forall v b, Q v -> Q (h (b :: v))) :
    forall (l : List Bool) (v : List Bool), Q v -> Q (foldS h v l)
  | [], _, hv => hv
  | b :: l, v, hv => fold_Q Q h hq l (h (b :: v)) (hq v b hv)

/-- the state length bound from the lengths. -/
def LSn (Cn I Bc k : Nat) : Nat :=
  Bc + Bc + 2 + (k + k + 2 + (k + k + 2 + (Cn + Cn + 2 + (I + I + 2 + (1 + 1 + 2 + 0)))))

theorem LSn_mono (Cn Cn' I Bc k : Nat) (h : Cn <= Cn') : LSn Cn I Bc k <= LSn Cn' I Bc k :=
  Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_right (Found.Owf440.two Cn Cn' h) _) _) _) _

/-- the state bound of all rounds up to N. -/
def LmaxF (n L l hh k I P0n N : Nat) : Nat :=
  LSn (cspL n L l hh (P0n + N) ((P0n + N) * (4 * k + 8))) I (I + 1) k

section
variable (n L l M hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (k : Nat)
  (P0 : List (Prod (List Bool) Bool)) (h0 : forall p, List.Mem p P0 -> p.1.length <= k)

include h0 in
/-- **the states of rounds j <= N are within LmaxF.** -/
theorem len_round (j N : Nat) (hj : j <= N) (v : List Bool)
    (hv : QS6B (cSP n L l hh (Pseq n L l M hh g f k P0 j)) (cList (fun x => x) (seedL (itemM L l g) M))
      ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) k v) :
    v.length <= LmaxF n L l hh k (cList (fun x => x) (seedL (itemM L l g) M)).length P0.length N :=
  Nat.le_trans (len_QS6B _ _ _ k v hv) (LSn_mono _ _ _ _ k (cSP_Pseq n L l M hh g f k P0 h0 j N hj))

theorem q_start (j : Nat) :
    QS6B (cSP n L l hh (Pseq n L l M hh g f k P0 j)) (cList (fun x => x) (seedL (itemM L l g) M))
      ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) k
      (itG stepH6 h2 ((allBits k).map f) j (stT ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) [] (zs k)
        (cSP n L l hh P0) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] []))) := by
  rw [round_stateE n L l M hh g f k P0 j]
  exact ⟨_, [], zs k, [], rfl, Nat.le_refl _, Nat.zero_le k, len_zs k, Nat.zero_le 1⟩

theorem q_step (j : Nat) (v : List Bool) (b : Bool)
    (hv : QS6B (cSP n L l hh (Pseq n L l M hh g f k P0 j)) (cList (fun x => x) (seedL (itemM L l g) M))
      ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) k v) :
    StIn6 (b :: v) /\ QS6B (cSP n L l hh (Pseq n L l M hh g f k P0 j)) (cList (fun x => x) (seedL (itemM L l g) M))
      ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) k (stepH6 (b :: v)) :=
  step_QS6B n L l hh M _ k (Nat.succ_le_succ (it_len _ M)) g (Pseq n L l M hh g f k P0 j) v b hv

include h0 in
/-- **GoodF of round j < N.** -/
theorem hall_good (N : Nat) (e : PE) (m : Nat)
    (hm : pe e (LmaxF n L l hh k (cList (fun x => x) (seedL (itemM L l g) M)).length P0.length N + 1) <= m)
    (j : Nat) (hj : j < N) :
    GoodF StIn6 e stepH6 m (LmaxF n L l hh k (cList (fun x => x) (seedL (itemM L l g) M)).length P0.length N)
      (itG stepH6 h2 ((allBits k).map f) j (stT ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) [] (zs k)
        (cSP n L l hh P0) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] []))) ((allBits k).map f) :=
  good_inv StIn6 _ e stepH6 m _ (fun v b hv => q_step n L l M hh g f k P0 j v b hv)
    (fun v hv => len_round n L l M hh g f k P0 h0 j N (Nat.le_of_lt hj) v hv) hm ((allBits k).map f) _
    (q_start n L l M hh g f k P0 j)

include h0 in
/-- **the fold result of round j < N.** -/
theorem hLa_round (N j : Nat) (hj : j < N) :
    (foldS stepH6 (itG stepH6 h2 ((allBits k).map f) j (stT ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) []
      (zs k) (cSP n L l hh P0) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] []))) ((allBits k).map f)).length <=
      LmaxF n L l hh k (cList (fun x => x) (seedL (itemM L l g) M)).length P0.length N :=
  len_round n L l M hh g f k P0 h0 j N (Nat.le_of_lt hj) _
    (fold_Q _ stepH6 (fun v b hv => (q_step n L l M hh g f k P0 j v b hv).2) ((allBits k).map f) _
      (q_start n L l M hh g f k P0 j))

include h0 in
/-- **the next round state of round j < N.** -/
theorem hLb_round (N j : Nat) (hj : j < N) :
    (itG stepH6 h2 ((allBits k).map f) (j + 1) (stT ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) [] (zs k)
      (cSP n L l hh P0) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] []))).length <=
      LmaxF n L l hh k (cList (fun x => x) (seedL (itemM L l g) M)).length P0.length N :=
  len_round n L l M hh g f k P0 h0 (j + 1) N hj _ (q_start n L l M hh g f k P0 (j + 1))

include h0 in
/-- **the clock of the update of round j < N.** -/
theorem hm2_round (N j : Nat) (hj : j < N) (e2 : PE) (m2 : Nat)
    (hm2 : pe e2 (LmaxF n L l hh k (cList (fun x => x) (seedL (itemM L l g) M)).length P0.length N + 1) <= m2) :
    pe e2 (false :: foldS stepH6 (itG stepH6 h2 ((allBits k).map f) j (stT ((cList (fun x => x) (seedL (itemM L l g) M)).length + 1) []
      (zs k) (cSP n L l hh P0) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] []))) ((allBits k).map f)).length <= m2 :=
  Nat.le_trans (Found.Pnp2849.pe_mono _ _ (Nat.succ_le_succ (hLa_round n L l M hh g f k P0 h0 N j hj)) e2) hm2

end

end Found.Sn3449

#print axioms Found.Sn3449.round_stateE
#print axioms Found.Sn3449.fold_Q
#print axioms Found.Sn3449.LSn_mono
#print axioms Found.Sn3449.len_round
#print axioms Found.Sn3449.q_start
#print axioms Found.Sn3449.q_step
#print axioms Found.Sn3449.hall_good
#print axioms Found.Sn3449.hLa_round
#print axioms Found.Sn3449.hLb_round
#print axioms Found.Sn3449.hm2_round
