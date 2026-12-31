/-
  T330 generated piece Sl3439 (gen_seedless.py from found/Pnp3439, seedless count of Pnp3613/Pnp3614). found/Sl3439 -- H67 route (i), near-linear decider, step (c4g-14c-4): the six-field step loop stays
  in its domain.
  The invariant QS6 says that the state is stT bc by y C it (enc bb []) with the fixed context and items, bc <= M + 1,
  |by| <= k, |y| = k and |bb| <= 1. Every step keeps it (step_QS6) and it bounds the state length by LS6 (len_QS6). So
  the hypothesis GoodF of the round program holds for stepH6 from the start state (good_stepH6, by good_inv of
  Pnp3389).
    * QS6, LS6, len_QS6, step_QS6, good_stepH6.
  CIC dependence: none.
-/
import found.Sl3436
import found.Sl3389
import found.Pnp3614
namespace Found.Sl3439
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp614 (cList)
open Found.Pnp3 (PE pe)
open Found.Pnp3366 (GoodF)
open Found.Pnp3379 (cSP)
open Found.Pnp3614 (itemM)
open Found.Pnp3384 (nxR)
open Found.Sl3389 (good_inv len_nxR)
open Found.Sl3436 (stT stepH6 stepH6_val StIn6)
open Found.Pnp3112 (seedL)
open Found.Pnp2646 (cntB)
open Found.Owf140 (enc_len)

/-- the invariant of the six-field scan state. -/
def QS6 (C it : List Bool) (M k : Nat) (v : List Bool) : Prop :=
  Exists fun bc : Nat => Exists fun by_ : List Bool => Exists fun y : List Bool => Exists fun bb : List Bool =>
    v = stT bc by_ y C it (enc bb []) /\ bc <= M + 1 /\ by_.length <= k /\ y.length = k /\ bb.length <= 1

/-- the state length bound. -/
def LS6 (C it : List Bool) (M k : Nat) : Nat :=
  (M + 1) + (M + 1) + 2 + (k + k + 2 + (k + k + 2 + (C.length + C.length + 2 + (it.length + it.length + 2 + (1 + 1 + 2 + 0)))))

theorem len_QS6 (C it : List Bool) (M k : Nat) (v : List Bool) (hv : QS6 C it M k v) : v.length <= LS6 C it M k := by
  have ⟨bc, by_, y, bb, he, hb, hy, hk, hbb⟩ := hv
  rw [he]
  show (enc (tr bc) (enc by_ (enc y (enc C (enc it (enc bb [])))))).length <= _
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, hk]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hb hb) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hy hy) 2) (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hbb hbb) 2) 0) _) _) _))

theorem step_QS6 (n L l hh M k : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (v : List Bool)
    (b : Bool) (hv : QS6 (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k v) :
    StIn6 (b :: v) /\ QS6 (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k (stepH6 (b :: v)) := by
  have ⟨bc, by_, y, bb, he, hb, hy, hk, hbb⟩ := hv
  rw [he]
  refine ⟨⟨n, L, l, hh, M, g, P, b, bc, by_, y, bb, rfl⟩, ?_⟩
  rw [stepH6_val]
  have hc := Found.Pnp2646.cntB_le (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M
  cases Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) with
  | true => exact ⟨bc, by_, nxR y, bb, rfl, hb, hy, (len_nxR y).trans hk, hbb⟩
  | false => exact ⟨_, y, nxR y, [b], rfl, Nat.le_trans hc (Nat.le_succ M), Nat.le_of_eq hk, (len_nxR y).trans hk, Nat.le_refl 1⟩

/-- **GoodF for the six-field scan step from the start state.** -/
theorem good_stepH6 (n L l hh M k : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (e : PE)
    (m : Nat) (hm : pe e (LS6 (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k + 1) <= m)
    (y0 : List Bool) (hy0 : y0.length = k) (bs : List Bool) :
    GoodF StIn6 e stepH6 m (LS6 (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k)
      (stT (M + 1) [] y0 (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] [])) bs :=
  good_inv StIn6 (QS6 (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k) e stepH6 m _
    (fun v b hv => step_QS6 n L l hh M k g P v b hv) (len_QS6 _ _ M k) hm bs _
    ⟨M + 1, [], y0, [], rfl, Nat.le_refl _, Nat.zero_le k, hy0, Nat.zero_le 1⟩

end Found.Sl3439

#print axioms Found.Sl3439.len_QS6
#print axioms Found.Sl3439.step_QS6
#print axioms Found.Sl3439.good_stepH6
