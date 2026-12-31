/-
  T330 generated piece Sl3446 (gen_seedless.py from found/Pnp3446, seedless count of Pnp3613/Pnp3614). found/Sl3446 -- H67 route (i), near-linear decider, step (c4g-14c-8a): the step loop from the
  start count of a later round.
  After the first round the start count of a round is |it| + 1 (Pnp3442), which can exceed M + 1. The invariant of
  Pnp3439 is restated with a free bound Bc >= M + 1 on the best count (QS6B, LS6B): every step keeps it (step_QS6B), it
  bounds the state length (len_QS6B), and GoodF of the round program holds from any start count c <= Bc
  (good_stepH6B).
    * QS6B, LS6B, len_QS6B, step_QS6B, good_stepH6B.
  CIC dependence: none.
-/
import found.Sl3439
import found.Pnp3614
namespace Found.Sl3446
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
def QS6B (C it : List Bool) (Bc k : Nat) (v : List Bool) : Prop :=
  Exists fun bc : Nat => Exists fun by_ : List Bool => Exists fun y : List Bool => Exists fun bb : List Bool =>
    v = stT bc by_ y C it (enc bb []) /\ bc <= Bc /\ by_.length <= k /\ y.length = k /\ bb.length <= 1

/-- the state length bound. -/
def LS6B (C it : List Bool) (Bc k : Nat) : Nat :=
  Bc + Bc + 2 + (k + k + 2 + (k + k + 2 + (C.length + C.length + 2 + (it.length + it.length + 2 + (1 + 1 + 2 + 0)))))

theorem len_QS6B (C it : List Bool) (Bc k : Nat) (v : List Bool) (hv : QS6B C it Bc k v) : v.length <= LS6B C it Bc k := by
  have ⟨bc, by_, y, bb, he, hb, hy, hk, hbb⟩ := hv
  rw [he]
  show (enc (tr bc) (enc by_ (enc y (enc C (enc it (enc bb [])))))).length <= _
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, hk]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hb hb) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hy hy) 2) (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hbb hbb) 2) 0) _) _) _))

theorem step_QS6B (n L l hh M Bc k : Nat) (hMB : M + 1 <= Bc) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (v : List Bool)
    (b : Bool) (hv : QS6B (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) Bc k v) :
    StIn6 (b :: v) /\ QS6B (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) Bc k (stepH6 (b :: v)) := by
  have ⟨bc, by_, y, bb, he, hb, hy, hk, hbb⟩ := hv
  rw [he]
  refine ⟨⟨n, L, l, hh, M, g, P, b, bc, by_, y, bb, rfl⟩, ?_⟩
  rw [stepH6_val]
  have hc := Found.Pnp2646.cntB_le (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M
  cases Nat.ble bc (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) with
  | true => exact ⟨bc, by_, nxR y, bb, rfl, hb, hy, (len_nxR y).trans hk, hbb⟩
  | false => exact ⟨_, y, nxR y, [b], rfl, Nat.le_trans hc (Nat.le_trans (Nat.le_succ M) hMB), Nat.le_of_eq hk, (len_nxR y).trans hk, Nat.le_refl 1⟩

/-- **GoodF for the six-field scan step from any start count c <= Bc.** -/
theorem good_stepH6B (n L l hh M Bc k : Nat) (hMB : M + 1 <= Bc) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (e : PE)
    (m : Nat) (hm : pe e (LS6B (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) Bc k + 1) <= m) (c : Nat) (hc : c <= Bc)
    (y0 : List Bool) (hy0 : y0.length = k) (bs : List Bool) :
    GoodF StIn6 e stepH6 m (LS6B (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) Bc k)
      (stT c [] y0 (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) (enc [] [])) bs :=
  good_inv StIn6 (QS6B (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) Bc k) e stepH6 m _
    (fun v b hv => step_QS6B n L l hh M Bc k hMB g P v b hv) (len_QS6B _ _ Bc k) hm bs _
    ⟨c, [], y0, [], rfl, hc, Nat.zero_le k, hy0, Nat.zero_le 1⟩

end Found.Sl3446

#print axioms Found.Sl3446.len_QS6B
#print axioms Found.Sl3446.step_QS6B
#print axioms Found.Sl3446.good_stepH6B
