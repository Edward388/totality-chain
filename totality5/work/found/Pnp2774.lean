/-
  T330 piece 2774. found/Pnp2774 -- W53s attack (b2), step b2-3: only gates touching the free block count.
  Combine the restriction of Pnp2770 with the dead gates of Pnp2772. The live part of a period-6 list is period 6
  (per_live) and no longer than the list (len_live). If every period-6 list of at most B gates on m inputs has a
  count-keeping input with a zero (CntW m B), then so does every period-6 list on m inputs whose live part has at
  most B gates (cntW_live). For a list on m + j inputs, fixing the inputs m, ..., m + j - 1 to one keeps each gate's
  coefficients on the first m inputs, so a gate is dead after the restriction exactly when it does not touch the
  first m inputs (dead_rG). Hence (cntW_block): a period-6 list on m + j inputs in which at most B gates touch the
  first m inputs has a count-keeping input with a zero, whatever the number of the other gates.
    * mem_live, per_live, cntW_live, dead_rG, live_map, cntW_block.
  CIC dependence: none.
-/
import found.Pnp2772
namespace Found.Pnp2774
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per)
open Found.Pnp2770 (CntW rG ext)
open Found.Pnp2772 (deadB liveL)

theorem mem_live (n : Nat) (g : Gate) : forall gs : List Gate, List.Mem g (liveL n gs) -> List.Mem g gs
  | [], h => nomatch h
  | g' :: gs, h => by
    cases hd : deadB g'.1 n with
    | true =>
      have h' : List.Mem g (liveL n gs) := by
        have e : liveL n (g' :: gs) = liveL n gs := by
          show cond (deadB g'.1 n) (liveL n gs) (g' :: liveL n gs) = _
          rw [hd]; rfl
        rw [e] at h; exact h
      exact .tail _ (mem_live n g gs h')
    | false =>
      have h' : List.Mem g (g' :: liveL n gs) := by
        have e : liveL n (g' :: gs) = g' :: liveL n gs := by
          show cond (deadB g'.1 n) (liveL n gs) (g' :: liveL n gs) = _
          rw [hd]; rfl
        rw [e] at h; exact h
      cases h' with
      | head => exact .head _
      | tail _ h'' => exact .tail _ (mem_live n g gs h'')

theorem per_live (n : Nat) (gs : List Gate) (hp : Per gs) : Per (liveL n gs) :=
  fun g hg => hp g (mem_live n g gs hg)

/-- **Only the live gates have to be counted.** -/
theorem cntW_live (m B : Nat) (h : CntW m B) (gs : List Gate) (hp : Per gs) (hl : (liveL m gs).length ≤ B) :
    Exists fun x : Nat -> Bool => Exists fun i => i < m /\ x i = false /\
      md 2 (cnt m x gs) = md 2 (cnt m (fun _ => true) gs) /\ md 3 (cnt m x gs) = md 3 (cnt m (fun _ => true) gs) := by
  obtain ⟨x, i, hi, h0, h2, h3⟩ := h (liveL m gs) (per_live m gs hp) hl
  exact ⟨x, i, hi, h0, Found.Pnp2772.live_wit m gs x h2 h3⟩

theorem dead_rG (m j : Nat) (g : Gate) : deadB (rG m j g).1 m = deadB g.1 m := rfl

theorem live_map (m j : Nat) : forall gs : List Gate, (liveL m (gs.map (rG m j))).length = (liveL m gs).length
  | [] => rfl
  | g :: gs => by
    show (cond (deadB g.1 m) (liveL m (gs.map (rG m j))) (rG m j g :: liveL m (gs.map (rG m j)))).length =
      (cond (deadB g.1 m) (liveL m gs) (g :: liveL m gs)).length
    cases deadB g.1 m with
    | true => exact live_map m j gs
    | false => exact congrArg (· + 1) (live_map m j gs)

/-- **Gates that miss the free block are free.** -/
theorem cntW_block (m j B : Nat) (h : CntW m B) (gs : List Gate) (hp : Per gs) (hl : (liveL m gs).length ≤ B) :
    Exists fun x : Nat -> Bool => Exists fun i => i < m + j /\ x i = false /\
      md 2 (cnt (m + j) x gs) = md 2 (cnt (m + j) (fun _ => true) gs) /\
      md 3 (cnt (m + j) x gs) = md 3 (cnt (m + j) (fun _ => true) gs) := by
  obtain ⟨x, i, hi, h0, h2, h3⟩ := cntW_live m B h (gs.map (rG m j)) (Found.Pnp2770.per_map m j gs hp)
    (by rw [live_map]; exact hl)
  have hone : cnt m (fun _ => true) (gs.map (rG m j)) = cnt (m + j) (fun _ => true) gs := by
    rw [Found.Pnp2770.cnt_rG]
    exact Found.Pnp2770.cnt_congr _ _ _ (fun k => by
      show cond (Nat.blt k m) true true = true
      cases Nat.blt k m <;> rfl) gs
  refine ⟨ext m x, i, Nat.lt_of_lt_of_le hi (Nat.le_add_right m j), by rw [Found.Pnp2770.ext_lt m x i hi]; exact h0, ?_, ?_⟩
  · rw [<- Found.Pnp2770.cnt_rG, <- hone]; exact h2
  · rw [<- Found.Pnp2770.cnt_rG, <- hone]; exact h3

end Found.Pnp2774

#print axioms Found.Pnp2774.mem_live
#print axioms Found.Pnp2774.per_live
#print axioms Found.Pnp2774.cntW_live
#print axioms Found.Pnp2774.dead_rG
#print axioms Found.Pnp2774.live_map
#print axioms Found.Pnp2774.cntW_block
