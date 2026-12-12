/-
  T330 piece 749. found/Pnp749 -- the output side of the local rule (route (a)-2, step (iv)).

  For register r of block w with window bottom beta (read off the skeleton) let out be the run of
  the block on the rebuilt start (Pnp746.winCfg). outC reads cell i after the block: below beta it
  is the cell before the block (rdC), from beta on it is cell i - beta of out. outL lists the cells
  from lowS = segI beta * b to beta + |out_r| (fL). On the true skeleton and values, outL is the
  true node value nodeV (outL_ok): the window cells come from the block map (Pnp704.out_hi,
  Pnp746.blk_ok), the cells below beta are unchanged by the block (Pnp699.cell_end_lo) and read by
  rdC (Pnp747.rdC_low).
    * fL, outC, outL; fL_cells, zero_sub', sub_zero_le, blt_t, blt_f, outL_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp746
import found.Pnp747

namespace Found.Pnp749

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp57 (ProgOK)
open Found.Pnp671 (top bot top_bot tops blk block_run)
open Found.Pnp672 (cellB)
open Found.Pnp701 (St st_succ)
open Found.Pnp707 (segI)
open Found.Pnp714 (beta)
open Found.Pnp690 (look)
open Found.Pnp731 (cellsL)
open Found.Pnp732 (lowS endH nodeV add_sub_l le_ex2)
open Found.Pnp734 (bot_le)
open Found.Pnp740 (nthP skT nthP_skL)
open Found.Pnp741 (prH)
open Found.Pnp743 (Val valT rdC)
open Found.Pnp744 (EqvK)
open Found.Pnp746 (winCfg blk_ok len_tb)
open Found.Pnp747 (rdC_low)

/-- The values f lo, ..., f (lo + n - 1). -/
def fL (f : Nat -> Option Bool) (lo : Nat) : Nat -> List (Option Bool)
  | 0 => []
  | n + 1 => f lo :: fL f (lo + 1) n

/-- Cell i of register r after block w, from the skeleton and predecessor values. -/
def outC (p : List Ins) (b : Nat) (c : Cfg) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r i : Nat) :
    Option Bool :=
  match Nat.blt i (nthP (H w) r).1 with
  | true => rdC c b H vals w r i
  | false => cellB ((run p b (winCfg c b H vals w)).regs r) (i - (nthP (H w) r).1)

/-- The node value of register r of block w, from the skeleton and predecessor values. -/
def outL (p : List Ins) (b : Nat) (c : Cfg) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r : Nat) :
    List (Option Bool) :=
  fL (outC p b c H vals w r) (segI b (nthP (H w) r).1 * b)
    ((nthP (H w) r).1 + ((run p b (winCfg c b H vals w)).regs r).length - segI b (nthP (H w) r).1 * b)

theorem fL_cells (f : Nat -> Option Bool) (u : List Bool) : forall lo n, (forall e, e < n -> f (lo + e) = cellB u (lo + e)) ->
    fL f lo n = cellsL u lo n
  | _, 0, _ => rfl
  | lo, n + 1, h => by
    show f lo :: fL f (lo + 1) n = cellB u lo :: cellsL u (lo + 1) n
    have h0 : f lo = cellB u lo := h 0 (Nat.succ_pos n)
    rw [h0, fL_cells f u (lo + 1) n (fun e he => by
      have q := h (e + 1) (Nat.succ_lt_succ he)
      rw [Nat.add_right_comm lo 1 e]
      exact q)]

theorem zero_sub' : forall m : Nat, 0 - m = 0
  | 0 => rfl
  | m + 1 => congrArg Nat.pred (zero_sub' m)

theorem sub_zero_le : forall n m : Nat, n <= m -> n - m = 0
  | 0, m, _ => zero_sub' m
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, m + 1, h => by rw [Found.Pnp732.sub_ss]; exact sub_zero_le n m (Nat.le_of_succ_le_succ h)

theorem blt_t (i n : Nat) (h : i < n) : Nat.blt i n = true := Nat.ble_eq_true_of_le h

theorem blt_f (i n : Nat) (h : n <= i) : Nat.blt i n = false := by
  cases e : Nat.blt i n with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl _)

/-- On the true skeleton and values, outL is the true node value. -/
theorem outL_ok (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k j r : Nat) (hr : r < k) (hok : ProgOK p k) :
    outL p b c (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1) r =
      nodeV p b c r (j + 1) := by
  have hn : nthP (skT p b c k (j + 1)) r = (beta p b c r (j + 1), (top b ((St p b c (j + 1)).regs r)).length) :=
    nthP_skL _ k r hr
  have ho : (run p b (winCfg c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1))).regs r =
      (blk p b (St p b c (j + 1))).regs r := (blk_ok p b hb c k j hok).2 r hr
  have hS : (St p b c (j + 1 + 1)).regs r = (blk p b (St p b c (j + 1))).regs r ++ bot b ((St p b c (j + 1)).regs r) := by
    rw [st_succ]; exact (block_run p b (St p b c (j + 1))).2 r
  have hlen : endH p b c r (j + 1) = beta p b c r (j + 1) + ((blk p b (St p b c (j + 1))).regs r).length := by
    show ((St p b c (j + 1 + 1)).regs r).length = _
    rw [hS, Found.Pnp668.len_app, Nat.add_comm]
    rfl
  unfold outL
  rw [hn, ho]
  show fL _ (lowS p b c r (j + 1)) (beta p b c r (j + 1) + ((blk p b (St p b c (j + 1))).regs r).length -
    lowS p b c r (j + 1)) = cellsL _ (lowS p b c r (j + 1)) (endH p b c r (j + 1) - lowS p b c r (j + 1))
  rw [<- hlen]
  refine fL_cells _ _ _ _ (fun e he => ?_)
  have hie : lowS p b c r (j + 1) + e < endH p b c r (j + 1) := by
    obtain ⟨d, hd⟩ := le_ex2 (lowS p b c r (j + 1)) (endH p b c r (j + 1)) (by
      cases Nat.lt_or_ge (lowS p b c r (j + 1)) (endH p b c r (j + 1)) with
      | inl q => exact Nat.le_of_lt q
      | inr q =>
        have z : endH p b c r (j + 1) - lowS p b c r (j + 1) = 0 := sub_zero_le _ _ q
        rw [z] at he; exact absurd he (Nat.not_lt_zero e))
    rw [hd, add_sub_l] at he
    rw [hd]; exact Nat.add_lt_add_left he _
  show (match Nat.blt (lowS p b c r (j + 1) + e) (nthP (skT p b c k (j + 1)) r).1 with
    | true => rdC c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1) r (lowS p b c r (j + 1) + e)
    | false => cellB ((run p b (winCfg c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1))).regs r)
        (lowS p b c r (j + 1) + e - (nthP (skT p b c k (j + 1)) r).1)) = _
  rw [hn, ho]
  cases Nat.lt_or_ge (lowS p b c r (j + 1) + e) (beta p b c r (j + 1)) with
  | inl hl =>
    rw [blt_t _ _ hl]
    show rdC c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1) r (lowS p b c r (j + 1) + e) = _
    have hlen2 : lowS p b c r (j + 1) + e < ((St p b c (j + 1)).regs r).length :=
      Nat.lt_of_lt_of_le hl (bot_le b _)
    rw [rdC_low p b hb c k j r _ hr (Nat.le_add_right _ e) hl hlen2,
      show St p b c (j + 1 + 1) = run p b (St p b c (j + 1)) from st_succ p b c (j + 1)]
    exact (Found.Pnp699.cell_end_lo p b _ r _ hl).symm
  | inr hg =>
    rw [blt_f _ _ hg]
    obtain ⟨e', he'⟩ := le_ex2 (beta p b c r (j + 1)) (lowS p b c r (j + 1) + e) hg
    show cellB ((blk p b (St p b c (j + 1))).regs r) (lowS p b c r (j + 1) + e - beta p b c r (j + 1)) = _
    rw [he', add_sub_l]
    exact (Found.Pnp704.out_hi p b c r (j + 1) e').symm

end Found.Pnp749

#print axioms Found.Pnp749.fL_cells
#print axioms Found.Pnp749.zero_sub'
#print axioms Found.Pnp749.sub_zero_le
#print axioms Found.Pnp749.blt_t
#print axioms Found.Pnp749.blt_f
#print axioms Found.Pnp749.outL_ok
