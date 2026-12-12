/-
  T330 piece 747. found/Pnp747 -- rdC on the cells below the window (route (a)-2, step (iv)).

  rdC_gen is Pnp743.rdC_ok with the segment choice x of the cell given instead of derived: the cell
  lies in segment segI beta + x of the window, and rdC reads it correctly from the true skeleton and
  values. The cells lowS <= i < beta below the window lie in segment segI beta (x = 0), so rdC also
  reads them (rdC_low); these are the cells of the node value below the block's window.
    * rdC_gen, rdC_low.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp743

namespace Found.Pnp747

open Found.Pnp20 (Ins Cfg)
open Found.Pnp671 (top)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB)
open Found.Pnp701 (St)
open Found.Pnp702 (touchS)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp713 (segI_eq)
open Found.Pnp714 (beta)
open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp732 (lowS nodeV add_sub_l)
open Found.Pnp735 (rd_seg rd_seg0)
open Found.Pnp740 (nthP skL skT nthP_skL touchH lastH_true)
open Found.Pnp741 (dflt segT prR prH nthN nthA prR_len nth_prH nth_look bnd)
open Found.Pnp743 (Val nthLL gLL valT v0 rdC prH_len nthLL_gLL)

theorem rdC_gen (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k j r i x : Nat) (hr : r < k)
    (hx : x < 2) (hs : segI b i = segI b (beta p b c r (j + 1)) + x)
    (hm : (match Nat.beq (segI b i) (segI b (beta p b c r (j + 1))) with | true => 0 | false => 1) = x)
    (hlen : i < ((St p b c (j + 1)).regs r).length) :
    rdC c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1) r i =
      cellB ((St p b c (j + 1)).regs r) i := by
  have hn : forall w, nthP (skT p b c k w) r = (beta p b c r w, (top b ((St p b c w).regs r)).length) :=
    fun w => nthP_skL _ k r hr
  have sp := segI_spec b hb i
  rw [hs] at sp
  unfold rdC
  rw [hn (j + 1)]
  show (match lastB (touchH b (skT p b c k) r (segI b (beta p b c r (j + 1)) +
      (match Nat.beq (segI b i) (segI b (beta p b c r (j + 1))) with | true => 0 | false => 1))) (j + 1) with
    | none => cellB (c.regs r) i
    | some w' => nthC (nthLL (nthA v0 (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (r + r +
      (match Nat.beq (segI b i) (segI b (beta p b c r (j + 1))) with | true => 0 | false => 1) + 1)).2 r)
      (i - segI b (nthP (skT p b c k w') r).1 * b)) = _
  rw [hm, lastH_true p b c k r _ (j + 1) hr]
  cases hl : lastB (touchS p b c r (segI b (beta p b c r (j + 1)) + x)) (j + 1) with
  | none => exact (rd_seg0 p b c r _ (j + 1) i sp.2 hl).symm
  | some w' =>
    show nthC (nthLL (nthA v0 (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (r + r + x + 1)).2 r)
      (i - segI b (nthP (skT p b c k w') r).1 * b) = _
    have hi : r + r + x + 1 < (prH b k (skT p b c k) (j + 1)).length := by
      rw [prH_len]; exact Nat.succ_lt_succ (bnd r k x hr hx)
    rw [nth_look v0 (valT p b c k) _ _ hi, nth_prH b k _ j r x hr hx, hn w']
    have e1 : segT b (skT p b c k) r x (j + 1) j = w' := by
      show dflt (lastB (touchH b (skT p b c k) r (segI b (nthP (skT p b c k (j + 1)) r).1 + x)) (j + 1)) j = w'
      rw [hn (j + 1), lastH_true p b c k r _ (j + 1) hr, hl]
      rfl
    rw [e1]
    show nthC (nthLL (gLL (fun r => nodeV p b c r w') k) r) (i - segI b (beta p b c r w') * b) = _
    rw [nthLL_gLL _ k r hr]
    obtain ⟨e, he, hc⟩ := rd_seg p b hb c r _ (j + 1) w' i sp.1 sp.2 hlen hl
    rw [hc, <- he]
    show nthC (nodeV p b c r w') (lowS p b c r w' + e - lowS p b c r w') = _
    rw [add_sub_l]


/-- rdC reads the cells below the window, in the segment of the window bottom. -/
theorem rdC_low (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k j r i : Nat) (hr : r < k)
    (h1 : lowS p b c r (j + 1) <= i) (h2 : i < beta p b c r (j + 1))
    (hlen : i < ((St p b c (j + 1)).regs r).length) :
    rdC c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1) r i =
      cellB ((St p b c (j + 1)).regs r) i := by
  have sp := segI_spec b hb (beta p b c r (j + 1))
  have e : segI b i = segI b (beta p b c r (j + 1)) :=
    segI_eq b hb i _ h1 (Nat.lt_trans h2 sp.2)
  refine rdC_gen p b hb c k j r i 0 hr (Nat.succ_pos 1) e ?_ hlen
  rw [e, Found.Pnp10.beq_refl]

end Found.Pnp747

#print axioms Found.Pnp747.rdC_gen
#print axioms Found.Pnp747.rdC_low
