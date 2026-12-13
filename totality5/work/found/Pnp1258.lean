/-
  T330 piece 1258. found/Pnp1258 -- (Pnp747 for the short-read machine of Pnp1237) rdC on the cells below the window (route (a)-2, step (iv)).

  rdC_gen is Pnp743.rdC_ok with the segment choice x of the cell given instead of derived: the cell
  lies in segment segI beta + x of the window, and rdC reads it correctly from the true skeleton and
  values. The cells lowS <= i < beta below the window lie in segment segI beta (x = 0), so rdC also
  reads them (rdC_low); these are the cells of the node value below the block's window.
    * rdC_gen, rdC_low.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1255
import found.Pnp1257

namespace Found.Pnp1258

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp20 (Cfg)
open Found.Pnp671 (top)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp713 (segI_eq)
open Found.Pnp1249 (beta)
open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp1251 (lowS)
open Found.Pnp1251 (nodeV)
open Found.Pnp732 (add_sub_l)
open Found.Pnp1253 (rd_seg)
open Found.Pnp1253 (rd_seg0)
open Found.Pnp740 (nthP)
open Found.Pnp740 (skL)
open Found.Pnp1254 (skT)
open Found.Pnp740 (nthP_skL)
open Found.Pnp740 (touchH)
open Found.Pnp1254 (lastH_true)
open Found.Pnp741 (dflt segT prR prH nthN nthA prR_len nth_prH nth_look bnd)
open Found.Pnp743 (Val)
open Found.Pnp743 (nthLL)
open Found.Pnp743 (gLL)
open Found.Pnp1255 (valT)
open Found.Pnp743 (v0)
open Found.Pnp743 (rdC)
open Found.Pnp743 (prH_len)
open Found.Pnp743 (nthLL_gLL)

theorem rdC_gen (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k j r i x : Nat) (hr : r < k)
    (hx : x < 2) (hs : segI sz i = segI sz (beta mw xw p b sz c r (j + 1)) + x)
    (hm : (match Nat.beq (segI sz i) (segI sz (beta mw xw p b sz c r (j + 1))) with | true => 0 | false => 1) = x)
    (hlen : i < ((St mw xw p b c (j + 1)).regs r).length) :
    rdC c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1) r i =
      cellB ((St mw xw p b c (j + 1)).regs r) i := by
  have hn : forall w, nthP (skT mw xw p b sz c k w) r = (beta mw xw p b sz c r w, (top sz ((St mw xw p b c w).regs r)).length) :=
    fun w => nthP_skL _ k r hr
  have sp := segI_spec sz hb i
  rw [hs] at sp
  unfold rdC
  rw [hn (j + 1)]
  show (match lastB (touchH sz (skT mw xw p b sz c k) r (segI sz (beta mw xw p b sz c r (j + 1)) +
      (match Nat.beq (segI sz i) (segI sz (beta mw xw p b sz c r (j + 1))) with | true => 0 | false => 1))) (j + 1) with
    | none => cellB (c.regs r) i
    | some w' => nthC (nthLL (nthA v0 (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (r + r +
      (match Nat.beq (segI sz i) (segI sz (beta mw xw p b sz c r (j + 1))) with | true => 0 | false => 1) + 1)).2 r)
      (i - segI sz (nthP (skT mw xw p b sz c k w') r).1 * sz)) = _
  rw [hm, lastH_true mw xw p b sz c k r _ (j + 1) hr]
  cases hl : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r (j + 1)) + x)) (j + 1) with
  | none => exact (rd_seg0 mw xw p b sz hsz c r _ (j + 1) i sp.2 hl).symm
  | some w' =>
    show nthC (nthLL (nthA v0 (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (r + r + x + 1)).2 r)
      (i - segI sz (nthP (skT mw xw p b sz c k w') r).1 * sz) = _
    have hi : r + r + x + 1 < (prH sz k (skT mw xw p b sz c k) (j + 1)).length := by
      rw [prH_len]; exact Nat.succ_lt_succ (bnd r k x hr hx)
    rw [nth_look v0 (valT mw xw p b sz c k) _ _ hi, nth_prH sz k _ j r x hr hx, hn w']
    have e1 : segT sz (skT mw xw p b sz c k) r x (j + 1) j = w' := by
      show dflt (lastB (touchH sz (skT mw xw p b sz c k) r (segI sz (nthP (skT mw xw p b sz c k (j + 1)) r).1 + x)) (j + 1)) j = w'
      rw [hn (j + 1), lastH_true mw xw p b sz c k r _ (j + 1) hr, hl]
      rfl
    rw [e1]
    show nthC (nthLL (gLL (fun r => nodeV mw xw p b sz c r w') k) r) (i - segI sz (beta mw xw p b sz c r w') * sz) = _
    rw [nthLL_gLL _ k r hr]
    obtain ⟨e, he, hc⟩ := rd_seg mw xw p b sz hsz hb c r _ (j + 1) w' i sp.1 sp.2 hlen hl
    rw [hc, <- he]
    show nthC (nodeV mw xw p b sz c r w') (lowS mw xw p b sz c r w' + e - lowS mw xw p b sz c r w') = _
    rw [add_sub_l]


/-- rdC reads the cells below the window, in the segment of the window bottom. -/
theorem rdC_low (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k j r i : Nat) (hr : r < k)
    (h1 : lowS mw xw p b sz c r (j + 1) <= i) (h2 : i < beta mw xw p b sz c r (j + 1))
    (hlen : i < ((St mw xw p b c (j + 1)).regs r).length) :
    rdC c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1) r i =
      cellB ((St mw xw p b c (j + 1)).regs r) i := by
  have sp := segI_spec sz hb (beta mw xw p b sz c r (j + 1))
  have e : segI sz i = segI sz (beta mw xw p b sz c r (j + 1)) :=
    segI_eq sz hb i _ h1 (Nat.lt_trans h2 sp.2)
  refine rdC_gen mw xw p b sz hsz hb c k j r i 0 hr (Nat.succ_pos 1) e ?_ hlen
  rw [e, Found.Pnp10.beq_refl]

end Found.Pnp1258

#print axioms Found.Pnp1258.rdC_gen
#print axioms Found.Pnp1258.rdC_low
