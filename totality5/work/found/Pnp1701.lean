/-
  T330 piece 1701. found/Pnp1701 -- the readout against a padded source value (route (a)-2, PNP_MAP note
  91 progress 350, completeness step H6s-7b): a cell list reads none past its end (nthC_past), and the
  padding cells are none, so the padded value reads exactly like the value at every index (nthC_padV).
  The honest readout of the true run then passes against the padded source value as well
  (readout_pad: readout_true of Pnp1688 with the source list padV h (nodeV w')).

  nthC_past, nthC_padV, readout_pad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1700
import found.Pnp1688
import found.Pnp1449

namespace Found.Pnp1701

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp671 (bot)
open Found.Pnp692 (lastB)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp731 (nthC)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS nodeV)
open Found.Pnp1318 (dropC)
open Found.Pnp1346 (nN appO okCP)
open Found.Pnp1700 (padV)

theorem nthC_past : forall (L : List (Option Bool)) (i : Nat), L.length <= i -> nthC L i = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: L, i + 1, h => nthC_past L i (Nat.le_of_succ_le_succ h)

theorem nthC_padV (h : Nat) (L : List (Option Bool)) (i : Nat) : nthC (padV h L) i = nthC L i := by
  cases Nat.lt_or_ge i L.length with
  | inl l => exact Found.Pnp1700.nth_padV h L i l
  | inr g =>
    obtain ⟨d, hd⟩ := Found.Pnp1449.le_ex g
    rw [nthC_past L i g, hd]
    show nthC (appO L (nN (h - L.length))) (L.length + d) = none
    rw [Found.Pnp1347.nth_appR, Found.Pnp1347.nth_nN]

theorem readout_pad (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (r w w' n k k' h : Nat) (u : List Bool)
    (hR : (St mw xw p b c (w + 1)).regs r = u ++ bot sz ((St mw xw p b c w).regs r))
    (hn : lowS mw xw p b sz c r w + n = beta mw xw p b sz c r w)
    (hw : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w))) w = some w')
    (hk : lowS mw xw p b sz c r w' + k = lowS mw xw p b sz c r w) :
    okCP n (dropC k (padV h (nodeV mw xw p b sz c r w'))) (appO (nodeV mw xw p b sz c r w) (nN k')) u = true := by
  have sp := segI_spec sz hb (beta mw xw p b sz c r w)
  have hl : lowS mw xw p b sz c r w + n = (bot sz ((St mw xw p b c w).regs r)).length := hn
  have e : nodeV mw xw p b sz c r w =
      Found.Pnp731.cellsL ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w) (n + u.length) := by
    show Found.Pnp731.cellsL ((St mw xw p b c (w + 1)).regs r) (lowS mw xw p b sz c r w)
      (((St mw xw p b c (w + 1)).regs r).length - lowS mw xw p b sz c r w) = _
    have q := Found.Pnp1688.len_node u (bot sz ((St mw xw p b c w).regs r)) _ n hl
    rw [<- hR] at q
    rw [q]
  rw [e]
  apply Found.Pnp1685.okCP_cells
  · intro e' he'
    rw [nthC_padV]
    exact Found.Pnp1687.h1_of mw xw p b sz hsz hb c r _ w w' _ n k hw hk (Nat.le_refl _)
      (by rw [hn]; exact Nat.le_of_lt sp.2) (Nat.le_of_eq hn) e' he'
  · intro e' he'
    rw [hR]
    exact Found.Pnp1686.h2_of u _ _ n hl e' he'

end Found.Pnp1701

#print axioms Found.Pnp1701.nthC_past
#print axioms Found.Pnp1701.nthC_padV
#print axioms Found.Pnp1701.readout_pad
