/-
  T330 piece 1672. found/Pnp1672 -- the selector hypotheses of one honest record from the true run
  (route (a)-2, PNP_MAP note 91 progress 321, completeness step H6d): when the high chunk cell of the
  window of block w is bitsW W of its segment index hi, a set flag of the first claim names the last
  toucher w' of segment hi with high chunk cell bitsW W of its segment index, and a set flag of the
  second claim names the last toucher w'' of segment hi + 1 likewise, then the hypotheses h0 and h1 of
  rec_fields (Pnp1671) hold (rec_sel), by src_first / src_second (Pnp1669) and sel_first /
  sel_second (Pnp1670), given hi + 1 < 2^W.

  rec_sel.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1669
import found.Pnp1671

namespace Found.Pnp1672

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp692 (lastB)
open Found.Pnp707 (segI)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)
open Found.Pnp1371 (incB)
open Found.Pnp1372 (bitN)
open Found.Pnp1385 (bitsW)

theorem rec_sel (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r w W : Nat)
    (hb : b <= sz) (h1 : 1 <= sz) (f0 f1 : Bool) (hi0 hi hi1 : List Bool)
    (hhi : hi = bitsW W (segI sz (beta mw xw p b sz c r w)))
    (hv : segI sz (beta mw xw p b sz c r w) + 1 < pw 2 W)
    (hw0 : f0 = true -> Exists fun w' => lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w))) w = some w' /\
      hi0 = bitsW W (segI sz (beta mw xw p b sz c r w')))
    (hw1 : f1 = true -> Exists fun w'' =>
      lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r w) + 1)) w = some w'' /\
      hi1 = bitsW W (segI sz (beta mw xw p b sz c r w''))) :
    (f0 = true -> Exists fun d => hi.length = hi0.length /\ binV hi = binV hi0 + bitN d) /\
    (f1 = true -> (Exists fun d => hi1.length = hi.length /\ binV hi1 = binV hi + bitN (!d)) \/ incB hi1 hi = true) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨w', lw, ew⟩ := hw0 e
    obtain ⟨d, hd⟩ := Found.Pnp1669.src_first mw xw p b sz c r w w' hb h1 lw
    have s := Found.Pnp1670.sel_first W _ _ d (Nat.lt_of_succ_lt hv) hd
    rw [hhi, ew]; exact ⟨d, s⟩
  · obtain ⟨w'', lw, ew⟩ := hw1 e
    have t := Found.Pnp1669.src_second mw xw p b sz c r w w'' hb h1 lw
    rw [hhi, ew]
    exact Found.Pnp1670.sel_second W _ _ hv t

end Found.Pnp1672

#print axioms Found.Pnp1672.rec_sel
