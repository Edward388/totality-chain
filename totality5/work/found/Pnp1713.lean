/-
  T330 piece 1713. found/Pnp1713 -- the readout check of the true run on honest values (route (a)-2,
  PNP_MAP note 91 progress 362, completeness step H6s-8b): the readout count is the low part of the
  window start (binV of hv1, Pnp1708) and the readout skip is kk = 2^s (segI beta w - segI beta w0) for
  the claimed node w0 = cn of the first claim (Pnp1709). With a claim, src_first gives the difference
  bitN d of the segment indices, lowS w0 + kk = lowS w and lowS w + count = beta w (sk_dec, sk_seg of
  Pnp1703), so readout_pad (Pnp1701) passes against the padded value table of w0 (ro_some); with no
  claim and empty initial registers the window starts at a segment boundary (none_low, Pnp1689), so the
  count is 0, the readout check does not look at the source list (cmpC 0 is true), and readout_none
  passes (ro_none). ro_check joins both cases; skip_eq gives the pre-check skip equation for a claim.

  kk, sub_bit, low_zero, ro_some, ro_none, ro_check, skip_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1711
import found.Pnp1689

namespace Found.Pnp1713

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp671 (bot)
open Found.Pnp707 (segI)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS nodeV)
open Found.Pnp1318 (dropC)
open Found.Pnp1346 (okCP)
open Found.Pnp1372 (bitN)
open Found.Pnp1700 (padV)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0)
open Found.Pnp1708 (hv1 hv2)
open Found.Pnp1709 (cn)

/-- The honest readout skip. -/
def kk (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s : Nat) (c : Cfg) (r v : Nat) : Nat :=
  pw 2 s * (segI (pw 2 s) (beta mw xw p b (pw 2 s) c r v) -
    segI (pw 2 s) (beta mw xw p b (pw 2 s) c r (cn (cl0 mw xw p b (pw 2 s) c v r))))

theorem sub_bit (a e x : Nat) (h : a + e = x) : x - a = e := by rw [<- h]; exact Found.Pnp1316.add_sub_l a e

theorem low_zero (lo hi z : Nat) (h : hi * z = lo + z * hi) : lo = 0 := by
  rw [Nat.mul_comm hi z] at h
  have h' : z * hi + 0 = z * hi + lo := by rw [Nat.add_zero, Nat.add_comm]; exact h
  exact (Found.Pnp101.add_cancel_l_eq h').symm

theorem ro_some (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W h : Nat) (c : Cfg) (r v w0 : Nat)
    (u : List Bool) (hsz : mw + b <= pw 2 s) (h1 : 1 <= pw 2 s) (hB : beta mw xw p b (pw 2 s) c r v < pw 2 (s + W))
    (hR : (St mw xw p b c (v + 1)).regs r = u ++ bot (pw 2 s) ((St mw xw p b c v).regs r))
    (hw : cl0 mw xw p b (pw 2 s) c v r = some w0) :
    okCP (binV (hv1 mw xw p b s W c r v)) (dropC (kk mw xw p b s c r v) (padV h (nodeV mw xw p b (pw 2 s) c r w0)))
      (padV h (nodeV mw xw p b (pw 2 s) c r v)) u = true := by
  have hb : b <= pw 2 s := Nat.le_trans (Nat.le_add_left b mw) hsz
  obtain ⟨d, hd⟩ := Found.Pnp1669.src_first mw xw p b (pw 2 s) c r v w0 hb h1 hw
  have ek : kk mw xw p b s c r v = pw 2 s * bitN d := by
    show pw 2 s * (_ - segI (pw 2 s) (beta mw xw p b (pw 2 s) c r (cn (cl0 mw xw p b (pw 2 s) c v r)))) = _
    rw [hw]; show pw 2 s * (_ - segI (pw 2 s) (beta mw xw p b (pw 2 s) c r w0)) = _
    rw [sub_bit _ _ _ hd]
  rw [ek]
  apply Found.Pnp1701.readout_pad mw xw p b (pw 2 s) hsz h1 c r v w0 _ _ _ h u hR
  · show segI (pw 2 s) (beta mw xw p b (pw 2 s) c r v) * pw 2 s + binV (skLo s W (beta mw xw p b (pw 2 s) c r v)) = _
    have dc := Found.Pnp1703.sk_dec s W _ hB
    rw [<- Found.Pnp1703.sk_seg s W _ hB h1] at dc
    rw [Nat.mul_comm, Nat.add_comm]; exact dc.symm
  · exact hw
  · show segI (pw 2 s) (beta mw xw p b (pw 2 s) c r w0) * pw 2 s + pw 2 s * bitN d =
      segI (pw 2 s) (beta mw xw p b (pw 2 s) c r v) * pw 2 s
    rw [<- hd]
    generalize segI (pw 2 s) (beta mw xw p b (pw 2 s) c r w0) = A
    generalize pw 2 s = Z
    generalize bitN d = E
    lib_nat

theorem ro_none (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W h : Nat) (c : Cfg) (r v : Nat)
    (u : List Bool) (hsz : mw + b <= pw 2 s) (h1 : 1 <= pw 2 s) (hB : beta mw xw p b (pw 2 s) c r v < pw 2 (s + W))
    (h0 : c.regs r = []) (L : List (Option Bool)) (k : Nat)
    (hR : (St mw xw p b c (v + 1)).regs r = u ++ bot (pw 2 s) ((St mw xw p b c v).regs r))
    (hw : cl0 mw xw p b (pw 2 s) c v r = none) :
    okCP (binV (hv1 mw xw p b s W c r v)) (dropC k L) (padV h (nodeV mw xw p b (pw 2 s) c r v)) u = true := by
  have nl := Found.Pnp1689.none_low mw xw p b (pw 2 s) hsz h1 c r v h0 hw
  have dc := Found.Pnp1703.sk_dec s W _ hB
  rw [<- Found.Pnp1703.sk_seg s W _ hB h1] at dc
  have z : binV (skLo s W (beta mw xw p b (pw 2 s) c r v)) = 0 :=
    low_zero _ _ _ (nl.trans dc)
  show okCP (binV (skLo s W (beta mw xw p b (pw 2 s) c r v))) _ _ u = true
  rw [z]
  exact Found.Pnp1689.readout_none mw xw p b (pw 2 s) hsz h1 c r v k (h - (nodeV mw xw p b (pw 2 s) c r v).length) u h0 hR hw

theorem ro_check (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W h : Nat) (c : Cfg) (r v : Nat)
    (u : List Bool) (hsz : mw + b <= pw 2 s) (h1 : 1 <= pw 2 s) (hB : beta mw xw p b (pw 2 s) c r v < pw 2 (s + W))
    (h0 : c.regs r = [])
    (hR : (St mw xw p b c (v + 1)).regs r = u ++ bot (pw 2 s) ((St mw xw p b c v).regs r)) :
    okCP (binV (hv1 mw xw p b s W c r v))
      (dropC (kk mw xw p b s c r v) (padV h (nodeV mw xw p b (pw 2 s) c r (cn (cl0 mw xw p b (pw 2 s) c v r)))))
      (padV h (nodeV mw xw p b (pw 2 s) c r v)) u = true := by
  cases e : cl0 mw xw p b (pw 2 s) c v r with
  | none => exact ro_none mw xw p b s W h c r v u hsz h1 hB h0 _ _ hR e
  | some w0 =>
    show okCP _ (dropC (kk mw xw p b s c r v) (padV h (nodeV mw xw p b (pw 2 s) c r w0))) _ u = true
    exact ro_some mw xw p b s W h c r v w0 u hsz h1 hB hR e

theorem skip_eq (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W : Nat) (c : Cfg) (r v w0 : Nat)
    (hb : b <= pw 2 s) (h1 : 1 <= pw 2 s) (hB : forall x, beta mw xw p b (pw 2 s) c r x < pw 2 (s + W))
    (hw : cl0 mw xw p b (pw 2 s) c v r = some w0) :
    kk mw xw p b s c r v + pw 2 s * binV (hv2 mw xw p b s W c r w0) = pw 2 s * binV (hv2 mw xw p b s W c r v) := by
  obtain ⟨d, hd⟩ := Found.Pnp1669.src_first mw xw p b (pw 2 s) c r v w0 hb h1 hw
  show pw 2 s * (_ - segI (pw 2 s) (beta mw xw p b (pw 2 s) c r (cn (cl0 mw xw p b (pw 2 s) c v r)))) +
    pw 2 s * binV (skHi s W (beta mw xw p b (pw 2 s) c r w0)) = pw 2 s * binV (skHi s W (beta mw xw p b (pw 2 s) c r v))
  rw [hw, <- Found.Pnp1703.sk_seg s W _ (hB w0) h1, <- Found.Pnp1703.sk_seg s W _ (hB v) h1]
  show pw 2 s * (_ - segI (pw 2 s) (beta mw xw p b (pw 2 s) c r w0)) + _ = _
  rw [sub_bit _ _ _ hd, <- hd]
  generalize segI (pw 2 s) (beta mw xw p b (pw 2 s) c r w0) = A
  generalize pw 2 s = Z
  generalize bitN d = E
  lib_nat

end Found.Pnp1713

#print axioms Found.Pnp1713.sub_bit
#print axioms Found.Pnp1713.low_zero
#print axioms Found.Pnp1713.ro_some
#print axioms Found.Pnp1713.ro_none
#print axioms Found.Pnp1713.ro_check
#print axioms Found.Pnp1713.skip_eq
