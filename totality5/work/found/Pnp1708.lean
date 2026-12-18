/-
  T330 piece 1708. found/Pnp1708 -- the honest node values and their reads (route (a)-2, PNP_MAP note 91
  progress 357, completeness step H6s-7i): the honest node layout of the true run puts at node v for
  register r the window low part and high chunk (skLo, skHi of beta r v, Pnp1703), the window length,
  the two claim cells (clmB of cl0, cl1, Pnp1702, Pnp1705) and the padded value table cell (encC of padV
  of nodeV r v, Pnp1700) (hv1 ... hv6). A pointer through bin Lp o at node bits u sits at o + 2^Lp binV u
  (ptr_at). With every pointer cell of the nodes of Vs inside the string (hN) and widths s <= W,
  V + 1 = W, h + h = W, the six cells of register r < T at a node of Vs read back as these values in
  widths s and W (hon_six).

  hv1, hv2, hv3, hv4, hv5, hv6, ptr_at, hon_six.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1706
import found.Pnp1705
import found.Pnp1700
import found.Pnp1415
import found.Pnp1701

namespace Found.Pnp1708

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns strAt binV)
open Found.Pnp1179 (pw)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (nodeV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1385 (bitsW)
open Found.Pnp1653 (putFs)
open Found.Pnp1654 (putAll)
open Found.Pnp1679 (Lay allC MemN DistN)
open Found.Pnp1681 (GapFrom)
open Found.Pnp686 (bin)
open Found.Pnp676 (p2)
open Found.Pnp1698 (nodeLay)
open Found.Pnp1700 (padV)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0 cl1)

section
variable (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h : Nat) (c : Cfg)

def hv1 (r v : Nat) : List Bool := skLo s W (beta mw xw p b (pw 2 s) c r v)
def hv2 (r v : Nat) : List Bool := skHi s W (beta mw xw p b (pw 2 s) c r v)
def hv3 (r v : Nat) : List Bool :=
  bitsW W (((St mw xw p b c v).regs r).length - beta mw xw p b (pw 2 s) c r v)
def hv4 (r v : Nat) : List Bool := clmB V (cl0 mw xw p b (pw 2 s) c v r)
def hv5 (r v : Nat) : List Bool := clmB V (cl1 mw xw p b (pw 2 s) c v r)
def hv6 (r v : Nat) : List Bool := encC (padV h (nodeV mw xw p b (pw 2 s) c r v))
end

theorem ptr_at (Lp o : Nat) (u : List Bool) (ho : o < p2 Lp) : binV (rA (bin Lp o) u) = o + p2 Lp * binV u := by
  rw [Found.Pnp1343.binV_rA, Found.Pnp686.len_bin, Found.Pnp686.val_bin Lp o ho]

theorem hon_six (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s W V h : Nat) (c : Cfg)
    (xs : List (List Bool)) (k n W0 Q0 Lp B T r : Nat) (g : Nat -> Bool) (Vs : List Nat)
    (Fall : List (List Bool)) (jv : List Bool) (vpc vpd : Nat -> List Bool)
    (hs : forall q, q < n -> strAt xs k q =
      some (putAll (allC (p2 Lp) (nodeLay s W B T (hv1 mw xw p b s W c) (hv2 mw xw p b s W c) (hv3 mw xw p b s W c)
        (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd) Vs) (putFs Q0 W0 Fall g) q))
    (hd : DistN Vs) (hg : forall w, MemN w Vs -> GapFrom (p2 Lp) w 0 (nodeLay s W B T (hv1 mw xw p b s W c)
        (hv2 mw xw p b s W c) (hv3 mw xw p b s W c) (hv4 mw xw p b s V c) (hv5 mw xw p b s V c) (hv6 mw xw p b s h c) vpc vpd))
    (hv : MemN (binV jv) Vs) (hr : r < T) (ho : r * B + s + W + W + W + W < p2 Lp)
    (hsW : s <= W) (hV : V + 1 = W) (hh : h + h = W)
    (hlen : forall i, (nodeV mw xw p b (pw 2 s) c r i).length <= h)
    (hN : forall o, o < p2 Lp -> o + p2 Lp * binV jv + W <= n) :
    rdL xs k (binV (rA (bin Lp (r * B)) jv)) s [] = hv1 mw xw p b s W c r (binV jv) /\
    rdL xs k (binV (rA (bin Lp (r * B + s)) jv)) W [] = hv2 mw xw p b s W c r (binV jv) /\
    rdL xs k (binV (rA (bin Lp (r * B + s + W)) jv)) W [] = hv3 mw xw p b s W c r (binV jv) /\
    rdL xs k (binV (rA (bin Lp (r * B + s + W + W)) jv)) W [] = hv4 mw xw p b s V c r (binV jv) /\
    rdL xs k (binV (rA (bin Lp (r * B + s + W + W + W)) jv)) W [] = hv5 mw xw p b s V c r (binV jv) /\
    rdL xs k (binV (rA (bin Lp (r * B + s + W + W + W + W)) jv)) W [] = hv6 mw xw p b s h c r (binV jv) := by
  have l1 : (hv1 mw xw p b s W c r (binV jv)).length = s := Found.Pnp1703.len_skLo _ _ _
  have l2 : (hv2 mw xw p b s W c r (binV jv)).length = W := Found.Pnp1703.len_skHi _ _ _
  have l3 : (hv3 mw xw p b s W c r (binV jv)).length = W := Found.Pnp1385.len_bitsW _ _
  have l4 : (hv4 mw xw p b s V c r (binV jv)).length = W := (Found.Pnp1702.len_clmB V _).trans hV
  have l5 : (hv5 mw xw p b s V c r (binV jv)).length = W := (Found.Pnp1702.len_clmB V _).trans hV
  have l6 : (hv6 mw xw p b s h c r (binV jv)).length = W :=
    (Found.Pnp1700.len_padV h _ (hlen _)).trans hh
  have a5 : r * B + s + W + W + W < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right _ W) ho
  have a4 : r * B + s + W + W < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right _ W) a5
  have a3 : r * B + s + W < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right _ W) a4
  have a2 : r * B + s < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right _ W) a3
  have a1 : r * B < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right _ s) a2
  have bnd := fun (o : Nat) (ho' : o < p2 Lp) (f : List Bool) (hf : f.length <= W) =>
    (show binV (rA (bin Lp o) jv) + f.length <= n by
      rw [ptr_at Lp o jv ho']; exact Nat.le_trans (Nat.add_le_add_left hf _) (hN o ho'))
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := Found.Pnp1706.lay_read_reg xs k n W0 Q0 Lp s W B T r g Vs Fall jv
    (hv1 mw xw p b s W c) (hv2 mw xw p b s W c) (hv3 mw xw p b s W c) (hv4 mw xw p b s V c) (hv5 mw xw p b s V c)
    (hv6 mw xw p b s h c) vpc vpd hs hd hg hv hr ho
    (bnd _ a1 _ (by rw [l1]; exact hsW)) (bnd _ a2 _ (Nat.le_of_eq l2)) (bnd _ a3 _ (Nat.le_of_eq l3))
    (bnd _ a4 _ (Nat.le_of_eq l4)) (bnd _ a5 _ (Nat.le_of_eq l5)) (bnd _ ho _ (Nat.le_of_eq l6))
  have q1 : _ := r1; have q2 : _ := r2; have q3 : _ := r3; have q4 : _ := r4; have q5 : _ := r5; have q6 : _ := r6
  unfold Found.Pnp1706.RdOk at q1 q2 q3 q4 q5 q6
  rw [l1] at q1; rw [l2] at q2; rw [l3] at q3; rw [l4] at q4; rw [l5] at q5; rw [l6] at q6
  exact ⟨q1, q2, q3, q4, q5, q6⟩

end Found.Pnp1708

#print axioms Found.Pnp1708.ptr_at
#print axioms Found.Pnp1708.hon_six
