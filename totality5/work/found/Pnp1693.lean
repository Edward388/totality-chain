/-
  T330 piece 1693. found/Pnp1693 -- the honest readout pre-check conditions (route (a)-2, PNP_MAP note
  91 progress 342, completeness step H6r-2): coRd_place (Pnp1683) asks (hf) that the count field equal
  the window low cell and, with the flag on, (ho) that the skip field o satisfy o + 2^s hi_src = 2^s hi
  for the high chunk cells of the source and of the window. With segment size sz = 2^s, the honest low
  cell bitsW s n and count field bitsW W n give hf (co_hf); the honest skip field bitsW W k with
  lowS_w' + k = lowS_w, lowS = segI * sz, and high chunk cells bitsW W of the segment indices give ho
  (co_ho).

  co_hf, co_ho.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1385

namespace Found.Pnp1693

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1385 (bitsW binV_bitsW)

theorem co_hf (s W n : Nat) (hs : n < pw 2 s) (hW : n < pw 2 W) : binV (bitsW W n) = binV (bitsW s n) := by
  rw [binV_bitsW W n hW, binV_bitsW s n hs]

theorem co_ho (s W k a h : Nat) (hk : k < pw 2 W) (ha : a < pw 2 W) (hh : h < pw 2 W)
    (e : a * pw 2 s + k = h * pw 2 s) :
    binV (bitsW W k) + pw 2 s * binV (bitsW W a) = pw 2 s * binV (bitsW W h) := by
  rw [binV_bitsW W k hk, binV_bitsW W a ha, binV_bitsW W h hh, Nat.mul_comm (pw 2 s) a, Nat.mul_comm (pw 2 s) h,
    Nat.add_comm]
  exact e

end Found.Pnp1693

#print axioms Found.Pnp1693.co_hf
#print axioms Found.Pnp1693.co_ho
