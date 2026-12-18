/-
  T330 piece 1703. found/Pnp1703 -- honest skeleton cells (route (a)-2, PNP_MAP note 91 progress 352,
  completeness step H6s-7d): the skeleton cell of register r at a node holds the window start st (the
  bottom beta, Pnp1249) split into a low part of s bits and a high chunk of W bits, cut from bitsW
  (s + W) st (skLo, skHi as in tbH of Pnp1387). They have widths s and W (len_skLo, len_skHi); when
  st < 2^(s + W), st = binV low + 2^s binV high (sk_dec, from cell_lo of Pnp1386) and the high chunk is
  the segment index segI (2^s) st (sk_seg, through segI_eq of Pnp713), which is what the window record
  facts src_first and src_second (Pnp1669) speak about.

  skLo, skHi, len_bl, len_skLo, len_skHi, sk_dec, sk_seg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1386
import found.Pnp1373
import found.Pnp713
import found.Pnp101

namespace Found.Pnp1703

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1385 (bitsW)
open Found.Pnp1386 (tkB dpB)

/-- The low part of the window start. -/
def skLo (s W st : Nat) : List Bool := tkB s (bitsW (s + W) st)

/-- The high chunk of the window start. -/
def skHi (s W st : Nat) : List Bool := dpB s (bitsW (s + W) st)

theorem len_bl : forall (a b : List Bool), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_bl a b, Nat.add_right_comm]

theorem len_skLo (s W st : Nat) : (skLo s W st).length = s := by
  apply Found.Pnp1386.len_tkB
  rw [Found.Pnp1385.len_bitsW]; exact Nat.le_add_right s W

theorem len_skHi (s W st : Nat) : (skHi s W st).length = W := by
  have e := congrArg List.length (Found.Pnp1386.tk_dp s (bitsW (s + W) st))
  rw [len_bl, Found.Pnp1385.len_bitsW] at e
  have e' : (tkB s (bitsW (s + W) st)).length = s := len_skLo s W st
  rw [e'] at e
  exact Found.Pnp101.add_cancel_l_eq e

theorem sk_dec (s W st : Nat) (h : st < pw 2 (s + W)) : st = binV (skLo s W st) + pw 2 s * binV (skHi s W st) :=
  (Found.Pnp1386.cell_lo s (s + W) st (Nat.le_add_right s W) h).2

theorem sk_seg (s W st : Nat) (h : st < pw 2 (s + W)) (h1 : 1 <= pw 2 s) :
    Found.Pnp707.segI (pw 2 s) st = binV (skHi s W st) := by
  have d := sk_dec s W st h
  have lt : binV (skLo s W st) < pw 2 s := by
    have q := Found.Pnp1373.binV_lt (skLo s W st)
    rw [len_skLo] at q; exact q
  apply Found.Pnp713.segI_eq (pw 2 s) h1 st
  · have q : binV (skHi s W st) * pw 2 s <= binV (skLo s W st) + pw 2 s * binV (skHi s W st) := by
      rw [Nat.mul_comm]; exact Nat.le_add_left _ _
    exact Nat.le_trans q (Nat.le_of_eq d.symm)
  · have q : binV (skLo s W st) + pw 2 s * binV (skHi s W st) < binV (skHi s W st) * pw 2 s + pw 2 s := by
      rw [Nat.mul_comm (binV (skHi s W st)), Nat.add_comm (pw 2 s * _)]
      exact Nat.add_lt_add_right lt _
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq d) q

#print axioms Found.Pnp1703.len_bl
#print axioms Found.Pnp1703.len_skLo
#print axioms Found.Pnp1703.len_skHi
#print axioms Found.Pnp1703.sk_dec
#print axioms Found.Pnp1703.sk_seg

end Found.Pnp1703
