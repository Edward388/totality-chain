/-
  T330 generated piece Sn3572 (gen_seedless.py from found/Nc3572, seedless count of Pnp3613/Pnp3614). found/Sn3572 -- H67 route (i), step 8f-5d-1: the scan state bound is a polynomial.
  The prefix uN has length L (srch_len), and the query field QN has length 2n + 2L + 2N + 2C + 10 with
  C = N (4n + 12) the pair chain of the N points (len_pchain of Pnp2684). So the scan state bound of Pnp3564 is
  bS uN QN (n + 1) = 6L + 8n + 52N + 16 n N + 44 (bS_eq), at most 126 S^2 once n, L, N are at most S and S >= 1 (bS_le).
    * len_uN, len_QN, bS_eq, bS_le.
  CIC dependence: none.
-/
import found.Sn3571
import found.Pnp2684
import found.Pnp2662
import lib.Semi
import found.Sl3585
import found.Sn3567
import found.Pnp3614
namespace Found.Sn3572
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2673 (pairsOf)
open Found.Pnp8 (allBits)
open Found.Sl3564 (bS)
open Found.Sn3568 (psN uN QN)

theorem len_uN (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool) (N : Nat) :
    (uN n L l M c hh g f d N).length = L := by
  show (Found.Pnp2759.srch _ L []).length = L
  rw [Found.Pnp2759.srch_len]; exact Nat.zero_add L

theorem len_psN (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool) (N : Nat) :
    (psN n L l M c hh g f d N).length = N := by
  unfold psN
  rw [Found.Pnp2662.len_iterP]; exact Nat.zero_add N

theorem len_QN (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool) (N : Nat)
    (hd : d.length = n + 1) :
    (QN n L l M c hh g f d N).length =
      (n + 1) + (n + 1) + 2 + (L + L + 2 + (N + N + 2 + (N * (4 * n + 12) + N * (4 * n + 12) + 2 + 0))) := by
  have hm : forall p, List.Mem p (pairsOf f (psN n L l M c hh g f d N)) -> p.1.length = n + 1 :=
    Found.Pnp2684.mem_pairsOf f n _ (fun y hy => by
      have h := Found.Pnp2667.iterP_amin (fun y : List Bool => y.length = n + 1) _ d hd (allBits d.length)
        (fun y hy => by rw [hd] at hy; exact Found.Sn3567.pts_len n y hy) N [] (fun _ h => nomatch h) y hy
      exact h)
  unfold QN Found.Sl3559.qF
  rw [enc_len, enc_len, enc_len, enc_len, Found.Owf147.tr_len, Found.Owf147.tr_len, Found.Owf147.tr_len,
    Found.Pnp2684.len_pchain n _ hm, Found.Pnp2684.len_pairsOf, len_psN]
  rfl

theorem id1 (n L N : Nat) :
    L + L + ((n + 1) + (n + 1) + 2 + (L + L + 2 + (N + N + 2 + (N * (4 * n + 12) + N * (4 * n + 12) + 2 + 0))) +
      ((n + 1) + (n + 1) + 2 + (L + L + 2 + (N + N + 2 + (N * (4 * n + 12) + N * (4 * n + 12) + 2 + 0))))) +
      ((n + 1) + (n + 1)) + ((n + 1) + (n + 1)) + 20 = 6 * L + 8 * n + 52 * N + 16 * (n * N) + 44 := by
  lib_nat

/-- **the scan state bound as a polynomial.** -/
theorem bS_eq (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool) (N : Nat)
    (hd : d.length = n + 1) :
    bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length = 6 * L + 8 * n + 52 * N + 16 * (n * N) + 44 := by
  unfold bS
  rw [len_uN, len_QN n L l M c hh g f d N hd, hd]
  exact id1 n L N

theorem id2 (S : Nat) : 6 * S + 8 * S + 52 * S + 16 * (S * S) + 44 = 66 * S + 16 * (S * S) + 44 := by lib_nat
theorem id3 (S : Nat) : 66 * (S * S) + 16 * (S * S) + 44 * (S * S) = 126 * (S * S) := by lib_nat

/-- **at most 126 S^2.** -/
theorem bS_le (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool) (N S : Nat)
    (hd : d.length = n + 1) (hS : 1 <= S) (hn : n <= S) (hL : L <= S) (hN : N <= S) :
    bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length <= 126 * (S * S) := by
  rw [bS_eq n L l M c hh g f d N hd]
  have h1 : 6 * L + 8 * n + 52 * N + 16 * (n * N) + 44 <= 6 * S + 8 * S + 52 * S + 16 * (S * S) + 44 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 hL) (Nat.mul_le_mul_left 8 hn))
      (Nat.mul_le_mul_left 52 hN)) (Nat.mul_le_mul_left 16 (Nat.mul_le_mul hn hN))) 44
  have hSS : S <= S * S := by
    have h := Nat.mul_le_mul_left S hS
    rw [Nat.mul_one] at h; exact h
  have h1S : 1 <= S * S := Nat.mul_le_mul hS hS
  have h2 : 66 * S + 16 * (S * S) + 44 <= 66 * (S * S) + 16 * (S * S) + 44 * (S * S) :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 66 hSS) _)
      (by have h := Nat.mul_le_mul_left 44 h1S; rw [Nat.mul_one] at h; exact h)
  rw [id2] at h1
  rw [id3] at h2
  exact Nat.le_trans h1 h2

end Found.Sn3572

#print axioms Found.Sn3572.len_uN
#print axioms Found.Sn3572.len_psN
#print axioms Found.Sn3572.len_QN
#print axioms Found.Sn3572.id1
#print axioms Found.Sn3572.bS_eq
#print axioms Found.Sn3572.id2
#print axioms Found.Sn3572.id3
#print axioms Found.Sn3572.bS_le
