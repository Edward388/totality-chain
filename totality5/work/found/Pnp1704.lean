/-
  T330 piece 1704. found/Pnp1704 -- the record facts on honest skeleton cells (route (a)-2, PNP_MAP note
  91 progress 353, completeness step H6s-7e): with the high chunks skHi (Pnp1703) of window starts below
  2^(s + W), the source fact src_first (Pnp1669: the first source segment index is the own one or one
  below) gives the hypothesis h0 of recs_all (Pnp1676) (rec_h0), and the three cases of src_second (the
  second source segment index is one above, the same, or one below) give h1 (rec_h1). The window length
  hgt - (hgt - z) of the skeleton skN (Pnp750) is at most z (win_le), which gives hL.

  sub_self', sub_le0, win_le, rec_h0, rec_h1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1703
import found.Pnp1378
import found.Pnp1372
import found.Pnp1449
import found.Pnp1316

namespace Found.Pnp1704

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1372 (bitN)
open Found.Pnp1371 (incB)
open Found.Pnp1703 (skHi)

theorem sub_self' : forall n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => (Nat.succ_sub_succ n n).trans (sub_self' n)

theorem sub_le0 : forall (a b : Nat), a <= b -> a - b = 0
  | 0, b, _ => Nat.zero_sub b
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => (Nat.succ_sub_succ a b).trans (sub_le0 a b (Nat.le_of_succ_le_succ h))

theorem win_le : forall (h z : Nat), h - (h - z) <= z
  | h, 0 => by rw [Nat.sub_zero, sub_self']; exact Nat.le_refl _
  | 0, z + 1 => by rw [Nat.zero_sub]; exact Nat.zero_le _
  | h + 1, z + 1 => by
    rw [Nat.succ_sub_succ]
    cases Nat.lt_or_ge h z with
    | inl l =>
      have e : h - z = 0 := sub_le0 h z (Nat.le_of_lt l)
      rw [e, Nat.sub_zero]; exact Nat.succ_le_succ (Nat.le_of_lt l)
    | inr g =>
      obtain ⟨d, hd⟩ := Found.Pnp1449.le_ex g
      rw [hd, Found.Pnp1316.add_sub_l]
      have e : z + d + 1 = d + (z + 1) := by rw [Nat.add_right_comm, Nat.add_comm]
      rw [e, Found.Pnp1316.add_sub_l]; exact Nat.le_refl _

theorem rec_h0 (s W st st0 : Nat) (d : Bool) (h : st < pw 2 (s + W)) (h0 : st0 < pw 2 (s + W)) (h1 : 1 <= pw 2 s)
    (e : Found.Pnp707.segI (pw 2 s) st0 + bitN d = Found.Pnp707.segI (pw 2 s) st) :
    (skHi s W st).length = (skHi s W st0).length /\ binV (skHi s W st) = binV (skHi s W st0) + bitN d := by
  refine ⟨(Found.Pnp1703.len_skHi s W st).trans (Found.Pnp1703.len_skHi s W st0).symm, ?_⟩
  rw [<- Found.Pnp1703.sk_seg s W st h h1, <- Found.Pnp1703.sk_seg s W st0 h0 h1]
  exact e.symm

theorem rec_h1 (s W st st1 : Nat) (h : st < pw 2 (s + W)) (h0 : st1 < pw 2 (s + W)) (h1 : 1 <= pw 2 s)
    (e : Found.Pnp707.segI (pw 2 s) st1 = Found.Pnp707.segI (pw 2 s) st + 1 \/
      Found.Pnp707.segI (pw 2 s) st1 = Found.Pnp707.segI (pw 2 s) st \/
      Found.Pnp707.segI (pw 2 s) st1 + 1 = Found.Pnp707.segI (pw 2 s) st) :
    (Exists fun d => (skHi s W st1).length = (skHi s W st).length /\
      binV (skHi s W st1) = binV (skHi s W st) + bitN (!d)) \/ incB (skHi s W st1) (skHi s W st) = true := by
  have ln : (skHi s W st1).length = (skHi s W st).length :=
    (Found.Pnp1703.len_skHi s W st1).trans (Found.Pnp1703.len_skHi s W st).symm
  rw [Found.Pnp1703.sk_seg s W st h h1, Found.Pnp1703.sk_seg s W st1 h0 h1] at e
  cases e with
  | inl a => exact Or.inl ⟨false, ln, a⟩
  | inr b =>
    cases b with
    | inl a => exact Or.inl ⟨true, ln, a⟩
    | inr c => exact Or.inr (Found.Pnp1378.incB_comp _ _ ln.symm c.symm)

end Found.Pnp1704

#print axioms Found.Pnp1704.sub_self'
#print axioms Found.Pnp1704.sub_le0
#print axioms Found.Pnp1704.win_le
#print axioms Found.Pnp1704.rec_h0
#print axioms Found.Pnp1704.rec_h1
