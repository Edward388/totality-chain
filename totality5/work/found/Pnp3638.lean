/-
  T330 piece 3638. found/Pnp3638 -- H67 route (i), UConv step u2c: the final test on the length counter.
  refC v = false :: zeros(|v| - 2) ++ [true] is the counter of the power of two with |v| bits (at least 2), and
  tstC v = [beqL v (refC v)] is computed on every string (cf_tstC). On the counter cnt n of Pnp3636: cnt (2 n) =
  false :: cnt n (cnt_dd), cnt (2^j) = zeros j ++ [true] (cnt_pow), so tstC (cnt n) = [true] exactly when n is a
  power of two at least 2 (tst_pow, tst_true), that is exactly when an input of length n has PowLen (tst_pl).
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3637
import found.Owf310
import found.Owf2

namespace Found.Pnp3638
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Owf37 (dp)
open Found.Owf1 (beqL)
open Found.Owf305 (bitv)
open Found.Owf219 (CompF cf_comp cf_ext cf_id)
open Found.Pnp3635 (dd dd_eq pb)
open Found.Pnp3636 (incB valB cnt val_cnt)
open Found.Pnp625 (zs zsF zsF_val)

def refC (v : List Bool) : List Bool := false :: (zsF (dp 2 v) ++ [true])

def tstC (v : List Bool) : List Bool := tr (bitv (beqL v (refC v)))

theorem cf_refC (P : List Bool -> Prop) : CompF P refC := by
  have c2 : CompF P (fun z => dp 2 z) :=
    Found.Owf275.cf_dp2 P (fun _ => tr 2) (fun z => z) (Found.Pnp271.cf_const P (tr 2)) (cf_id P) (fun _ => 2) (fun _ _ => rfl)
  have cZ : CompF P (fun z => zsF (dp 2 z)) := cf_comp P (fun _ => True) _ zsF c2 Found.Pnp625.cf_zsF (fun _ _ => True.intro)
  have cA : CompF P (fun z => zsF (dp 2 z) ++ [true]) := Found.Owf274.cf_app2 P _ _ cZ (Found.Pnp271.cf_const P [true])
  have cB : CompF P (fun z => [false] ++ (zsF (dp 2 z) ++ [true])) := Found.Owf274.cf_app2 P _ _ (Found.Pnp271.cf_const P [false]) cA
  exact cf_ext P _ _ cB (fun _ _ => rfl)

theorem cf_tstC (P : List Bool -> Prop) : CompF P tstC :=
  Found.Owf310.cf_eq2 P (fun z => z) refC (cf_id P) (cf_refC P)

theorem val_zt : forall t : Nat, valB (zs t ++ [true]) = 2 ^ t
  | 0 => rfl
  | t + 1 => by
    show 0 + 2 * valB (zs t ++ [true]) = 2 ^ t * 2
    rw [val_zt t, Nat.zero_add, Nat.mul_comm]

theorem len_zt : forall t : Nat, (zs t ++ [true]).length = t + 1
  | 0 => rfl
  | t + 1 => congrArg Nat.succ (len_zt t)

theorem cnt_dd : forall m : Nat, cnt (dd (m + 1)) = false :: cnt (m + 1)
  | 0 => rfl
  | m + 1 => by
    show incB (incB (cnt (dd (m + 1)))) = false :: incB (cnt (m + 1))
    rw [cnt_dd m]
    rfl

theorem cnt_pow : forall j : Nat, cnt (2 ^ j) = zs j ++ [true]
  | 0 => rfl
  | j + 1 =>
    match Nat.le.dest (Found.Pnp3463.pow_pos1 j) with
    | ⟨p, hp⟩ => by
      have e : 2 ^ (j + 1) = dd (p + 1) := by
        rw [dd_eq, Nat.add_comm p 1, hp]
        rfl
      rw [e, cnt_dd p, Nat.add_comm p 1, hp, cnt_pow j]
      rfl

theorem dp1_zt : forall j : Nat, (dp 1 (zs j ++ [true])).length = j
  | 0 => rfl
  | j + 1 => by
    show (dp 0 (zs j ++ [true])).length = j + 1
    rw [Found.Pnp3637.dp0, len_zt]

theorem ref_pow (j : Nat) : refC (cnt (2 ^ (j + 1))) = cnt (2 ^ (j + 1)) := by
  rw [cnt_pow (j + 1)]
  show false :: (zsF (dp 1 (zs j ++ [true])) ++ [true]) = false :: (zs j ++ [true])
  rw [zsF_val, dp1_zt j]

theorem tst_pow (j : Nat) : tstC (cnt (2 ^ (j + 1))) = [true] := by
  show tr (bitv (beqL (cnt (2 ^ (j + 1))) (refC (cnt (2 ^ (j + 1)))))) = [true]
  rw [ref_pow j, Found.Owf2.beqL_refl]
  rfl

theorem tst_true (n : Nat) (h : tstC (cnt n) = [true]) : Exists fun j => n = 2 ^ (j + 1) := by
  cases hb : beqL (cnt n) (refC (cnt n)) with
  | false =>
    have h' : tr (bitv (beqL (cnt n) (refC (cnt n)))) = [true] := h
    rw [hb] at h'
    exact nomatch h'
  | true =>
    have e := Found.Owf2.beqL_eq _ _ hb
    refine ⟨(dp 2 (cnt n)).length, ?_⟩
    have k : valB (refC (cnt n)) = 2 ^ ((dp 2 (cnt n)).length + 1) := by
      show valB (false :: (zsF (dp 2 (cnt n)) ++ [true])) = 2 ^ ((dp 2 (cnt n)).length + 1)
      rw [zsF_val]
      show 0 + 2 * valB (zs (dp 2 (cnt n)).length ++ [true]) = 2 ^ (dp 2 (cnt n)).length * 2
      rw [val_zt, Nat.zero_add, Nat.mul_comm]
    exact (val_cnt n).symm.trans ((congrArg valB e).trans k)

/-- **the counter test decides the table length.** -/
theorem tst_pl (x : List Bool) : tstC (cnt x.length) = [true] -> Found.Pnp3623.PowLen x := fun h =>
  match tst_true x.length h with
  | ⟨j, hj⟩ => ⟨by rw [hj, Found.Pnp3635.lg_pw], by
      rw [hj]
      show 2 <= 2 ^ j * 2
      exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul 2).symm) (Nat.mul_le_mul_right 2 (Found.Pnp3463.pow_pos1 j))⟩

theorem pl_tst (x : List Bool) (h : Found.Pnp3623.PowLen x) : tstC (cnt x.length) = [true] := by
  cases hL : Found.Pnp2507.lg x.length with
  | zero =>
    have h1 := h.1
    rw [hL] at h1
    have h2 := h.2
    rw [h1] at h2
    exact absurd h2 (Nat.lt_irrefl 1)
  | succ j =>
    have h1 := h.1
    rw [hL] at h1
    rw [h1]
    exact tst_pow j

end Found.Pnp3638

#print axioms Found.Pnp3638.cf_refC
#print axioms Found.Pnp3638.cf_tstC
#print axioms Found.Pnp3638.val_zt
#print axioms Found.Pnp3638.len_zt
#print axioms Found.Pnp3638.cnt_dd
#print axioms Found.Pnp3638.cnt_pow
#print axioms Found.Pnp3638.dp1_zt
#print axioms Found.Pnp3638.ref_pow
#print axioms Found.Pnp3638.tst_pow
#print axioms Found.Pnp3638.tst_true
#print axioms Found.Pnp3638.tst_pl
#print axioms Found.Pnp3638.pl_tst
