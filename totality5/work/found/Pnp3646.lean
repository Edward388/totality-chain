/-
  T330 piece 3646. found/Pnp3646 -- H67 route (i), UConv step u2g: the promise and the corrected uniform gap lower
  bounds are the same statement.
  A uniform decider within TB c = (N + 2)(lg N + 2)^c is on tables (N = 2^lg N >= 2, so lg N >= 1) a promise decider
  within N (lg N + 1)^(2c + 1) (tb_le, udecP_of_T), so LBgapP k gives LBgapU2 k; conversely uconv2 (Pnp3645) turns a
  promise decider into a uniform one, so LBgapU2 k gives LBgapP k (lbgap_iff). Both stay theorem hypotheses only.
    * lg_pos, add2_le, l2_le, powsq, tb_le, udecP_of_T, lbgapU2_of_P, lbgapP_of_U2, lbgap_iff.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3645
import lib.Semi

namespace Found.Pnp3646
set_option autoImplicit false
open Found.Pnp2507 (lg)
open Found.Pnp3623 (UDecP LBgapP)
open Found.Pnp3642 (TB LBgapU2)
open Found.Pnp2941 (UDecT)

theorem lg_pos (n : Nat) (h1 : n = 2 ^ lg n) (h2 : 2 <= n) : 1 <= lg n := by
  cases hL : lg n with
  | zero =>
    rw [hL] at h1
    rw [h1] at h2
    exact absurd h2 (Nat.not_succ_le_self 1)
  | succ l => exact Nat.succ_le_succ (Nat.zero_le l)

theorem add2_le (n L : Nat) (hL : 1 <= L) (hn : 2 <= n) : n + 2 <= n * (L + 1) := by
  have e : n * 2 = n + n := by lib_nat
  have h : n * 2 <= n * (L + 1) := Nat.mul_le_mul_left n (Nat.succ_le_succ hL)
  rw [e] at h
  exact Nat.le_trans (Nat.add_le_add_left hn n) h

theorem l2_le (L : Nat) (hL : 1 <= L) : L + 2 <= (L + 1) * (L + 1) := by
  have e : (L + 1) * (L + 1) = (L + 1 + L) + L * L := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_left hL (L + 1)) (Nat.le_add_right _ _)

theorem powsq (a : Nat) : forall c : Nat, (a * a) ^ c * a = a ^ (2 * c + 1)
  | 0 => rfl
  | c + 1 => by
    have e : forall X : Nat, X * (a * a) * a = X * a * a * a := fun X => by lib_nat
    show (a * a) ^ c * (a * a) * a = a ^ (2 * c + 1) * a * a
    rw [e, powsq a c]

/-- **on tables, TB c is at most N (lg N + 1)^(2c + 1).** -/
theorem tb_le (n c : Nat) (h1 : n = 2 ^ lg n) (h2 : 2 <= n) : TB c n <= n * (lg n + 1) ^ (2 * c + 1) := by
  have hL := lg_pos n h1 h2
  have e : forall X : Nat, n * (lg n + 1) * X = n * (X * (lg n + 1)) := fun X => by lib_nat
  have h : TB c n <= n * (lg n + 1) * ((lg n + 1) * (lg n + 1)) ^ c :=
    Nat.mul_le_mul (add2_le n (lg n) hL h2) (Found.Pnp2670.pow_mono _ _ (l2_le (lg n) hL) c)
  rw [e, powsq] at h
  exact h

theorem udecP_of_T (Y No : List Bool -> Prop) (c : Nat) (h : UDecT Y No (TB c)) :
    UDecP Y No (fun N => N * (lg N + 1) ^ (2 * c + 1)) :=
  match h with
  | ⟨D, hD⟩ => ⟨D, fun x hx =>
    match hD x with
    | ⟨N, y, hN, r⟩ => ⟨N, y, Nat.le_trans hN (tb_le x.length c hx.1 hx.2), r⟩⟩

theorem lbgapU2_of_P (k : Nat) (h : LBgapP k) : LBgapU2 k := fun K c d => h K (2 * c + 1) (udecP_of_T _ _ c d)

theorem lbgapP_of_U2 (k : Nat) (h : LBgapU2 k) : LBgapP k := fun K c d =>
  match Found.Pnp3645.uconv2 k K c d with
  | ⟨c', d'⟩ => h K c' d'

/-- **the corrected uniform and the promise gap lower bounds are equivalent.** -/
theorem lbgap_iff (k : Nat) : LBgapU2 k <-> LBgapP k := ⟨lbgapP_of_U2 k, lbgapU2_of_P k⟩

end Found.Pnp3646

#print axioms Found.Pnp3646.lg_pos
#print axioms Found.Pnp3646.add2_le
#print axioms Found.Pnp3646.l2_le
#print axioms Found.Pnp3646.powsq
#print axioms Found.Pnp3646.tb_le
#print axioms Found.Pnp3646.udecP_of_T
#print axioms Found.Pnp3646.lbgapU2_of_P
#print axioms Found.Pnp3646.lbgapP_of_U2
#print axioms Found.Pnp3646.lbgap_iff
