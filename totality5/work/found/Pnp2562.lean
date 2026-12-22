/-
  T330 piece 2562. found/Pnp2562 -- W53 attack (d), step D1: a function on 0..m with period 3 and with a period P
  prime to 3 (P + 2 <= m) is constant (per_const). Used later as: a symmetric function of a Hamming weight that is a
  MOD_3 function and also has the power-of-two period forced by a low F_2 degree (Lucas) must be constant.
    * r3, iter3, step1, low_const, per_const.
  CIC dependence: none.
-/
import lib.ModN
import lib.Semi
namespace Found.Pnp2562
set_option autoImplicit false
open LibMod (md dv)

theorem r3 : forall r : Nat, r < 3 -> r ≠ 0 -> r = 1 \/ r = 2
  | 0, _, h => absurd rfl h
  | 1, _, _ => Or.inl rfl
  | 2, _, _ => Or.inr rfl
  | _ + 3, h, _ => absurd h (fun q => Nat.not_succ_le_self 3 (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left 3 _)) q))

section
variable (f : Nat -> Bool) (m : Nat) (h3 : forall w, w + 3 ≤ m -> f (w + 3) = f w)
include h3

theorem iter3 : forall (q w : Nat), w + 3 * q ≤ m -> f (w + 3 * q) = f w
  | 0, _, _ => rfl
  | q + 1, w, h => by
    have e : w + 3 * (q + 1) = (w + 3 * q) + 3 := by lib_nat
    rw [e] at h
    rw [e, h3 _ h]
    exact iter3 q w (Nat.le_trans (Nat.le_add_right _ 3) h)

variable (P : Nat) (hP : forall w, w + P ≤ m -> f (w + P) = f w) (hP3 : md 3 P ≠ 0)
include hP hP3

theorem step1 (w : Nat) (hw : w + P + 1 ≤ m) : f (w + 1) = f w := by
  have sp := LibMod.spec 3 P
  cases r3 (md 3 P) (LibMod.md_lt (Nat.zero_lt_succ 2) P) hP3 with
  | inl e1 =>
    rw [e1] at sp
    have e : w + P = (w + 1) + 3 * dv 3 P := by
      rw [show w + P = w + (3 * dv 3 P + 1) from congrArg (fun z => w + z) sp]; lib_nat
    have a1 := hP w (Nat.le_trans (Nat.le_add_right _ 1) hw)
    rw [e, iter3 f m h3 (dv 3 P) (w + 1) (by rw [<- e]; exact Nat.le_trans (Nat.le_add_right _ 1) hw)] at a1
    exact a1
  | inr e2 =>
    rw [e2] at sp
    have e : (w + 1) + P = (w + 3) + 3 * dv 3 P := by
      rw [show (w + 1) + P = (w + 1) + (3 * dv 3 P + 2) from congrArg (fun z => (w + 1) + z) sp]; lib_nat
    have a1 := hP (w + 1) (by rw [Nat.add_right_comm]; exact hw)
    have hle : (w + 3) + 3 * dv 3 P ≤ m := by rw [<- e, Nat.add_right_comm]; exact hw
    rw [e, iter3 f m h3 (dv 3 P) (w + 3) hle] at a1
    have hw3 : w + 3 ≤ m := Nat.le_trans (Nat.le_add_right _ _) hle
    rw [h3 w hw3] at a1
    exact a1.symm

theorem low_const : forall k : Nat, k + P ≤ m -> f k = f 0
  | 0, _ => rfl
  | k + 1, h => by
    rw [step1 f m h3 P hP hP3 k (by rw [Nat.add_right_comm]; exact h)]
    exact low_const k (Nat.le_trans (by rw [Nat.add_right_comm]; exact Nat.le_add_right _ 1) h)

/-- **Period 3 and a period prime to 3 make a function on 0..m constant.** -/
theorem per_const (hm : P + 2 ≤ m) (w : Nat) (hw : w ≤ m) : f w = f 0 := by
  have sp := LibMod.spec 3 w
  have hr : md 3 w ≤ 2 := Nat.le_of_lt_succ (LibMod.md_lt (Nat.zero_lt_succ 2) w)
  have e : w = md 3 w + 3 * dv 3 w := by rw [Nat.add_comm]; exact sp
  have hw' : md 3 w + 3 * dv 3 w ≤ m := by rw [<- e]; exact hw
  rw [e, iter3 f m h3 (dv 3 w) (md 3 w) hw']
  exact low_const f m h3 P hP hP3 (md 3 w)
    (Nat.le_trans (by rw [Nat.add_comm]; exact Nat.add_le_add_left hr P) hm)

end

end Found.Pnp2562

#print axioms Found.Pnp2562.r3
#print axioms Found.Pnp2562.iter3
#print axioms Found.Pnp2562.step1
#print axioms Found.Pnp2562.low_const
#print axioms Found.Pnp2562.per_const
