/-
  ns/GridClamp.lean — T37 goal NS-CN1c-9e2 (clamped grid vertices): the lattice step ns/GridStepA asks for the
  Lipschitz bound hP and the acute bound hacP at every list v of naturals, also outside the box 0 <= v_q <= M.
  The field P'_q(c) is quadratic, so it is used at the clamped vertex cl M v (entries min(v_q, M)) and extended
  linearly outside (next piece). Here: clamping keeps neighbours neighbours and does not move points of the box.
    cl, clv            clamp of a number and of a list (decided by Nat.ble, no choice)
    ble_lt             Nat.ble a M = false ⇒ M < a
    cl_le, cl_self, cl_of_le    cl M a <= M, cl M a <= a, a <= M ⇒ cl M a = a
    cl_nbr             a <= b + 1, b <= a + 1 ⇒ the same for cl M a, cl M b
    at_clv, len_clv    entries and length of the clamped list
  Lean 4 core plus ns/Kuhn3. Proofs by hand.
-/
import ns.Kuhn3

namespace GridClamp
open Kuhn3

def clB : Bool → Nat → Nat → Nat
  | true, a, _ => a
  | false, _, M => M

/-- min(a, M), decided by Nat.ble. -/
def cl (M a : Nat) : Nat := clB (Nat.ble a M) a M

def clv (M : Nat) (v : List Nat) : List Nat := v.map (cl M)

theorem ble_lt (a M : Nat) (h : Nat.ble a M = false) : M < a := by
  cases Nat.lt_or_ge M a with
  | inl l => exact l
  | inr g =>
    have t : Nat.ble a M = true := Nat.ble_eq_true_of_le g
    rw [h] at t
    exact Bool.noConfusion t

theorem cl_t (M a : Nat) (h : Nat.ble a M = true) : cl M a = a := by
  show clB (Nat.ble a M) a M = a
  rw [h]
  rfl

theorem cl_f (M a : Nat) (h : Nat.ble a M = false) : cl M a = M := by
  show clB (Nat.ble a M) a M = M
  rw [h]
  rfl

theorem cl_le (M a : Nat) : cl M a ≤ M := by
  cases hb : Nat.ble a M with
  | true => rw [cl_t M a hb]; exact Nat.le_of_ble_eq_true hb
  | false => rw [cl_f M a hb]; exact Nat.le_refl M

theorem cl_self (M a : Nat) : cl M a ≤ a := by
  cases hb : Nat.ble a M with
  | true => rw [cl_t M a hb]; exact Nat.le_refl a
  | false => rw [cl_f M a hb]; exact Nat.le_of_lt (ble_lt a M hb)

theorem cl_of_le (M a : Nat) (h : a ≤ M) : cl M a = a := cl_t M a (Nat.ble_eq_true_of_le h)

/-- **Clamping keeps neighbours neighbours.** -/
theorem cl_nbr (M a b : Nat) (h1 : a ≤ b + 1) (h2 : b ≤ a + 1) : cl M a ≤ cl M b + 1 ∧ cl M b ≤ cl M a + 1 := by
  cases ha : Nat.ble a M with
  | true =>
    have haM : a ≤ M := Nat.le_of_ble_eq_true ha
    cases hb : Nat.ble b M with
    | true =>
      rw [cl_t M a ha, cl_t M b hb]
      exact And.intro h1 h2
    | false =>
      have hMb : M < b := ble_lt b M hb
      rw [cl_t M a ha, cl_f M b hb]
      exact And.intro (Nat.le_trans haM (Nat.le_succ M)) (Nat.le_trans (Nat.le_succ M) (Nat.le_trans hMb h2))
  | false =>
    have hMa : M < a := ble_lt a M ha
    cases hb : Nat.ble b M with
    | true =>
      have hbM : b ≤ M := Nat.le_of_ble_eq_true hb
      rw [cl_f M a ha, cl_t M b hb]
      exact And.intro (Nat.le_trans (Nat.le_succ M) (Nat.le_trans hMa h1)) (Nat.le_trans hbM (Nat.le_succ M))
    | false =>
      rw [cl_f M a ha, cl_f M b hb]
      exact And.intro (Nat.le_succ M) (Nat.le_succ M)

theorem cl_zero (M : Nat) : cl M 0 = 0 := cl_of_le M 0 (Nat.zero_le M)

theorem at_clv (M : Nat) : ∀ (v : List Nat) (q : Nat), atN (clv M v) q = cl M (atN v q)
  | [], _ => (cl_zero M).symm
  | _ :: _, 0 => rfl
  | _ :: v, q + 1 => at_clv M v q

theorem len_clv (M : Nat) : ∀ v : List Nat, (clv M v).length = v.length
  | [] => rfl
  | _ :: v => congrArg Nat.succ (len_clv M v)

end GridClamp

#print axioms GridClamp.clB
#print axioms GridClamp.cl
#print axioms GridClamp.clv
#print axioms GridClamp.ble_lt
#print axioms GridClamp.cl_t
#print axioms GridClamp.cl_f
#print axioms GridClamp.cl_le
#print axioms GridClamp.cl_self
#print axioms GridClamp.cl_of_le
#print axioms GridClamp.cl_nbr
#print axioms GridClamp.cl_zero
#print axioms GridClamp.at_clv
#print axioms GridClamp.len_clv
