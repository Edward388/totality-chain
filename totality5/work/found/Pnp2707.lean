/-
  T330 piece 2707. found/Pnp2707 -- H67 path (i), piece K6f-11: comparing two counts on unary wires.
  A round keeps the candidate with the least count (Pnp2636.aminA keeps b when A b <= A y). On the circuit the
  count of a candidate is unary: wire j says Nat.ble j c (Pnp2702). leF ub uy M is the formula
  AND over j = 1..M of (not ub j or uy j); when ub j and uy j carry Nat.ble j cb and Nat.ble j cy and cb <= M it
  equals Nat.ble cb cy (leF_val). It has at most 3 M gates (gates_leF) and reads only the given wires (rb_leF).
    * impB, impB_true, impB_le, leF, ev_leF, leF_val, gates_leF, rb_leF.
  CIC dependence: none.
-/
import found.Pnp2706
namespace Found.Pnp2707
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp2696 (V RB)

/-- AND over j = 1..M of (j <= cb implies j <= cy). -/
def impB (cb cy : Nat) : Nat -> Bool
  | 0 => true
  | M + 1 => impB cb cy M && (!Nat.ble (M + 1) cb || Nat.ble (M + 1) cy)

theorem impB_true (cb cy : Nat) : forall M, impB cb cy M = true -> forall j, 1 ≤ j -> j ≤ M -> j ≤ cb -> j ≤ cy
  | 0, _, j, h1, hM, _ => absurd (Nat.le_trans h1 hM) (Nat.not_succ_le_zero 0)
  | M + 1, h, j, h1, hM, hb => by
    have h' : (impB cb cy M && (!Nat.ble (M + 1) cb || Nat.ble (M + 1) cy)) = true := h
    cases e1 : impB cb cy M with
    | false => rw [e1] at h'; exact Bool.noConfusion h'
    | true =>
      rw [e1] at h'
      cases Nat.lt_or_ge j (M + 1) with
      | inl hl => exact impB_true cb cy M e1 j h1 (Nat.le_of_lt_succ hl) hb
      | inr hg =>
        have ej : j = M + 1 := Nat.le_antisymm hM hg
        rw [ej] at hb
        rw [ej]
        have hb' : Nat.ble (M + 1) cb = true := Nat.ble_eq_true_of_le hb
        rw [hb'] at h'
        exact Nat.le_of_ble_eq_true h'

theorem impB_of (cb cy : Nat) (hle : cb ≤ cy) : forall M, impB cb cy M = true
  | 0 => rfl
  | M + 1 => by
    show (impB cb cy M && (!Nat.ble (M + 1) cb || Nat.ble (M + 1) cy)) = true
    rw [impB_of cb cy hle M]
    cases e : Nat.ble (M + 1) cb with
    | false => rfl
    | true =>
      rw [Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true e) hle)]
      rfl

theorem impB_le (cb cy M : Nat) (hM : cb ≤ M) : impB cb cy M = Nat.ble cb cy := by
  cases e : Nat.ble cb cy with
  | true => exact impB_of cb cy (Nat.le_of_ble_eq_true e) M
  | false =>
    cases ei : impB cb cy M with
    | false => rfl
    | true =>
      cases cb with
      | zero => exact absurd (Nat.ble_eq_true_of_le (Nat.zero_le cy)) (by rw [e]; exact Bool.noConfusion)
      | succ c =>
        have h := impB_true (c + 1) cy M ei (c + 1) (Nat.succ_le_succ (Nat.zero_le c)) hM (Nat.le_refl _)
        rw [Nat.ble_eq_true_of_le h] at e
        exact Bool.noConfusion e

/-- The comparison formula. -/
def leF (ub uy : Nat -> V) : Nat -> V
  | 0 => FmV.cst true
  | M + 1 => FmV.and (leF ub uy M) (FmV.or (FmV.neg (ub (M + 1))) (uy (M + 1)))

theorem ev_leF (a : Sum Nat Nat -> Bool) (ub uy : Nat -> V) (cb cy : Nat)
    (hb : forall j, evV a (ub j) = Nat.ble j cb) (hy : forall j, evV a (uy j) = Nat.ble j cy) :
    forall M, evV a (leF ub uy M) = impB cb cy M
  | 0 => rfl
  | M + 1 => by
    show (evV a (leF ub uy M) && (!evV a (ub (M + 1)) || evV a (uy (M + 1)))) = _
    rw [ev_leF a ub uy cb cy hb hy M, hb, hy]
    rfl

/-- **The comparison formula computes cb <= cy.** -/
theorem leF_val (a : Sum Nat Nat -> Bool) (ub uy : Nat -> V) (cb cy M : Nat) (hM : cb ≤ M)
    (hb : forall j, evV a (ub j) = Nat.ble j cb) (hy : forall j, evV a (uy j) = Nat.ble j cy) :
    evV a (leF ub uy M) = Nat.ble cb cy := by
  rw [ev_leF a ub uy cb cy hb hy M, impB_le cb cy M hM]

theorem gates_leF (ub uy : Nat -> V) (hb : forall j, gatesV (ub j) = 0) (hy : forall j, gatesV (uy j) = 0) :
    forall M, gatesV (leF ub uy M) ≤ 3 * M
  | 0 => Nat.zero_le _
  | M + 1 => by
    show gatesV (leF ub uy M) + (gatesV (ub (M + 1)) + gatesV (uy (M + 1)) + 1) + 1 ≤ 3 * (M + 1)
    rw [hb, hy]
    have e : 3 * (M + 1) = 3 * M + 1 + 1 + 1 := by lib_nat
    rw [e]
    exact Nat.le_succ_of_le (Nat.succ_le_succ (Nat.succ_le_succ (gates_leF ub uy hb hy M)))

theorem rb_leF (K : Nat) (ub uy : Nat -> V) (hb : forall j, RB K (ub j)) (hy : forall j, RB K (uy j)) :
    forall M, RB K (leF ub uy M)
  | 0 => True.intro
  | M + 1 => ⟨rb_leF K ub uy hb hy M, ⟨hb (M + 1), hy (M + 1)⟩⟩

end Found.Pnp2707

#print axioms Found.Pnp2707.impB_true
#print axioms Found.Pnp2707.impB_of
#print axioms Found.Pnp2707.impB_le
#print axioms Found.Pnp2707.ev_leF
#print axioms Found.Pnp2707.leF_val
#print axioms Found.Pnp2707.gates_leF
#print axioms Found.Pnp2707.rb_leF
