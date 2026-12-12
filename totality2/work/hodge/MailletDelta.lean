/-
  hodge/MailletDelta.lean — T41 (goal G529e2 d2): the hypothesis hΔ of MailletNeg.pairs_of_bal_neg from an h² sign
  table in place of MailletBridge.deltaOK (h²·q dot products). For p = h + h + 1 and 0 < y < p,
    dRow_eq   Σ_{x<h} F_p(t(x + 1)) ([x + 1 = y] − [p − (x + 1) = y]) = F_p(t y),
  given F_p(t(p − (r + 1))) = −F_p(t(r + 1)) for r < h (one row of the table). Only one index x contributes:
  x = y − 1 when y ≤ h, x = p − y − 1 when y > h.
  Lean 4 core plus hodge/MailletNeg, hand proofs, no axioms.
-/
import hodge.MailletNeg

namespace MailletDelta
open LibInt NegCyc NegKernel

theorem beq_false' {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (ReindexSum.beq_true _ _ e) h

theorem add_sub_cancel' (a : Nat) : ∀ b, (a + b) - b = a
  | 0 => rfl
  | b + 1 => (Nat.succ_sub_succ (a + b) b).trans (add_sub_cancel' a b)

theorem add_left_cancel' : ∀ n m k : Nat, n + m = n + k → m = k
  | 0, m, k, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | n + 1, m, k, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_left_cancel' n m k (Nat.succ.inj h)

theorem isum_zero_of (f : Nat → Int) (n : Nat) (h : ∀ x, x < n → f x = 0) : isum f n = 0 :=
  (isum_congr_lt f (fun _ => 0 * 1) n (fun x hx => (h x hx).trans (by lib_int))).trans (isum_zero (fun _ => 1) n)

theorem s1_single (f : Nat → Int) (h y' : Nat) (hy : y' < h) :
    isum (fun x => f x * MailletBridge.ind (Nat.beq (x + 1) (y' + 1))) h = f y' := by
  rw [isum_single _ y' h hy (fun x _ hx => by
    show f x * MailletBridge.ind (Nat.beq (x + 1) (y' + 1)) = 0
    rw [beq_false' (fun e => hx (Nat.succ.inj e))]
    show f x * 0 = 0
    lib_int)]
  show f y' * MailletBridge.ind (Nat.beq (y' + 1) (y' + 1)) = f y'
  rw [MailletBridge.beq_refl]
  show f y' * 1 = f y'
  lib_int

theorem s1_zero (f : Nat → Int) (h y : Nat) (hy : h < y) :
    isum (fun x => f x * MailletBridge.ind (Nat.beq (x + 1) y)) h = 0 :=
  isum_zero_of _ h (fun x hx => by
    show f x * MailletBridge.ind (Nat.beq (x + 1) y) = 0
    rw [beq_false' (fun e => Nat.lt_irrefl y (Nat.lt_of_le_of_lt (Eq.subst (motive := fun z => z ≤ h) e (show x + 1 ≤ h from hx)) hy))]
    show f x * 0 = 0
    lib_int)

theorem s2_single (f : Nat → Int) (P h y r : Nat) (hP : P = y + (r + 1)) (hr : r < h) (hle : h ≤ P) :
    isum (fun x => f x * MailletBridge.ind (Nat.beq (P - (x + 1)) y)) h = f r := by
  subst hP
  rw [isum_single _ r h hr (fun x hx hxr => by
    show f x * MailletBridge.ind (Nat.beq ((y + (r + 1)) - (x + 1)) y) = 0
    rw [beq_false' (fun e => by
      have h1 := RowTransfer.add_sub_of_le' (x + 1) (y + (r + 1)) (Nat.le_trans (show x + 1 ≤ h from hx) hle)
      rw [e, Nat.add_comm (x + 1) y] at h1
      exact hxr (Nat.succ.inj (add_left_cancel' y _ _ h1)))]
    show f x * 0 = 0
    lib_int)]
  show f r * MailletBridge.ind (Nat.beq ((y + (r + 1)) - (r + 1)) y) = f r
  rw [add_sub_cancel', MailletBridge.beq_refl]
  show f r * 1 = f r
  lib_int

theorem s2_zero (f : Nat → Int) (P h y : Nat) (hP : P = h + h + 1) (hy : y ≤ h) :
    isum (fun x => f x * MailletBridge.ind (Nat.beq (P - (x + 1)) y)) h = 0 := by
  subst hP
  exact isum_zero_of _ h (fun x hx => by
    show f x * MailletBridge.ind (Nat.beq ((h + h + 1) - (x + 1)) y) = 0
    rw [beq_false' (fun e => by
      have hxp : x + 1 ≤ h + h + 1 :=
        Nat.le_trans (show x + 1 ≤ h from hx) (Nat.le_trans (Nat.le_add_right h h) (Nat.le_succ (h + h)))
      have h1 := RowTransfer.add_sub_of_le' (x + 1) (h + h + 1) hxp
      rw [e] at h1
      have h2 : x + 1 + y ≤ h + h := Nat.add_le_add (show x + 1 ≤ h from hx) hy
      rw [h1] at h2
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self (h + h)) h2))]
    show f x * 0 = 0
    lib_int)

/-- **The indicator row** from one row of the sign table. -/
theorem dRow_eq (h t y : Nat) (hy0 : 0 < y) (hyp : y < h + h + 1)
    (hneg : ∀ r, r < h → RowTransfer.F (h + h + 1) (t * ((h + h + 1) - (r + 1)))
      = -(RowTransfer.F (h + h + 1) (t * (r + 1)))) :
    MailletNeg.dRow (h + h + 1) h t y = RowTransfer.F (h + h + 1) (t * y) := by
  have split : MailletNeg.dRow (h + h + 1) h t y
      = isum (fun x => RowTransfer.F (h + h + 1) (t * (x + 1)) * MailletBridge.ind (Nat.beq (x + 1) y)) h
        + -(isum (fun x => RowTransfer.F (h + h + 1) (t * (x + 1)) *
            MailletBridge.ind (Nat.beq ((h + h + 1) - (x + 1)) y)) h) := by
    rw [← isum_neg, ← isum_add]
    exact isum_congr _ _ (fun x => by
      show RowTransfer.F (h + h + 1) (t * (x + 1)) *
          (MailletBridge.ind (Nat.beq (x + 1) y) - MailletBridge.ind (Nat.beq ((h + h + 1) - (x + 1)) y))
        = RowTransfer.F (h + h + 1) (t * (x + 1)) * MailletBridge.ind (Nat.beq (x + 1) y)
          + -(RowTransfer.F (h + h + 1) (t * (x + 1)) * MailletBridge.ind (Nat.beq ((h + h + 1) - (x + 1)) y))
      generalize RowTransfer.F (h + h + 1) (t * (x + 1)) = f0
      generalize MailletBridge.ind (Nat.beq (x + 1) y) = i1
      generalize MailletBridge.ind (Nat.beq ((h + h + 1) - (x + 1)) y) = i2
      lib_int) h
  rw [split]
  cases Nat.lt_or_ge h y with
  | inr hle =>
    cases y with
    | zero => exact absurd hy0 (Nat.lt_irrefl 0)
    | succ y' =>
      have e1 : isum (fun x => RowTransfer.F (h + h + 1) (t * (x + 1)) * MailletBridge.ind (Nat.beq (x + 1) (y' + 1))) h
          = RowTransfer.F (h + h + 1) (t * (y' + 1)) :=
        s1_single (fun x => RowTransfer.F (h + h + 1) (t * (x + 1))) h y' hle
      have e2 : isum (fun x => RowTransfer.F (h + h + 1) (t * (x + 1)) *
          MailletBridge.ind (Nat.beq ((h + h + 1) - (x + 1)) (y' + 1))) h = 0 :=
        s2_zero (fun x => RowTransfer.F (h + h + 1) (t * (x + 1))) (h + h + 1) h (y' + 1) rfl hle
      rw [e1, e2]
      generalize RowTransfer.F (h + h + 1) (t * (y' + 1)) = f0
      lib_int
  | inl hlt =>
    have ⟨s, hs⟩ := le_ex (show h + 1 ≤ y from hlt)
    have hs' : s < h := Nat.lt_of_add_lt_add_left (show (h + 1) + s < (h + 1) + h by
      rw [← hs, show h + 1 + h = h + h + 1 by lib_nat]; exact hyp)
    have ⟨r, hr⟩ := le_ex (show s + 1 ≤ h from hs')
    have hrh : r < h := by
      rw [hr]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (by
        rw [show s + 1 + r = s + (r + 1) by lib_nat]; exact Nat.le_add_left _ _)
    have hP : h + h + 1 = y + (r + 1) := by
      rw [hs, hr]
      lib_nat
    have hy : (h + h + 1) - (r + 1) = y := by rw [hP]; exact add_sub_cancel' y (r + 1)
    have e1 : isum (fun x => RowTransfer.F (h + h + 1) (t * (x + 1)) * MailletBridge.ind (Nat.beq (x + 1) y)) h = 0 :=
      s1_zero (fun x => RowTransfer.F (h + h + 1) (t * (x + 1))) h y hlt
    have e2 : isum (fun x => RowTransfer.F (h + h + 1) (t * (x + 1)) *
        MailletBridge.ind (Nat.beq ((h + h + 1) - (x + 1)) y)) h = RowTransfer.F (h + h + 1) (t * (r + 1)) :=
      s2_single (fun x => RowTransfer.F (h + h + 1) (t * (x + 1))) (h + h + 1) h y r hP hrh
        (Nat.le_trans (Nat.le_add_right h h) (Nat.le_succ (h + h)))
    rw [e1, e2]
    calc (0 : Int) + -(RowTransfer.F (h + h + 1) (t * (r + 1)))
        = RowTransfer.F (h + h + 1) (t * ((h + h + 1) - (r + 1))) := by
          rw [hneg r hrh]
          generalize RowTransfer.F (h + h + 1) (t * (r + 1)) = f0
          lib_int
      _ = RowTransfer.F (h + h + 1) (t * y) := by rw [hy]

end MailletDelta

#print axioms MailletDelta.beq_false'
#print axioms MailletDelta.add_sub_cancel'
#print axioms MailletDelta.add_left_cancel'
#print axioms MailletDelta.isum_zero_of
#print axioms MailletDelta.s1_single
#print axioms MailletDelta.s1_zero
#print axioms MailletDelta.s2_single
#print axioms MailletDelta.s2_zero
#print axioms MailletDelta.dRow_eq
