/-
  ym/LinfDist — T45, G19a: the ℓ∞ distance of base points as a function, characterising ZdDist.dcl:
    dcl_dist     dcl (dist x y) x y
    dist_le      dcl k x y ⇒ dist x y ≤ k
  so that with sh(y) := dist(p₀, y) − 2 the shell hypotheses of WilsonCauchyD hold automatically. Lean 4 core only, no axioms.
-/
import ym.ZdDist
import lib.NatSub

namespace LinfDist

open YMChain Degree ZdDist

def mx (a b : Nat) : Nat := if Nat.ble a b = true then b else a

theorem le_mx_l (a b : Nat) : a ≤ mx a b := by
  unfold mx; cases h : Nat.ble a b
  · exact Nat.le_refl a
  · exact Nat.le_of_ble_eq_true h

theorem le_mx_r (a b : Nat) : b ≤ mx a b := by
  unfold mx; cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hab => by rw [Nat.ble_eq_true_of_le hab] at h; exact Bool.noConfusion h
    exact Nat.le_of_lt (Nat.lt_of_not_le this)
  · exact Nat.le_refl b

theorem mx_le (a b k : Nat) (ha : a ≤ k) (hb : b ≤ k) : mx a b ≤ k := by
  unfold mx; cases Nat.ble a b <;> assumption

/-- |a − b| -/
def ad (a b : Nat) : Nat := (a - b) + (b - a)

theorem ad_le1 (a b : Nat) : a ≤ b + ad a b := by
  cases Nat.le_total a b with
  | inl h => exact Nat.le_trans h (Nat.le_add_right _ _)
  | inr h =>
    unfold ad
    rw [LibNatSub.sub_eq_zero h, Nat.add_zero, Nat.add_comm]
    exact Nat.le_of_eq (LibNatSub.sub_add h).symm

theorem ad_le2 (a b : Nat) : b ≤ a + ad a b := by
  cases Nat.le_total a b with
  | inr h => exact Nat.le_trans h (Nat.le_add_right _ _)
  | inl h =>
    unfold ad
    rw [LibNatSub.sub_eq_zero h, Nat.zero_add, Nat.add_comm]
    exact Nat.le_of_eq (LibNatSub.sub_add h).symm

theorem le_cancel_r : ∀ (s t a : Nat), t + a ≤ s + a → t ≤ s
  | _, _, 0, h => h
  | s, t, a + 1, h => le_cancel_r s t a (Nat.le_of_succ_le_succ h)

theorem sub_le_of (a b k : Nat) (hab : a ≤ b) (h : b ≤ a + k) : b - a ≤ k := by
  apply le_cancel_r k (b - a) a
  rw [LibNatSub.sub_add hab, Nat.add_comm k a]; exact h

theorem ad_le (a b k : Nat) (h1 : a ≤ b + k) (h2 : b ≤ a + k) : ad a b ≤ k := by
  cases Nat.le_total a b with
  | inl h => unfold ad; rw [LibNatSub.sub_eq_zero h, Nat.zero_add]; exact sub_le_of a b k h h2
  | inr h => unfold ad; rw [LibNatSub.sub_eq_zero h, Nat.add_zero]; exact sub_le_of b a k h h1

def hd : List Nat → Nat
  | [] => 0
  | b :: _ => b

def tl : List Nat → List Nat
  | [] => []
  | _ :: y => y

def maxL : List Nat → Nat
  | [] => 0
  | b :: y => mx b (maxL y)

/-- ℓ∞ distance of coordinate lists (missing coordinates count as 0, as in nthN); structural in the first list -/
def dist : List Nat → List Nat → Nat
  | [], y => maxL y
  | a :: x, y => mx (ad a (hd y)) (dist x (tl y))

theorem nthN_hd : ∀ y : List Nat, nthN y 0 = hd y
  | [] => rfl
  | _ :: _ => rfl

theorem nthN_tl : ∀ (y : List Nat) (i : Nat), nthN y (i + 1) = nthN (tl y) i
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem le_maxL : ∀ (y : List Nat) (i : Nat), nthN y i ≤ maxL y
  | [], _ => Nat.zero_le _
  | _ :: _, 0 => le_mx_l _ _
  | _ :: y, i + 1 => Nat.le_trans (le_maxL y i) (le_mx_r _ _)

theorem maxL_le (k : Nat) : ∀ y : List Nat, (∀ i, nthN y i ≤ k) → maxL y ≤ k
  | [], _ => Nat.zero_le _
  | _ :: y, h => mx_le _ _ _ (h 0) (maxL_le k y (fun i => h (i + 1)))

theorem dcl_dist : ∀ (x y : List Nat), dcl (dist x y) x y
  | [], y, i => ⟨Nat.zero_le _, by show nthN y i ≤ 0 + maxL y; rw [Nat.zero_add]; exact le_maxL y i⟩
  | a :: x, y, i => by
    show nthN (a :: x) i ≤ nthN y i + mx (ad a (hd y)) (dist x (tl y)) ∧ nthN y i ≤ nthN (a :: x) i + mx (ad a (hd y)) (dist x (tl y))
    cases i with
    | zero =>
      rw [nthN_hd y]
      exact ⟨Nat.le_trans (ad_le1 a (hd y)) (Nat.add_le_add_left (le_mx_l _ _) _),
        Nat.le_trans (ad_le2 a (hd y)) (Nat.add_le_add_left (le_mx_l _ _) _)⟩
    | succ i =>
      rw [nthN_tl y i]
      have := dcl_dist x (tl y) i
      exact ⟨Nat.le_trans this.1 (Nat.add_le_add_left (le_mx_r _ _) _), Nat.le_trans this.2 (Nat.add_le_add_left (le_mx_r _ _) _)⟩

theorem dist_le (k : Nat) : ∀ (x y : List Nat), dcl k x y → dist x y ≤ k
  | [], y, h => maxL_le k y (fun i => by have := (h i).2; rw [show nthN [] i = 0 from rfl, Nat.zero_add] at this; exact this)
  | a :: x, y, h => by
    show mx (ad a (hd y)) (dist x (tl y)) ≤ k
    apply mx_le
    · have h0 := h 0; rw [nthN_hd y] at h0; exact ad_le a (hd y) k h0.1 h0.2
    · exact dist_le k x (tl y) (fun i => by have := h (i + 1); rw [nthN_tl y i] at this; exact this)

/-- **Shells from the distance:** at distance D = s + 2, the base point is within s + 2 and not within s + 1. -/
theorem shell_of_dist (x y : List Nat) (s : Nat) (h : dist x y = s + 2) : dcl (s + 2) x y ∧ ¬ dcl (s + 1) x y :=
  ⟨h ▸ dcl_dist x y, fun hd => by
    have := dist_le (s + 1) x y hd
    rw [h] at this; exact Nat.not_succ_le_self _ this⟩

end LinfDist

#print axioms LinfDist.dcl_dist
#print axioms LinfDist.dist_le
#print axioms LinfDist.shell_of_dist
