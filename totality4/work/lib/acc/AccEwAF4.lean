/-
  lib/acc/AccEwAF4.lean — T46 shared library, P vs NP cell 4 (A3-EW), step A5d2: the degree of the AF approximation.
  With t rounds, the approximation apA τ f has F_2-degree at most dgA t f, and dgA t f ≤ t^(dpA f) for t ≥ 1 (dpA is
  window 5's depth).
    max_l, max_r, max_le      Nat.max lemmas (proved by cases on the decision, no axioms)
    dgA, dgL                  degree recursion: var 1, OR/AND t · (max of children), MOD 2 max of children
    deg_xorV, alldeg_not      parity of children, negated children
    deg_ap, deg_apL           |τ| = t ⇒ DegB ell (dgA t f) (apA τ f)
    dg_pow, dgL_pow           1 ≤ t ⇒ dgA t f ≤ t^(dpA f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwAF3

namespace LibAccEwAF4
open Found.Pnp815 LibAccEwSplit LibAccEwHit LibAccEwSZ LibAccEwDegOps LibAccEwParity LibAccEwOrT LibAccEwAF1 LibAccEwAF2
  LibAccEwParam

theorem max_l (a b : Nat) : a ≤ Nat.max a b := by
  show a ≤ @ite Nat (a ≤ b) (Nat.decLe a b) b a
  cases h : Nat.decLe a b with
  | isTrue hab => exact hab
  | isFalse _ => exact Nat.le_refl a

theorem max_r (a b : Nat) : b ≤ Nat.max a b := by
  show b ≤ @ite Nat (a ≤ b) (Nat.decLe a b) b a
  cases h : Nat.decLe a b with
  | isTrue _ => exact Nat.le_refl b
  | isFalse hn => exact Nat.le_of_lt (Nat.gt_of_not_le hn)

theorem max_le (a b c : Nat) (ha : a ≤ c) (hb : b ≤ c) : Nat.max a b ≤ c := by
  show @ite Nat (a ≤ b) (Nat.decLe a b) b a ≤ c
  cases h : Nat.decLe a b with
  | isTrue _ => exact hb
  | isFalse _ => exact ha

mutual
def dgA (t : Nat) : AF → Nat
  | .var _ => 1
  | .neg f => dgA t f
  | .andG l => t * dgL t l
  | .orG l => t * dgL t l
  | .modG _ l => dgL t l
def dgL (t : Nat) : AFL → Nat
  | .nil => 0
  | .cons f l => Nat.max (dgA t f) (dgL t l)
end

theorem deg_up (ell d e : Nat) (f : List Bool → Bool) (h : DegB ell d f) (hde : d ≤ e) : DegB ell e f := by
  have ⟨k, hk⟩ := Nat.le.dest hde
  rw [← hk]; exact deg_le ell d f h k

theorem alldeg_up (ell d e : Nat) (hde : d ≤ e) : ∀ gs, AllDeg ell d gs → AllDeg ell e gs
  | [], _ => trivial
  | _ :: gs, ⟨hg, hs⟩ => ⟨deg_up ell d e _ hg hde, alldeg_up ell d e hde gs hs⟩

theorem alldeg_not (ell D : Nat) : ∀ gs, AllDeg ell D gs → AllDeg ell D (notL gs)
  | [], _ => trivial
  | _ :: gs, ⟨hg, hs⟩ => ⟨deg_not ell D _ hg, alldeg_not ell D gs hs⟩

theorem deg_xorV (ell D : Nat) : ∀ gs, AllDeg ell D gs → DegB ell D (fun y => xorV (vals gs y))
  | [], _ => deg_ext ell D (constF false) _ (fun _ _ => rfl) (deg_zero ell D _ (fun _ _ => rfl))
  | g :: gs, ⟨hg, hs⟩ => deg_ext ell D (xorF g (fun y => xorV (vals gs y))) _ (fun _ _ => rfl)
      (deg_xor ell D _ _ hg (deg_xorV ell D gs hs))

mutual
/-- **Degree of the approximation.** -/
theorem deg_ap (ell t : Nat) (τ : List (List Bool)) (ht : τ.length = t) : ∀ f : AF, DegB ell (dgA t f) (apA τ f)
  | .var i => deg_proj ell i
  | .neg f => deg_not ell _ _ (deg_ap ell t τ ht f)
  | .andG l => by
    have h := deg_orRF ell (dgL t l) _ (alldeg_not ell _ _ (deg_apL ell t τ ht l)) τ
    rw [ht] at h
    exact deg_not ell _ _ h
  | .orG l => by
    have h := deg_orRF ell (dgL t l) _ (deg_apL ell t τ ht l) τ
    rw [ht] at h
    exact h
  | .modG _ l => deg_xorV ell _ _ (deg_apL ell t τ ht l)
theorem deg_apL (ell t : Nat) (τ : List (List Bool)) (ht : τ.length = t) : ∀ l : AFL, AllDeg ell (dgL t l) (apL τ l)
  | .nil => trivial
  | .cons f l => ⟨deg_up ell _ _ _ (deg_ap ell t τ ht f) (max_l _ _),
      alldeg_up ell _ _ (max_r _ _) _ (deg_apL ell t τ ht l)⟩
end

mutual
/-- **dgA t f ≤ t^depth.** -/
theorem dg_pow (t : Nat) (ht : 1 ≤ t) : ∀ f : AF, dgA t f ≤ t ^ dpA f
  | .var _ => Nat.le_refl 1
  | .neg f => dg_pow t ht f
  | .andG l => by
    show t * dgL t l ≤ t ^ (dpL l) * t
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right t (dgL_pow t ht l)
  | .orG l => by
    show t * dgL t l ≤ t ^ (dpL l) * t
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right t (dgL_pow t ht l)
  | .modG _ l => by
    show dgL t l ≤ t ^ (dpL l) * t
    exact Nat.le_trans (dgL_pow t ht l) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ ht))
theorem dgL_pow (t : Nat) (ht : 1 ≤ t) : ∀ l : AFL, dgL t l ≤ t ^ dpL l
  | .nil => Nat.zero_le _
  | .cons f l => max_le _ _ _ (Nat.le_trans (dg_pow t ht f) (pow_le_exp ht (max_l _ _)))
      (Nat.le_trans (dgL_pow t ht l) (pow_le_exp ht (max_r _ _)))
end

end LibAccEwAF4

#print axioms LibAccEwAF4.max_l
#print axioms LibAccEwAF4.max_r
#print axioms LibAccEwAF4.max_le
#print axioms LibAccEwAF4.deg_up
#print axioms LibAccEwAF4.alldeg_up
#print axioms LibAccEwAF4.alldeg_not
#print axioms LibAccEwAF4.deg_xorV
#print axioms LibAccEwAF4.deg_ap
#print axioms LibAccEwAF4.deg_apL
#print axioms LibAccEwAF4.dg_pow
#print axioms LibAccEwAF4.dgL_pow
