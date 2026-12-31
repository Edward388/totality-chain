/-
  T330 piece 374. found/Pnp374 -- the switching lemma in counting form (route W, algorithmic side:
  thirty-seventh piece toward satisfiability of bounded-depth circuits).

  The numbers cR n k = C(n, k) 2^(n-k) of restriction vectors with k stars satisfy
      2 (k+1) cR n (k+1) + k cR n k = n cR n k                                   (cr_id),
  so with n = k + m, m cR n k = 2 (k+1) cR n (k+1) (cr_step), and when k + s + d <= n,
      cR n k * d^s <= (2 (k+s))^s * cR n (k+s)                                    (cr_ratio).
  With the count of Pnp373 (#bad <= cR n k (4w)^s), for l = k + s stars and n = l + d:
      #bad * d^s <= cR n l * (8 w l)^s                                             (switching),
  that is, a random restriction with l stars leaves the canonical tree of a width-w DNF of height at
  least s with probability at most (8 w l / d)^s.
    * id_zero, id_succ, cr_id, cr_step, mul_pow', le_cancel_add_l, cr_ratio, switching.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp373
import lib.Semi

namespace Found.Pnp374

open Found.Pnp337 (DNF)
open Found.Pnp339 (vs ct)
open Found.Pnp340 (ht)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp369 (VK cR)
open Found.Pnp373 (filtB bad_count add_cancel_r)

theorem id_zero (A B n : Nat) (ih : 2 * (0 + 1) * B + 0 * A = n * A) :
    2 * (0 + 1) * (A + (B + B)) + 0 * (A + A) = (n + 1) * (A + A) := by
  have e1 : 2 * (0 + 1) * (A + (B + B)) + 0 * (A + A) = A + A + 2 * (2 * (0 + 1) * B + 0 * A) := by
    lib_nat
  rw [e1, ih]
  lib_nat

theorem id_succ (A B C n k : Nat) (ih1 : 2 * (k + 1) * B + k * A = n * A)
    (ih2 : 2 * (k + 1 + 1) * C + (k + 1) * B = n * B) :
    2 * (k + 1 + 1) * (B + (C + C)) + (k + 1) * (A + (B + B)) = (n + 1) * (A + (B + B)) := by
  have e1 : 2 * (k + 1 + 1) * (B + (C + C)) + (k + 1) * (A + (B + B)) =
      2 * (2 * (k + 1 + 1) * C + (k + 1) * B) + (2 * (k + 1) * B + k * A) + A + 2 * B := by
    lib_nat
  rw [e1, ih1, ih2]
  lib_nat

/-- The binomial identity behind the ratio of consecutive counts. -/
theorem cr_id : forall n k : Nat, 2 * (k + 1) * cR n (k + 1) + k * cR n k = n * cR n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    show 2 * (k + 1 + 1) * 0 + (k + 1) * 0 = 0 * 0
    rfl
  | n + 1, 0 => by
    show 2 * (0 + 1) * (cR n 0 + (cR n 1 + cR n 1)) + 0 * (cR n 0 + cR n 0) =
      (n + 1) * (cR n 0 + cR n 0)
    exact id_zero (cR n 0) (cR n 1) n (cr_id n 0)
  | n + 1, k + 1 => by
    show 2 * (k + 1 + 1) * (cR n (k + 1) + (cR n (k + 1 + 1) + cR n (k + 1 + 1))) +
        (k + 1) * (cR n k + (cR n (k + 1) + cR n (k + 1))) =
      (n + 1) * (cR n k + (cR n (k + 1) + cR n (k + 1)))
    exact id_succ (cR n k) (cR n (k + 1)) (cR n (k + 1 + 1)) n k (cr_id n k) (cr_id n (k + 1))

theorem cr_step (k m : Nat) : m * cR (k + m) k = 2 * (k + 1) * cR (k + m) (k + 1) := by
  have h := cr_id (k + m) k
  have e : (k + m) * cR (k + m) k = m * cR (k + m) k + k * cR (k + m) k := by lib_nat
  rw [e] at h
  exact (add_cancel_r _ _ _ h).symm

theorem ac3 (A B C : Nat) : A * (B * C) = (C * A) * B := by lib_nat
theorem ac4 (P Q a b : Nat) : (P * Q) * (a * b) = (P * a) * (Q * b) := by lib_nat
theorem ac5 (X P Y : Nat) : X * (P * Y) = (P * X) * Y := by lib_nat
theorem ac6 (W P C : Nat) : W * (P * C) = C * (W * P) := by lib_nat
theorem ac7 (C W D : Nat) : C * W * D = W * (C * D) := by lib_nat

theorem mul_pow' (a b : Nat) : forall s : Nat, (a * b) ^ s = a ^ s * b ^ s
  | 0 => rfl
  | s + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow' a b s]
    exact ac4 _ _ a b

theorem le_cancel_add_l : forall (k d m : Nat), k + d <= k + m -> d <= m
  | 0, d, m, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, d, m, h => by
    have e1 : k + 1 + d = (k + d) + 1 := by lib_nat
    have e2 : k + 1 + m = (k + m) + 1 := by lib_nat
    rw [e1, e2] at h
    exact le_cancel_add_l k d m (Nat.le_of_succ_le_succ h)

theorem cr_ratio (n d : Nat) : forall s k : Nat, k + s + d <= n ->
    cR n k * d ^ s <= (2 * (k + s)) ^ s * cR n (k + s)
  | 0, k, _ => by
    show cR n k * 1 <= 1 * cR n (k + 0)
    rw [Nat.mul_one, Nat.one_mul]; exact Nat.le_refl _
  | s + 1, k, h => by
    obtain ⟨m, hm⟩ := Nat.le.dest (Nat.le_trans (Nat.le_add_right k (s + 1 + d))
      (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact h) : k <= n)
    have hdm : d <= m := by
      have h2 : k + d <= k + m := by
        rw [hm]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left d (s + 1)) k)
          (by rw [← Nat.add_assoc]; exact h)
      exact le_cancel_add_l k d m h2
    have hst := cr_step k m
    rw [hm] at hst
    have ih := cr_ratio n d s (k + 1) (by
      have e : k + 1 + s + d = k + (s + 1) + d := by lib_nat
      rw [e]; exact h)
    have e2 : k + 1 + s = k + (s + 1) := by lib_nat
    rw [e2] at ih
    -- cR n k * d^(s+1) = (cR n k * d) * d^s <= (2(k+1) cR n (k+1)) d^s
    have s1 : cR n k * d ^ (s + 1) = (d * cR n k) * d ^ s := by
      rw [Nat.pow_succ]; exact ac3 _ _ _
    have s2 : d * cR n k <= m * cR n k := Nat.mul_le_mul_right _ hdm
    rw [hst] at s2
    have s3 : (d * cR n k) * d ^ s <= (2 * (k + 1)) * (cR n (k + 1) * d ^ s) := by
      have := Nat.mul_le_mul_right (d ^ s) s2
      have e3 : 2 * (k + 1) * cR n (k + 1) * d ^ s = (2 * (k + 1)) * (cR n (k + 1) * d ^ s) := by
        lib_nat
      rw [e3] at this; exact this
    have s4 : (2 * (k + 1)) * (cR n (k + 1) * d ^ s) <=
        (2 * (k + 1)) * ((2 * (k + (s + 1))) ^ s * cR n (k + (s + 1))) :=
      Nat.mul_le_mul_left _ ih
    have s5 : (2 * (k + 1)) * ((2 * (k + (s + 1))) ^ s * cR n (k + (s + 1))) <=
        (2 * (k + (s + 1))) * ((2 * (k + (s + 1))) ^ s * cR n (k + (s + 1))) := by
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ?_)
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le s)) k
    have e6 : (2 * (k + (s + 1))) * ((2 * (k + (s + 1))) ^ s * cR n (k + (s + 1))) =
        (2 * (k + (s + 1))) ^ (s + 1) * cR n (k + (s + 1)) := by
      rw [Nat.pow_succ]; exact ac5 _ _ _
    rw [s1, ← e6]
    exact Nat.le_trans s3 (Nat.le_trans s4 s5)

/-- The switching lemma in counting form: with l = k + s stars among n = l + d variables, the
    restrictions leaving the canonical tree of D of height at least s, times d^s, are at most
    (8 w l)^s times all restrictions with l stars. -/
theorem switching (D : DNF) (k s d w : Nat) (hcst : forall t, t ∈ D -> Cst t)
    (hn : forall t, t ∈ D -> forall u, u ∈ vs t -> u < k + s + d)
    (hw : forall t, t ∈ D -> t.length <= w) :
    (filtB (fun v => Nat.ble s (ht (ct D (get v)))) (VK (k + s + d) (k + s))).length * d ^ s <=
      cR (k + s + d) (k + s) * (8 * w * (k + s)) ^ s := by
  have hb := bad_count D (k + s + d) k s w hcst hn hw
  have hr := cr_ratio (k + s + d) d s k (Nat.le_refl _)
  have h1 := Nat.mul_le_mul_right (d ^ s) hb
  have e1 : cR (k + s + d) k * (w * 4) ^ s * d ^ s = (w * 4) ^ s * (cR (k + s + d) k * d ^ s) :=
    ac7 _ _ _
  rw [e1] at h1
  have h2 := Nat.mul_le_mul_left ((w * 4) ^ s) hr
  have e2 : (w * 4) ^ s * ((2 * (k + s)) ^ s * cR (k + s + d) (k + s)) =
      cR (k + s + d) (k + s) * (8 * w * (k + s)) ^ s := by
    have e8 : 8 * w * (k + s) = (w * 4) * (2 * (k + s)) := by lib_nat
    rw [e8, mul_pow' (w * 4) (2 * (k + s)) s]
    exact ac6 _ _ _
  rw [e2] at h2
  exact Nat.le_trans h1 h2

end Found.Pnp374

#print axioms Found.Pnp374.id_zero
#print axioms Found.Pnp374.id_succ
#print axioms Found.Pnp374.cr_id
#print axioms Found.Pnp374.cr_step
#print axioms Found.Pnp374.mul_pow'
#print axioms Found.Pnp374.le_cancel_add_l
#print axioms Found.Pnp374.cr_ratio
#print axioms Found.Pnp374.switching
#print axioms Found.Pnp374.ac3
#print axioms Found.Pnp374.ac4
#print axioms Found.Pnp374.ac5
#print axioms Found.Pnp374.ac6
#print axioms Found.Pnp374.ac7
