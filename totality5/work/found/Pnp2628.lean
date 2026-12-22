/-
  T330 piece 2628. found/Pnp2628 -- W53s attack (a), step a2: the greedy step exists.
  For a list G of gate supports, the total potential is Phi = sum_g C(s_g, k), s_g the free part of support g. Summing
  avg_one (Pnp2625) over the gates gives sum_{v free} Phi_v + k Phi = f Phi (avg_total), where Phi_v is the potential
  after fixing v and f the number of free variables. A minimum is at most the average, found by a finite search
  (min_le_avg, no choice principle), so when some variable is free there is a free v with f Phi_v + k Phi <= f Phi
  (best_v).
    * sumC, sumC_add, sumC_lin, sumC_avg, PhiL, avg_total, cntF_cond, min_le_avg, best_v.
  CIC dependence: none.
-/
import found.Pnp2625
import found.Pnp2627
namespace Found.Pnp2628
set_option autoImplicit false
open Found.Pnp2619 (upd)
open Found.Pnp2625 (cN cntF sc fc avgS avg_one)

/-- Sum of X v over the positions v < m where p holds. -/
def sumC (p : Nat -> Bool) (X : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | m + 1 => sumC p X m + cond (p m) (X m) 0

theorem sumC_add (p : Nat -> Bool) (X Y : Nat -> Nat) : forall m,
    sumC p (fun v => X v + Y v) m = sumC p X m + sumC p Y m
  | 0 => rfl
  | m + 1 => by
    show sumC p (fun v => X v + Y v) m + cond (p m) (X m + Y m) 0 =
      sumC p X m + cond (p m) (X m) 0 + (sumC p Y m + cond (p m) (Y m) 0)
    rw [sumC_add p X Y m]
    cases p m
    · show sumC p X m + sumC p Y m + 0 = sumC p X m + 0 + (sumC p Y m + 0); rfl
    · show sumC p X m + sumC p Y m + (X m + Y m) = sumC p X m + X m + (sumC p Y m + Y m); lib_nat

/-- sum (a X_v + c) over the p-positions = a sum X_v + #p c. -/
theorem sumC_lin (p : Nat -> Bool) (X : Nat -> Nat) (a c : Nat) : forall m,
    sumC p (fun v => a * X v + c) m = a * sumC p X m + cntF p m * c
  | 0 => by show 0 = a * 0 + 0 * c; rw [Nat.mul_zero, Nat.zero_mul]
  | m + 1 => by
    show sumC p (fun v => a * X v + c) m + cond (p m) (a * X m + c) 0 =
      a * (sumC p X m + cond (p m) (X m) 0) + (cntF p m + cond (p m) 1 0) * c
    rw [sumC_lin p X a c m]
    cases p m
    · show a * sumC p X m + cntF p m * c + 0 = a * (sumC p X m + 0) + (cntF p m + 0) * c; rfl
    · show a * sumC p X m + cntF p m * c + (a * X m + c) = a * (sumC p X m + X m) + (cntF p m + 1) * c; lib_nat

theorem sumC_avg (fr mem : Nat -> Bool) (N k : Nat) : forall m,
    avgS fr mem N k m = sumC fr (fun v => cN (sc (upd fr v false) mem N) k) m
  | 0 => rfl
  | m + 1 => by
    show avgS fr mem N k m + _ = sumC fr _ m + _
    rw [sumC_avg fr mem N k m]

/-- Total potential of the gate supports G. -/
def PhiL (fr : Nat -> Bool) (N k : Nat) : List (Nat -> Bool) -> Nat
  | [] => 0
  | g :: G => cN (sc fr g N) k + PhiL fr N k G

theorem sumC_zero (p : Nat -> Bool) : forall m, sumC p (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by
    show sumC p (fun _ => 0) m + cond (p m) 0 0 = 0
    rw [sumC_zero p m]; cases p m <;> rfl

/-- **Averaging over the free variables: sum_v Phi_v + k Phi = f Phi.** -/
theorem avg_total (fr : Nat -> Bool) (N k : Nat) : forall G : List (Nat -> Bool),
    sumC fr (fun v => PhiL (upd fr v false) N k G) N + k * PhiL fr N k G = fc fr N * PhiL fr N k G
  | [] => by
    show sumC fr (fun _ => 0) N + k * 0 = fc fr N * 0
    rw [sumC_zero, Nat.mul_zero, Nat.mul_zero]
  | g :: G => by
    show sumC fr (fun v => cN (sc (upd fr v false) g N) k + PhiL (upd fr v false) N k G) N +
      k * (cN (sc fr g N) k + PhiL fr N k G) = fc fr N * (cN (sc fr g N) k + PhiL fr N k G)
    rw [sumC_add, <- sumC_avg]
    have h1 := avg_one fr g N k
    have h2 := avg_total fr N k G
    rw [Nat.mul_add, Nat.mul_add, <- h1, <- h2]
    lib_nat

theorem cntF_cond (p : Nat -> Bool) (R : Nat) : forall m, sumC p (fun _ => R) m = cntF p m * R
  | 0 => (Nat.zero_mul R).symm
  | m + 1 => by
    show sumC p (fun _ => R) m + cond (p m) R 0 = (cntF p m + cond (p m) 1 0) * R
    rw [cntF_cond p R m]
    cases p m
    · show cntF p m * R + 0 = (cntF p m + 0) * R; rfl
    · show cntF p m * R + R = (cntF p m + 1) * R; lib_nat

/-- **A minimum is at most the average (finite search).** -/
theorem min_le_avg (p : Nat -> Bool) (L : Nat -> Nat) (R : Nat) : forall m,
    (Exists fun v => v < m /\ p v = true /\ L v ≤ R) \/ sumC p (fun _ => R) m + cntF p m ≤ sumC p L m
  | 0 => Or.inr (Nat.le_refl 0)
  | m + 1 => by
    cases min_le_avg p L R m with
    | inl h =>
      obtain ⟨v, hv, hp, hl⟩ := h
      exact Or.inl ⟨v, Nat.lt_succ_of_lt hv, hp, hl⟩
    | inr h =>
      cases ep : p m with
      | false =>
        apply Or.inr
        show sumC p (fun _ => R) m + cond (p m) R 0 + (cntF p m + cond (p m) 1 0) ≤ sumC p L m + cond (p m) (L m) 0
        rw [ep]; exact h
      | true =>
        cases eb : Nat.ble (L m) R with
        | true => exact Or.inl ⟨m, Nat.lt_succ_self m, ep, Nat.le_of_ble_eq_true eb⟩
        | false =>
          apply Or.inr
          show sumC p (fun _ => R) m + cond (p m) R 0 + (cntF p m + cond (p m) 1 0) ≤ sumC p L m + cond (p m) (L m) 0
          rw [ep]
          have hl : R + 1 ≤ L m := Found.Pnp2627.ble_false _ _ eb
          have e : sumC p (fun _ => R) m + R + (cntF p m + 1) = (sumC p (fun _ => R) m + cntF p m) + (R + 1) := by lib_nat
          show sumC p (fun _ => R) m + R + (cntF p m + 1) ≤ sumC p L m + L m
          rw [e]; exact Nat.add_le_add h hl

/-- **The greedy step: some free v has f Phi_v + k Phi <= f Phi.** -/
theorem best_v (fr : Nat -> Bool) (N k : Nat) (G : List (Nat -> Bool)) (hf : 1 ≤ fc fr N) :
    Exists fun v => v < N /\ fr v = true /\
      fc fr N * PhiL (upd fr v false) N k G + k * PhiL fr N k G ≤ fc fr N * PhiL fr N k G := by
  let f := fc fr N
  let P := PhiL fr N k G
  cases min_le_avg fr (fun v => f * PhiL (upd fr v false) N k G + k * P) (f * P) N with
  | inl h => exact h
  | inr h =>
    exfalso
    rw [sumC_lin, cntF_cond] at h
    have ht := avg_total fr N k G
    have e : f * sumC fr (fun v => PhiL (upd fr v false) N k G) N + cntF fr N * (k * P) = f * (f * P) := by
      show f * sumC fr (fun v => PhiL (upd fr v false) N k G) N + f * (k * P) = f * (f * P)
      rw [<- Nat.mul_add, ht]
    rw [e] at h
    have h' : cntF fr N * (f * P) + 1 ≤ f * (f * P) := Nat.le_trans (Nat.add_le_add_left hf _) h
    exact Nat.not_succ_le_self _ h'

end Found.Pnp2628

#print axioms Found.Pnp2628.sumC_add
#print axioms Found.Pnp2628.sumC_lin
#print axioms Found.Pnp2628.sumC_avg
#print axioms Found.Pnp2628.sumC_zero
#print axioms Found.Pnp2628.avg_total
#print axioms Found.Pnp2628.cntF_cond
#print axioms Found.Pnp2628.min_le_avg
#print axioms Found.Pnp2628.best_v
