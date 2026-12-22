/-
  T330 piece 2567. found/Pnp2567 -- W53 attack (d), step D4a: one greedy restriction step kills many long terms.
  A term is a support list K and a pattern p (the subcube indicator [s_j = p j for j in K]). For free variables Fr,
  cntF Fr K counts the free variables in K; fixing variable j to b kills the terms with j in K and p j ≠ b
  (kill j b). Double counting (sum_hits) and an averaging choice (max_mem, best_b) give: if every term has at least
  d+1 free variables, some free j and value b kill at least (d+1)|Ts| / (2|Fr|) terms (greedy_step).
    * mb, cntF, hits, kill, sumN, sumN_add, sum_hits, kill_sum, best_b, max_mem, long_sum, greedy_step.
  CIC dependence: none.
-/
import found.Pnp2566
namespace Found.Pnp2567
set_option autoImplicit false

theorem le_tot : forall a b : Nat, a ≤ b \/ b ≤ a
  | 0, _ => Or.inl (Nat.zero_le _)
  | _ + 1, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 => match le_tot a b with
    | Or.inl h => Or.inl (Nat.succ_le_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

def mb (j : Nat) : List Nat -> Bool
  | [] => false
  | k :: K => Nat.beq j k || mb j K

def cntF (K : List Nat) : List Nat -> Nat
  | [] => 0
  | j :: Fr => cond (mb j K) 1 0 + cntF K Fr

abbrev Tm := List Nat × (Nat -> Bool)

def hits (j : Nat) : List Tm -> Nat
  | [] => 0
  | T :: Ts => cond (mb j T.1) 1 0 + hits j Ts

def kill (j : Nat) (b : Bool) : List Tm -> Nat
  | [] => 0
  | T :: Ts => cond (mb j T.1 && !(Bool.beq (T.2 j) b)) 1 0 + kill j b Ts

def sumN (f : Nat -> Nat) : List Nat -> Nat
  | [] => 0
  | j :: L => f j + sumN f L

def sumT (f : Tm -> Nat) : List Tm -> Nat
  | [] => 0
  | T :: Ts => f T + sumT f Ts

theorem sumN_add (f g : Nat -> Nat) : forall L : List Nat, sumN (fun j => f j + g j) L = sumN f L + sumN g L
  | [] => rfl
  | j :: L => by
    show f j + g j + sumN (fun j => f j + g j) L = f j + sumN f L + (g j + sumN g L)
    rw [sumN_add f g L]; lib_nat

theorem sumN_congr (f g : Nat -> Nat) (h : forall j, f j = g j) : forall L : List Nat, sumN f L = sumN g L
  | [] => rfl
  | j :: L => by show f j + sumN f L = g j + sumN g L; rw [h j, sumN_congr f g h L]

theorem sumN_cnt (K : List Nat) : forall Fr : List Nat, sumN (fun j => cond (mb j K) 1 0) Fr = cntF K Fr
  | [] => rfl
  | j :: Fr => by show cond (mb j K) 1 0 + sumN _ Fr = cond (mb j K) 1 0 + cntF K Fr; rw [sumN_cnt K Fr]

/-- Double counting: sum over free j of hits = sum over terms of free support size. -/
theorem sum_hits (Fr : List Nat) : forall Ts : List Tm, sumN (fun j => hits j Ts) Fr = sumT (fun T => cntF T.1 Fr) Ts
  | [] => by
    show sumN (fun _ => 0) Fr = 0
    induction Fr with
    | nil => rfl
    | cons j Fr ih => show 0 + sumN (fun _ => 0) Fr = 0; rw [ih]
  | T :: Ts => by
    show sumN (fun j => cond (mb j T.1) 1 0 + hits j Ts) Fr = cntF T.1 Fr + sumT (fun T => cntF T.1 Fr) Ts
    rw [sumN_add, sumN_cnt, sum_hits Fr Ts]

theorem kill_sum (j : Nat) : forall Ts : List Tm, kill j true Ts + kill j false Ts = hits j Ts
  | [] => rfl
  | T :: Ts => by
    show cond (mb j T.1 && !(Bool.beq (T.2 j) true)) 1 0 + kill j true Ts +
      (cond (mb j T.1 && !(Bool.beq (T.2 j) false)) 1 0 + kill j false Ts) = cond (mb j T.1) 1 0 + hits j Ts
    rw [<- kill_sum j Ts]
    cases mb j T.1 <;> cases T.2 j <;>
      first
      | (show 0 + kill j true Ts + (0 + kill j false Ts) = 0 + (kill j true Ts + kill j false Ts); lib_nat)
      | (show 0 + kill j true Ts + (1 + kill j false Ts) = 1 + (kill j true Ts + kill j false Ts); lib_nat)
      | (show 1 + kill j true Ts + (0 + kill j false Ts) = 1 + (kill j true Ts + kill j false Ts); lib_nat)

theorem best_b (j : Nat) (Ts : List Tm) : exists b, hits j Ts ≤ 2 * kill j b Ts := by
  rw [<- kill_sum j Ts]
  cases le_tot (kill j true Ts) (kill j false Ts) with
  | inl h => exact ⟨false, by
      have e : 2 * kill j false Ts = kill j false Ts + kill j false Ts := by lib_nat
      rw [e]; exact Nat.add_le_add_right h _⟩
  | inr h => exact ⟨true, by
      have e : 2 * kill j true Ts = kill j true Ts + kill j true Ts := by lib_nat
      rw [e]; exact Nat.add_le_add_left h _⟩

/-- Some member carries at least the average. -/
theorem max_mem (f : Nat -> Nat) : forall (j0 : Nat) (L : List Nat),
    exists j, List.Mem j (j0 :: L) /\ sumN f (j0 :: L) ≤ (L.length + 1) * f j
  | j0, [] => ⟨j0, List.Mem.head _, by show f j0 + 0 ≤ (0 + 1) * f j0; rw [Nat.add_zero, Nat.zero_add, Nat.one_mul]; exact Nat.le_refl _⟩
  | j0, j1 :: L => by
    obtain ⟨j, hj, hs⟩ := max_mem f j1 L
    cases le_tot (f j0) (f j) with
    | inl h =>
      refine ⟨j, List.Mem.tail _ hj, ?_⟩
      show f j0 + sumN f (j1 :: L) ≤ ((L.length + 1) + 1) * f j
      have e : ((L.length + 1) + 1) * f j = f j + (L.length + 1) * f j := by lib_nat
      rw [e]; exact Nat.add_le_add h hs
    | inr h =>
      refine ⟨j0, List.Mem.head _, ?_⟩
      show f j0 + sumN f (j1 :: L) ≤ ((L.length + 1) + 1) * f j0
      have e : ((L.length + 1) + 1) * f j0 = f j0 + (L.length + 1) * f j0 := by lib_nat
      rw [e]
      exact Nat.add_le_add_left (Nat.le_trans hs (Nat.mul_le_mul_left _ h)) _

theorem long_sum (Fr : List Nat) (d : Nat) : forall Ts : List Tm, (forall T, List.Mem T Ts -> d + 1 ≤ cntF T.1 Fr) ->
    (d + 1) * Ts.length ≤ sumT (fun T => cntF T.1 Fr) Ts
  | [], _ => Nat.le_of_eq (Nat.mul_zero _)
  | T :: Ts, h => by
    show (d + 1) * (Ts.length + 1) ≤ cntF T.1 Fr + sumT (fun T => cntF T.1 Fr) Ts
    have e : (d + 1) * (Ts.length + 1) = (d + 1) + (d + 1) * Ts.length := by lib_nat
    rw [e]
    exact Nat.add_le_add (h T (List.Mem.head _)) (long_sum Fr d Ts (fun T' hT' => h T' (List.Mem.tail _ hT')))

/-- **Greedy step**: some free variable and value kill at least (d+1)|Ts|/(2|Fr|) long terms. -/
theorem greedy_step (d j0 : Nat) (Fr : List Nat) (Ts : List Tm)
    (hl : forall T, List.Mem T Ts -> d + 1 ≤ cntF T.1 (j0 :: Fr)) :
    exists j b, List.Mem j (j0 :: Fr) /\ (d + 1) * Ts.length ≤ 2 * (Fr.length + 1) * kill j b Ts := by
  obtain ⟨j, hj, hs⟩ := max_mem (fun j => hits j Ts) j0 Fr
  obtain ⟨b, hb⟩ := best_b j Ts
  refine ⟨j, b, hj, ?_⟩
  have h1 := long_sum (j0 :: Fr) d Ts hl
  rw [<- sum_hits] at h1
  have e : 2 * (Fr.length + 1) * kill j b Ts = (Fr.length + 1) * (2 * kill j b Ts) := by lib_nat
  rw [e]
  exact Nat.le_trans h1 (Nat.le_trans hs (Nat.mul_le_mul_left _ hb))

end Found.Pnp2567

#print axioms Found.Pnp2567.le_tot
#print axioms Found.Pnp2567.sumN_add
#print axioms Found.Pnp2567.sumN_congr
#print axioms Found.Pnp2567.sumN_cnt
#print axioms Found.Pnp2567.sum_hits
#print axioms Found.Pnp2567.kill_sum
#print axioms Found.Pnp2567.best_b
#print axioms Found.Pnp2567.max_mem
#print axioms Found.Pnp2567.long_sum
#print axioms Found.Pnp2567.greedy_step
