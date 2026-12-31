/-
  lib/acc/AccFreeCount.lean — T46 shared library (P vs NP cell 5' round 1734, route (c1), the count Q).
  For a list of gates Gs (Bool predicates on inputs u < n), the total sharing count Q = sum_u nb u of
  LibAccSmallLayer is at most the sum of the squared gate sizes: Q <= sum_g |g|^2 (q_le_sq); if every gate has at
  most s inputs below n, Q <= |Gs| * s * s (q_le_len). With LibAccSmallLayer.small_layer this gives the free-set
  bound n (T + 1) <= |R| (T + 1)^2 + |Gs| s^2 for the supports of LibAccDepSup (s = f^D by LibAccDepSize).
    sq, lsum, share_le, lsum_le, lsum_add, sumN_lsum, sumN_cmul, sq_prod, q_le_sq, q_le_len
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSmallLayer

namespace LibAccFreeCount
set_option autoImplicit false
open LibAccNorHit (sumN sumN_add sumN_le sumN_congr sumN_mulR)
open LibAccSmallLayer (share nb)

/-- number of inputs of g below n. -/
def sq (g : Nat → Bool) (n : Nat) : Nat := sumN (fun u => cond (g u) 1 0) n

/-- sum over a list of gates. -/
def lsum (k : (Nat → Bool) → Nat) : List (Nat → Bool) → Nat
  | [] => 0
  | g :: Gs => k g + lsum k Gs

theorem c_or (a b : Bool) : cond (a || b) 1 0 ≤ cond a 1 0 + cond b 1 0 := by
  cases a with
  | false => cases b with
    | false => exact Nat.le_refl 0
    | true => exact Nat.le_refl 1
  | true => cases b with
    | false => exact Nat.le_refl 1
    | true => exact Nat.le_succ 1

theorem c_and (a b : Bool) : cond (a && b) 1 0 = cond a 1 0 * cond b 1 0 := by
  cases a <;> cases b <;> rfl

theorem share_le (u w : Nat) : ∀ Gs, cond (share Gs u w) 1 0 ≤ lsum (fun g => cond (g u && g w) 1 0) Gs
  | [] => Nat.le_refl 0
  | g :: Gs => Nat.le_trans (c_or _ _) (Nat.add_le_add_left (share_le u w Gs) _)

theorem lsum_le (k k' : (Nat → Bool) → Nat) (h : ∀ g, k g ≤ k' g) : ∀ Gs, lsum k Gs ≤ lsum k' Gs
  | [] => Nat.le_refl 0
  | g :: Gs => Nat.add_le_add (h g) (lsum_le k k' h Gs)

theorem lsum_add (k k' : (Nat → Bool) → Nat) : ∀ Gs, lsum (fun g => k g + k' g) Gs = lsum k Gs + lsum k' Gs
  | [] => rfl
  | g :: Gs => by
    show (k g + k' g) + lsum (fun g => k g + k' g) Gs = (k g + lsum k Gs) + (k' g + lsum k' Gs)
    rw [lsum_add k k' Gs, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (k' g) (lsum k Gs) (lsum k' Gs)]

/-- sums over inputs and over gates commute. -/
theorem sumN_lsum (k : (Nat → Bool) → Nat → Nat) (Gs : List (Nat → Bool)) : ∀ n,
    sumN (fun u => lsum (fun g => k g u) Gs) n = lsum (fun g => sumN (k g) n) Gs
  | 0 => (lsum_zero Gs).symm
  | n + 1 => by
    show sumN (fun u => lsum (fun g => k g u) Gs) n + lsum (fun g => k g n) Gs = lsum (fun g => sumN (k g) n + k g n) Gs
    rw [sumN_lsum k Gs n, lsum_add (fun g => sumN (k g) n) (fun g => k g n) Gs]
where
  lsum_zero : ∀ Gs : List (Nat → Bool), lsum (fun _ => 0) Gs = 0
    | [] => rfl
    | _ :: Gs => by show 0 + lsum (fun _ => 0) Gs = 0; rw [lsum_zero Gs]

theorem sumN_cmul (c : Nat) (a : Nat → Nat) : ∀ n, sumN (fun u => c * a u) n = c * sumN a n
  | 0 => (Nat.mul_zero c).symm
  | n + 1 => by
    show sumN (fun u => c * a u) n + c * a n = c * (sumN a n + a n)
    rw [sumN_cmul c a n, Nat.left_distrib]

/-- the double sum of a product indicator is the squared size. -/
theorem sq_prod (g : Nat → Bool) (n : Nat) :
    sumN (fun u => sumN (fun w => cond (g u && g w) 1 0) n) n = sq g n * sq g n := by
  have e1 : ∀ u, u < n → sumN (fun w => cond (g u && g w) 1 0) n = cond (g u) 1 0 * sq g n := fun u _ => by
    rw [sumN_congr (fun w => cond (g u && g w) 1 0) (fun w => cond (g u) 1 0 * cond (g w) 1 0) n
      (fun w _ => c_and (g u) (g w))]
    exact sumN_cmul (cond (g u) 1 0) (fun w => cond (g w) 1 0) n
  rw [sumN_congr _ _ n e1]
  exact sumN_mulR (fun u => cond (g u) 1 0) (sq g n) n

/-- **q_le_sq**: Q <= sum over gates of |g|^2. -/
theorem q_le_sq (Gs : List (Nat → Bool)) (n : Nat) : sumN (nb Gs n) n ≤ lsum (fun g => sq g n * sq g n) Gs := by
  have p1 : ∀ u, u < n → nb Gs n u ≤ lsum (fun g => sumN (fun w => cond (g u && g w) 1 0) n) Gs := fun u _ => by
    show sumN (fun w => cond (share Gs u w) 1 0) n ≤ _
    rw [← sumN_lsum (fun g w => cond (g u && g w) 1 0) Gs n]
    exact sumN_le _ _ n (fun w _ => share_le u w Gs)
  refine Nat.le_trans (sumN_le _ _ n p1) (Nat.le_of_eq ?_)
  rw [sumN_lsum (fun g u => sumN (fun w => cond (g u && g w) 1 0) n) Gs n]
  exact lsum_congr Gs
where
  lsum_congr : ∀ Gs : List (Nat → Bool), lsum (fun g => sumN (fun u => sumN (fun w => cond (g u && g w) 1 0) n) n) Gs =
      lsum (fun g => sq g n * sq g n) Gs
    | [] => rfl
    | g :: Gs => by
      show sumN (fun u => sumN (fun w => cond (g u && g w) 1 0) n) n + _ = sq g n * sq g n + _
      rw [sq_prod g n, lsum_congr Gs]

/-- **q_le_len**: if every gate has at most s inputs, Q <= |Gs| * s * s. -/
theorem q_le_len (n s : Nat) : ∀ Gs : List (Nat → Bool), (∀ g, LibAccSmallLayer.MemF g Gs → sq g n ≤ s) →
    sumN (nb Gs n) n ≤ Gs.length * (s * s)
  | Gs, h => Nat.le_trans (q_le_sq Gs n) (len_bd Gs h)
where
  len_bd : ∀ Gs : List (Nat → Bool), (∀ g, LibAccSmallLayer.MemF g Gs → sq g n ≤ s) →
      lsum (fun g => sq g n * sq g n) Gs ≤ Gs.length * (s * s)
    | [], _ => Nat.zero_le _
    | g :: Gs, h => by
      show sq g n * sq g n + lsum (fun g => sq g n * sq g n) Gs ≤ (Gs.length + 1) * (s * s)
      rw [Nat.succ_mul, Nat.add_comm (Gs.length * (s * s))]
      have hg := h g (Or.inl rfl)
      exact Nat.add_le_add (Nat.mul_le_mul hg hg) (len_bd Gs (fun g' hm => h g' (Or.inr hm)))

end LibAccFreeCount

#print axioms LibAccFreeCount.c_or
#print axioms LibAccFreeCount.c_and
#print axioms LibAccFreeCount.share_le
#print axioms LibAccFreeCount.lsum_le
#print axioms LibAccFreeCount.lsum_add
#print axioms LibAccFreeCount.sumN_lsum
#print axioms LibAccFreeCount.sumN_cmul
#print axioms LibAccFreeCount.sq_prod
#print axioms LibAccFreeCount.q_le_sq
#print axioms LibAccFreeCount.q_le_len
