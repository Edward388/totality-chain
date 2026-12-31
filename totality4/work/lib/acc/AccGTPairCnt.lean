/-
  lib/acc/AccGTPairCnt.lean — T46 shared library, P vs NP cell 5' (round 1658, MixLB route (g3), step 9): the degree
  sum of the related-pairs graph. For the graph adjQ P S of AccGTPairs (diagonal plus pairs of the gates u < S) on
  the inputs rg N = [N-1, …, 0], sumD (adjQ P S) (rg N) (rg N) <= N + 2 totP P S, where totP P S = Σ_{u<S} |P u| is
  the total number of AND_2 gates under the bottom MOD_m gates (sumD_adjQ). With AccGTTuran.turan_ind this gives an
  independent list of length about N^2 / (4 N + 8 totP). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTPairs
import lib.acc.AccGTTuran

namespace LibAccGTPairCnt
open LibAccGTClust (bv)
open LibAccGreedyInd (cntA)
open LibAccGTTuran (sumD)
open LibAccGTPairs (relL relS adjQ)
open LibMobius (beq_ne)

def rg : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rg n

def sL (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | v :: L => f v + sL f L

def sJ (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | S + 1 => sJ f S + f S

def sP (f : Nat × Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: Q => f p + sP f Q

def totP (P : Nat → List (Nat × Nat)) (S : Nat) : Nat := sJ (fun u => (P u).length) S

theorem sL_le (f g : Nat → Nat) (h : ∀ u, f u ≤ g u) : ∀ L : List Nat, sL f L ≤ sL g L
  | [] => Nat.le_refl 0
  | v :: L => Nat.add_le_add (h v) (sL_le f g h L)

theorem sL_add (f g : Nat → Nat) : ∀ L : List Nat, sL (fun u => f u + g u) L = sL f L + sL g L
  | [] => rfl
  | v :: L => by
    show f v + g v + sL (fun u => f u + g u) L = f v + sL f L + (g v + sL g L)
    rw [sL_add f g L]
    generalize f v = a
    generalize g v = b
    generalize sL f L = c
    generalize sL g L = d
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm b c d]

theorem sL_mulL (a : Nat) (f : Nat → Nat) : ∀ L : List Nat, sL (fun u => a * f u) L = a * sL f L
  | [] => (Nat.mul_zero a).symm
  | v :: L => by
    show a * f v + sL (fun u => a * f u) L = a * (f v + sL f L)
    rw [sL_mulL a f L, Nat.left_distrib]

theorem sL_zero : ∀ L : List Nat, sL (fun _ => 0) L = 0
  | [] => rfl
  | _ :: L => by
    show 0 + sL (fun _ => 0) L = 0
    rw [sL_zero L]

theorem sL_swapJ (F : Nat → Nat → Nat) (L : List Nat) : ∀ S, sL (fun v => sJ (fun j => F j v) S) L = sJ (fun j => sL (F j) L) S
  | 0 => sL_zero L
  | S + 1 => by
    show sL (fun v => sJ (fun j => F j v) S + F S v) L = sJ (fun j => sL (F j) L) S + sL (F S) L
    rw [sL_add, sL_swapJ F L S]

theorem sL_swapP (F : Nat × Nat → Nat → Nat) (L : List Nat) : ∀ Q : List (Nat × Nat),
    sL (fun v => sP (fun p => F p v) Q) L = sP (fun p => sL (F p) L) Q
  | [] => sL_zero L
  | p :: Q => by
    show sL (fun v => F p v + sP (fun p => F p v) Q) L = sL (F p) L + sP (fun p => sL (F p) L) Q
    rw [sL_add, sL_swapP F L Q]

theorem sJ_le (f g : Nat → Nat) (h : ∀ j, f j ≤ g j) : ∀ S, sJ f S ≤ sJ g S
  | 0 => Nat.le_refl 0
  | S + 1 => Nat.add_le_add (sJ_le f g h S) (h S)

theorem sP_le (f g : Nat × Nat → Nat) (h : ∀ p, f p ≤ g p) : ∀ Q : List (Nat × Nat), sP f Q ≤ sP g Q
  | [] => Nat.le_refl 0
  | p :: Q => Nat.add_le_add (h p) (sP_le f g h Q)

theorem sP_one : ∀ Q : List (Nat × Nat), sP (fun _ => 1) Q = Q.length
  | [] => rfl
  | _ :: Q => by
    show 1 + sP (fun _ => 1) Q = Q.length + 1
    rw [sP_one Q, Nat.add_comm]

theorem sL_one : ∀ n, sL (fun _ => 1) (rg n) = n
  | 0 => rfl
  | n + 1 => by
    show 1 + sL (fun _ => 1) (rg n) = n + 1
    rw [sL_one n, Nat.add_comm]

theorem bv_or (a b : Bool) : bv (a || b) ≤ bv a + bv b := by
  cases a <;> cases b
  · exact Nat.le_refl 0
  · exact Nat.le_refl 1
  · exact Nat.le_refl 1
  · exact Nat.le_succ 1

theorem bv_and (a b : Bool) : bv (a && b) = bv a * bv b := by
  cases a <;> cases b <;> rfl

theorem bv_le1 (a : Bool) : bv a ≤ 1 := by
  cases a
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

theorem one_zero (c : Nat) : ∀ n, n ≤ c → sL (fun u => bv (Nat.beq c u)) (rg n) = 0
  | 0, _ => rfl
  | n + 1, h => by
    show bv (Nat.beq c n) + sL (fun u => bv (Nat.beq c u)) (rg n) = 0
    rw [beq_ne (Nat.ne_of_gt h), one_zero c n (Nat.le_of_succ_le h)]
    rfl

theorem one_pt (c : Nat) : ∀ n, sL (fun u => bv (Nat.beq c u)) (rg n) ≤ 1
  | 0 => Nat.zero_le 1
  | n + 1 => by
    show bv (Nat.beq c n) + sL (fun u => bv (Nat.beq c u)) (rg n) ≤ 1
    cases hb : Nat.beq c n with
    | true =>
      rw [Nat.eq_of_beq_eq_true hb, one_zero n n (Nat.le_refl n)]
      exact Nat.le_refl 1
    | false =>
      show 0 + _ ≤ 1
      rw [Nat.zero_add]
      exact one_pt c n

theorem dbl (a b N : Nat) :
    sL (fun v => sL (fun u => bv (Nat.beq a v) * bv (Nat.beq b u)) (rg N)) (rg N) ≤ 1 := by
  have e : ∀ v, sL (fun u => bv (Nat.beq a v) * bv (Nat.beq b u)) (rg N) ≤ bv (Nat.beq a v) := by
    intro v
    rw [sL_mulL]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (one_pt b N)) (Nat.le_of_eq (Nat.mul_one _))
  exact Nat.le_trans (sL_le _ _ e (rg N)) (one_pt a N)

theorem relL_le (u v : Nat) : ∀ Q : List (Nat × Nat),
    bv (relL u v Q) ≤ sP (fun p => bv (Nat.beq p.1 u) * bv (Nat.beq p.2 v)) Q
  | [] => Nat.le_refl 0
  | p :: Q => by
    show bv ((Nat.beq p.1 u && Nat.beq p.2 v) || relL u v Q) ≤
      bv (Nat.beq p.1 u) * bv (Nat.beq p.2 v) + sP (fun p => bv (Nat.beq p.1 u) * bv (Nat.beq p.2 v)) Q
    rw [← bv_and]
    exact Nat.le_trans (bv_or _ _) (Nat.add_le_add_left (relL_le u v Q) _)

theorem relS_le (P : Nat → List (Nat × Nat)) (u v : Nat) : ∀ S, bv (relS P u v S) ≤ sJ (fun j => bv (relL u v (P j))) S
  | 0 => Nat.le_refl 0
  | S + 1 => Nat.le_trans (bv_or _ _) (Nat.add_le_add_right (relS_le P u v S) _)

/-- Σ_v Σ_u [relS v u] <= totP, both orientations. -/
theorem relS_sum (P : Nat → List (Nat × Nat)) (S N : Nat) (sw : Bool) :
    sL (fun v => sL (fun u => bv (relS P (cond sw u v) (cond sw v u) S)) (rg N)) (rg N) ≤ totP P S := by
  have h1 : ∀ v u, bv (relS P (cond sw u v) (cond sw v u) S) ≤
      sJ (fun j => sP (fun p => bv (Nat.beq (cond sw p.2 p.1) v) * bv (Nat.beq (cond sw p.1 p.2) u)) (P j)) S := by
    intro v u
    refine Nat.le_trans (relS_le P _ _ S) (sJ_le _ _ (fun j => Nat.le_trans (relL_le _ _ (P j)) (sP_le _ _ (fun p => ?_) (P j))) S)
    cases sw
    · exact Nat.le_refl _
    · exact Nat.le_of_eq (Nat.mul_comm _ _)
  refine Nat.le_trans (sL_le _ _ (fun v => sL_le _ _ (h1 v) (rg N)) (rg N)) ?_
  rw [sL_le_eq1 P S N sw]
  exact sJ_le _ _ (fun j => Nat.le_trans (sP_le _ _ (fun p => dbl _ _ N) (P j)) (Nat.le_of_eq (sP_one (P j)))) S
where
  sL_le_eq1 (P : Nat → List (Nat × Nat)) (S N : Nat) (sw : Bool) :
      sL (fun v => sL (fun u => sJ (fun j => sP (fun p => bv (Nat.beq (cond sw p.2 p.1) v) * bv (Nat.beq (cond sw p.1 p.2) u)) (P j)) S) (rg N)) (rg N) =
      sJ (fun j => sP (fun p => sL (fun v => sL (fun u => bv (Nat.beq (cond sw p.2 p.1) v) * bv (Nat.beq (cond sw p.1 p.2) u)) (rg N)) (rg N)) (P j)) S := by
    have e1 : ∀ v, sL (fun u => sJ (fun j => sP (fun p => bv (Nat.beq (cond sw p.2 p.1) v) * bv (Nat.beq (cond sw p.1 p.2) u)) (P j)) S) (rg N) =
        sJ (fun j => sP (fun p => sL (fun u => bv (Nat.beq (cond sw p.2 p.1) v) * bv (Nat.beq (cond sw p.1 p.2) u)) (rg N)) (P j)) S := by
      intro v
      rw [sL_swapJ (fun j u => sP (fun p => bv (Nat.beq (cond sw p.2 p.1) v) * bv (Nat.beq (cond sw p.1 p.2) u)) (P j)) (rg N) S]
      exact sJ_congr _ _ (fun j => sL_swapP (fun p u => bv (Nat.beq (cond sw p.2 p.1) v) * bv (Nat.beq (cond sw p.1 p.2) u)) (rg N) (P j)) S
    rw [sL_congr _ _ e1 (rg N), sL_swapJ (fun j v => sP (fun p => sL (fun u => bv (Nat.beq (cond sw p.2 p.1) v) * bv (Nat.beq (cond sw p.1 p.2) u)) (rg N)) (P j)) (rg N) S]
    exact sJ_congr _ _ (fun j => sL_swapP (fun p v => sL (fun u => bv (Nat.beq (cond sw p.2 p.1) v) * bv (Nat.beq (cond sw p.1 p.2) u)) (rg N)) (rg N) (P j)) S
  sL_congr (f g : Nat → Nat) (h : ∀ u, f u = g u) : ∀ L : List Nat, sL f L = sL g L
    | [] => rfl
    | v :: L => by
      show f v + sL f L = g v + sL g L
      rw [h v, sL_congr f g h L]
  sJ_congr (f g : Nat → Nat) (h : ∀ j, f j = g j) : ∀ S, sJ f S = sJ g S
    | 0 => rfl
    | S + 1 => by
      show sJ f S + f S = sJ g S + g S
      rw [h S, sJ_congr f g h S]

theorem cntA_sL (adj : Nat → Nat → Bool) (v : Nat) : ∀ L : List Nat, cntA adj v L = sL (fun u => bv (adj v u)) L
  | [] => rfl
  | u :: L => by
    show cond (adj v u) 1 0 + cntA adj v L = bv (adj v u) + sL (fun u => bv (adj v u)) L
    rw [cntA_sL adj v L]
    rfl

theorem sumD_sL (adj : Nat → Nat → Bool) (L0 : List Nat) : ∀ L : List Nat, sumD adj L0 L = sL (fun v => cntA adj v L0) L
  | [] => rfl
  | v :: L => by
    show cntA adj v L0 + sumD adj L0 L = cntA adj v L0 + sL (fun v => cntA adj v L0) L
    rw [sumD_sL adj L0 L]

/-- **the degree sum of the related-pairs graph.** -/
theorem sumD_adjQ (P : Nat → List (Nat × Nat)) (S N : Nat) :
    sumD (adjQ P S) (rg N) (rg N) ≤ N + 2 * totP P S := by
  rw [sumD_sL]
  have h1 : ∀ v, cntA (adjQ P S) v (rg N) ≤
      sL (fun u => bv (Nat.beq v u)) (rg N) + sL (fun u => bv (relS P v u S)) (rg N) + sL (fun u => bv (relS P u v S)) (rg N) := by
    intro v
    rw [cntA_sL, ← sL_add, ← sL_add]
    exact sL_le _ _ (fun u => Nat.le_trans (bv_or _ _) (Nat.add_le_add_right (bv_or _ _) _)) (rg N)
  refine Nat.le_trans (sL_le _ _ h1 (rg N)) ?_
  rw [sL_add, sL_add]
  have hA : sL (fun v => sL (fun u => bv (Nat.beq v u)) (rg N)) (rg N) ≤ N :=
    Nat.le_trans (sL_le _ _ (fun v => one_pt v N) (rg N)) (Nat.le_of_eq (sL_one N))
  have hB := relS_sum P S N false
  have hC := relS_sum P S N true
  have e2 : 2 * totP P S = totP P S + totP P S := Nat.two_mul _
  rw [e2, ← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add hA hB) hC

end LibAccGTPairCnt

#print axioms LibAccGTPairCnt.sL_le
#print axioms LibAccGTPairCnt.sL_add
#print axioms LibAccGTPairCnt.sL_mulL
#print axioms LibAccGTPairCnt.sL_zero
#print axioms LibAccGTPairCnt.sL_swapJ
#print axioms LibAccGTPairCnt.sL_swapP
#print axioms LibAccGTPairCnt.sJ_le
#print axioms LibAccGTPairCnt.sP_le
#print axioms LibAccGTPairCnt.sP_one
#print axioms LibAccGTPairCnt.sL_one
#print axioms LibAccGTPairCnt.bv_or
#print axioms LibAccGTPairCnt.bv_and
#print axioms LibAccGTPairCnt.bv_le1
#print axioms LibAccGTPairCnt.one_zero
#print axioms LibAccGTPairCnt.one_pt
#print axioms LibAccGTPairCnt.dbl
#print axioms LibAccGTPairCnt.relL_le
#print axioms LibAccGTPairCnt.relS_le
#print axioms LibAccGTPairCnt.relS_sum
#print axioms LibAccGTPairCnt.cntA_sL
#print axioms LibAccGTPairCnt.sumD_sL
#print axioms LibAccGTPairCnt.sumD_adjQ
