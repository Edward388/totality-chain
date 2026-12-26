/-
  lib/acc/AccAsgAvg.lean — T46 shared library, P vs NP cell 5' (round 756). **Averaging the won pairs over chunk
  remainders.** Let L_0 .. L_(q-1) be lists such that every input of the set S of gate g is missing from at most one
  of them (as for the remainders rm E (i t) t of one list, AccChunk.rm_cover). Every pair won by g lies inside all but
  at most two of the L_i, so q * aG <= sum over i of X_i + 2 * aG, where X_i counts the pairs won by g inside L_i
  (asg_avg).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAsgBound
namespace LibAccAsgAvg
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccHashSum (gsum_add gsum_swap)
open LibAccFacetList (memB)
open LibAccAssign (win win_spec sum_zero)
open LibAccAsgBound (aG)

theorem at_most_one (a : Nat → Bool) : ∀ q, (∀ i j, i < q → j < q → i ≠ j → (a i || a j) = true) →
    gsum (fun i => ind (!a i)) q ≤ 1
  | 0, _ => Nat.zero_le 1
  | q + 1, h => by
    show gsum (fun i => ind (!a i)) q + ind (!a q) ≤ 1
    cases e : a q
    · have z : gsum (fun i => ind (!a i)) q = 0 := sum_zero _ q (fun i hi => by
        have c := h i q (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self q) (Nat.ne_of_lt hi)
        rw [e, Bool.or_false] at c
        rw [c]; rfl)
      rw [z]; exact Nat.le_refl 1
    · exact at_most_one a q (fun i j hi hj hne => h i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hne)

theorem cover3 (a b : Nat → Bool) : ∀ q,
    q ≤ gsum (fun i => ind (a i && b i)) q + gsum (fun i => ind (!a i)) q + gsum (fun i => ind (!b i)) q
  | 0 => Nat.le_refl 0
  | q + 1 => by
    show q + 1 ≤ (gsum (fun i => ind (a i && b i)) q + ind (a q && b q)) + (gsum (fun i => ind (!a i)) q + ind (!a q))
      + (gsum (fun i => ind (!b i)) q + ind (!b q))
    have ih := cover3 a b q
    have pt : 1 ≤ ind (a q && b q) + ind (!a q) + ind (!b q) := by cases a q <;> cases b q <;> decide
    have e : (gsum (fun i => ind (a i && b i)) q + ind (a q && b q)) + (gsum (fun i => ind (!a i)) q + ind (!a q))
        + (gsum (fun i => ind (!b i)) q + ind (!b q))
        = (gsum (fun i => ind (a i && b i)) q + gsum (fun i => ind (!a i)) q + gsum (fun i => ind (!b i)) q)
          + (ind (a q && b q) + ind (!a q) + ind (!b q)) := by
      generalize gsum (fun i => ind (a i && b i)) q = A
      generalize gsum (fun i => ind (!a i)) q = B
      generalize gsum (fun i => ind (!b i)) q = C
      generalize ind (a q && b q) = d1
      generalize ind (!a q) = d2
      generalize ind (!b q) = d3
      lib_nat
    rw [e]; exact Nat.add_le_add ih pt

theorem pt_avg (q : Nat) (f : Bool) (a b : Nat → Bool)
    (h : f = true → (∀ i j, i < q → j < q → i ≠ j → (a i || a j) = true) ∧
      (∀ i j, i < q → j < q → i ≠ j → (b i || b j) = true)) :
    q * ind f ≤ gsum (fun i => ind (f && (a i && b i))) q + 2 * ind f := by
  cases f
  · show q * 0 ≤ _; rw [Nat.mul_zero]; exact Nat.zero_le _
  · obtain ⟨ha, hb⟩ := h rfl
    have c := cover3 a b q
    have c1 := at_most_one a q ha
    have c2 := at_most_one b q hb
    have e : gsum (fun i => ind (true && (a i && b i))) q = gsum (fun i => ind (a i && b i)) q :=
      gsum_congr _ _ q (fun i _ => by rw [Bool.true_and])
    show q * 1 ≤ gsum (fun i => ind (true && (a i && b i))) q + 2 * 1
    rw [e, Nat.mul_one]
    have t : gsum (fun i => ind (!a i)) q + gsum (fun i => ind (!b i)) q ≤ 2 := Nat.add_le_add c1 c2
    exact Nat.le_trans c (by rw [Nat.add_assoc]; exact Nat.add_le_add_left t _)

/-- **Averaging over the chunk remainders.** -/
theorem asg_avg (n r q : Nat) (P : Nat → Nat → Nat → Bool) (w : Nat → Nat) (g : Nat) (S : Nat → Bool)
    (Ls : Nat → List Nat)
    (hP : ∀ x y, P x y g = true → S x = true ∧ S y = true)
    (hone : ∀ x, S x = true → ∀ i j, i < q → j < q → i ≠ j → (memB (Ls i) x || memB (Ls j) x) = true) :
    q * aG n r P w g ≤ gsum (fun i => gsum (fun x => gsum (fun y =>
        ind ((!Nat.beq x y && win (P x y) w r g) && (memB (Ls i) x && memB (Ls i) y))) n) n) q
      + 2 * aG n r P w g := by
  have pt : ∀ x y, q * ind (!Nat.beq x y && win (P x y) w r g)
      ≤ gsum (fun i => ind ((!Nat.beq x y && win (P x y) w r g) && (memB (Ls i) x && memB (Ls i) y))) q
        + 2 * ind (!Nat.beq x y && win (P x y) w r g) := by
    intro x y
    refine pt_avg q _ (fun i => memB (Ls i) x) (fun i => memB (Ls i) y) (fun hf => ?_)
    have hw : win (P x y) w r g = true := by
      cases e : win (P x y) w r g
      · rw [e, Bool.and_false] at hf; exact Bool.noConfusion hf
      · rfl
    have m := hP x y (win_spec (P x y) w r g hw).1
    exact ⟨hone x m.1, hone y m.2⟩
  show q * gsum (fun x => gsum (fun y => ind (!Nat.beq x y && win (P x y) w r g)) n) n ≤ _
  rw [← gsum_mul]
  refine Nat.le_trans (gsum_le _ _ n (fun x _ => by
    rw [← gsum_mul]
    exact gsum_le _ _ n (fun y _ => pt x y))) ?_
  have e : gsum (fun x => gsum (fun y =>
        gsum (fun i => ind ((!Nat.beq x y && win (P x y) w r g) && (memB (Ls i) x && memB (Ls i) y))) q
          + 2 * ind (!Nat.beq x y && win (P x y) w r g)) n) n
      = gsum (fun x => gsum (fun y =>
          gsum (fun i => ind ((!Nat.beq x y && win (P x y) w r g) && (memB (Ls i) x && memB (Ls i) y))) q) n) n
        + 2 * aG n r P w g := by
    show _ = _ + 2 * gsum (fun x => gsum (fun y => ind (!Nat.beq x y && win (P x y) w r g)) n) n
    rw [← gsum_mul, ← gsum_add]
    exact gsum_congr _ _ n (fun x _ => by rw [← gsum_mul, ← gsum_add])
  rw [e]
  refine Nat.add_le_add_right (Nat.le_of_eq ?_) _
  rw [gsum_congr _ (fun x => gsum (fun i => gsum (fun y =>
      ind ((!Nat.beq x y && win (P x y) w r g) && (memB (Ls i) x && memB (Ls i) y))) n) q) n
      (fun x _ => gsum_swap (fun y i => ind ((!Nat.beq x y && win (P x y) w r g) && (memB (Ls i) x && memB (Ls i) y))) q n)]
  exact gsum_swap (fun x i => gsum (fun y =>
      ind ((!Nat.beq x y && win (P x y) w r g) && (memB (Ls i) x && memB (Ls i) y))) n) q n

end LibAccAsgAvg

#print axioms LibAccAsgAvg.at_most_one
#print axioms LibAccAsgAvg.cover3
#print axioms LibAccAsgAvg.pt_avg
#print axioms LibAccAsgAvg.asg_avg
