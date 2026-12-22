import lib.acc.AccDep3Avg
/-
  lib/acc/AccDep3Sq.lean — T46 shared library, P vs NP cell 5' (round 409, wall W60/depth 3: conflicts paid by bottom
  fan-in squares). Each conflict pair of inputs shares a bottom gate, so the total number of conflicts is at most
  the sum over bottom gates of w_t^2, w_t = number of nonzero weights of gate t (deg_sum, via anyN_le and
  sq_sum). dep3_sq: if 2 sum_t w_t^2 ≤ (D+1) n, at most half the inputs have more than D conflicts, and a depth-3
  MOD_6 circuit (any output map) computing MOD_q has some K with n ≤ 2 (D+1)(6uK+6u) and
  2KJ ≤ 8(12+2Q) W_m + K whenever 8(12+2Q) 2^J ≤ K.
    anyN_le, sq_sum, deg_sum, add_cancel_r, dep3_sq
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Sq
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccHashSum (gsum_add gsum_swap)
open LibAccHashAvg (cX)
open LibAccHashCnt (ind)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm)
open LibAccZsWin (anyN)
open LibAccIndep (gsum_le' sumD)
open LibAccDep3Indep (cfl)
open LibAccDep3Avg (deg Yd markov dep3_avg)

theorem anyN_le (f : Nat → Bool) : ∀ R, cond (anyN f R) 1 0 ≤ gsum (fun t => cond (f t) 1 0) R
  | 0 => Nat.le_refl 0
  | R + 1 => by
    show cond (anyN f R || f R) 1 0 ≤ gsum (fun t => cond (f t) 1 0) R + cond (f R) 1 0
    have ih := anyN_le f R
    cases f R with
    | true =>
      cases anyN f R with
      | true => exact Nat.le_add_left 1 _
      | false => exact Nat.le_add_left 1 _
    | false =>
      cases h : anyN f R with
      | true => rw [h] at ih; exact ih
      | false => exact Nat.zero_le _

/-- **Pairs inside one set:** the number of ordered pairs is the square. -/
theorem sq_sum (a : Nat → Bool) (n : Nat) :
    gsum (fun j => gsum (fun j' => cond (a j && a j') 1 0) n) n = cX a n * cX a n := by
  have inner : ∀ j, gsum (fun j' => cond (a j && a j') 1 0) n = cond (a j) (cX a n) 0 := by
    intro j
    cases a j with
    | false => exact LibAccZsBlk.gsum_zero' _ n (fun _ _ => rfl)
    | true => rfl
  rw [gsum_congr _ _ n (fun j _ => inner j), sumD a (cX a n) n]
  rfl

/-- **Total conflicts ≤ sum of squared bottom fan-ins.** -/
theorem deg_sum (ab : Nat → Nat → Nat) (R n : Nat) :
    gsum (fun j => deg ab R n j) n ≤ gsum (fun t => cX (Ns ab t) n * cX (Ns ab t) n) R := by
  have h1 : gsum (fun j => deg ab R n j) n
      ≤ gsum (fun j => gsum (fun j' => gsum (fun t => cond (Ns ab t j && Ns ab t j') 1 0) R) n) n :=
    gsum_le' _ _ n (fun j _ => gsum_le' _ _ n (fun j' _ => anyN_le (fun t => Ns ab t j && Ns ab t j') R))
  refine Nat.le_trans h1 (Nat.le_of_eq ?_)
  rw [gsum_congr _ _ n (fun j _ => gsum_swap (fun j' t => cond (Ns ab t j && Ns ab t j') 1 0) R n),
    gsum_swap (fun j t => gsum (fun j' => cond (Ns ab t j && Ns ab t j') 1 0) n) R n]
  exact gsum_congr _ _ R (fun t _ => sq_sum (Ns ab t) n)

theorem add_cancel_r (a b : Nat) : ∀ c, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => add_cancel_r a b c (Nat.le_of_succ_le_succ h)

/-- **Depth-3 bound from the squared bottom fan-ins.** -/
theorem dep3_sq (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r u D : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hW : 2 * gsum (fun t => cX (Ns ab t) n * cX (Ns ab t) n) R ≤ (D + 1) * n)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∃ K, n ≤ 2 * ((D + 1) * (K * (6 * u) + 6 * u)) ∧ ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K →
      2 * K * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + K := by
  match dep3_avg Q h6 n R r u D ab hb wm hm T hu0 hu hc with
  | ⟨K, hK, hJ⟩ =>
    refine ⟨K, ?_, hJ⟩
    have hm := markov ab R n D
    have hd := deg_sum ab R n
    have hY : (D + 1) * (2 * cntS (fun j => !Yd ab R n D j) n) ≤ (D + 1) * n := by
      have e : (D + 1) * (2 * cntS (fun j => !Yd ab R n D j) n) = 2 * ((D + 1) * cntS (fun j => !Yd ab R n D j) n) := by
        generalize cntS (fun j => !Yd ab R n D j) n = y
        lib_nat
      rw [e]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans hm hd)) hW
    have hY' : 2 * cntS (fun j => !Yd ab R n D j) n ≤ n := Nat.le_of_mul_le_mul_left hY (Nat.succ_pos D)
    generalize hA : (D + 1) * (K * (6 * u) + 6 * u) = A at hK
    generalize hy : cntS (fun j => !Yd ab R n D j) n = y at hK hY'
    have h2 : n + n ≤ (A + A) + n := by
      have : n + n ≤ (A + y) + (A + y) := Nat.add_le_add hK hK
      refine Nat.le_trans this (Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add_left hY' (A + A)))
      generalize A = a
      lib_nat
    have h3 : n ≤ A + A := add_cancel_r n (A + A) n h2
    refine Nat.le_trans h3 (Nat.le_of_eq ?_)
    generalize A = a
    lib_nat

end LibAccDep3Sq

#print axioms LibAccDep3Sq.anyN_le
#print axioms LibAccDep3Sq.sq_sum
#print axioms LibAccDep3Sq.deg_sum
#print axioms LibAccDep3Sq.add_cancel_r
#print axioms LibAccDep3Sq.dep3_sq
