/-
  lib/Q3Form.lean — T46 shared library, cycle 646 (G410b): Q3 of the e4 recursion in terms of block quantities.

  Any commutative ring, M (n+1)², c_t = M_{t+1,0}, N = sh M:
    q_split     q t r s = c_t·m2(N; r, s) − F(r, s) − F(s, r),  F(r, s) = N_tr c_r N_ss − N_tr N_rs c_s
    Q3_form     Q3_t = c_t e₂(N) − ((Nc)_t tr N − Σ_l N_tl (Nc)_l)
    sumQ3       Σ_t b_t Q3_t = (b·c) e₂(N) − (bNc·tr N − bN²c)
  Lean 4 core only, no axioms.
-/
import lib.Tr4

namespace LibQ3Form
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibCharQuad LibE4Rec LibPermRows LibE2Minors LibNewtonGen3 LibTr4

variable {R : Type} (K : CRing R) (n : Nat) (M : Nat → Nat → R)

def F (t r s : Nat) : R :=
  K.add (K.mul (M (t + 1) (r + 1)) (K.mul (M (r + 1) 0) (M (s + 1) (s + 1)))) (K.neg (K.mul (M (t + 1) (r + 1)) (K.mul (M (r + 1) (s + 1)) (M (s + 1) 0))))

theorem q_split (t r s : Nat) : q K M t r s = K.add (K.add (K.mul (M (t + 1) 0) (m2 K (sh M) r s)) (K.neg (F K M t r s))) (K.neg (F K M t s r)) := by
  unfold q d3 m2 F sh; dsimp only; lib_ring

theorem F_diag (t r : Nat) : F K M t r r = K.zero := by unfold F; generalize M (t + 1) (r + 1) = a; generalize M (r + 1) 0 = b; generalize M (r + 1) (r + 1) = c; lib_ring

theorem dsub (f g : Nat → Nat → R) (l : List Nat) :
    sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.add (f r s) (K.neg (g r s))) l) l
      = K.add (sum (toSemi K) (fun r => sum (toSemi K) (fun s => f r s) l) l) (K.neg (sum (toSemi K) (fun r => sum (toSemi K) (fun s => g r s) l) l)) := by
  refine Eq.trans (sum_ext (toSemi K) _ (fun r => K.add (sum (toSemi K) (fun s => f r s) l) (K.neg (sum (toSemi K) (fun s => g r s) l))) (fun r => by
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    exact congr (congrArg K.add rfl) (LibSum.sum_neg K _ _)) _) ?_
  refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
  exact congr (congrArg K.add rfl) (LibSum.sum_neg K _ _)

theorem FF (t : Nat) : sum (toSemi K) (fun r => sum (toSemi K) (fun s => F K M t r s) (rng n)) (rng n)
    = K.add (K.mul (Nc K n M t) (trace (toSemi K) n (sh M)))
        (K.neg (sum (toSemi K) (fun l => K.mul (M (t + 1) (l + 1)) (Nc K n M l)) (rng n))) := by
  unfold F
  refine Eq.trans (sum_ext (toSemi K) _ (fun r => K.add (K.mul (K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (trace (toSemi K) n (sh M)))
      (K.neg (K.mul (M (t + 1) (r + 1)) (Nc K n M r)))) (fun r => by
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    rw [LibSum.sum_neg K]
    have e1 : sum (toSemi K) (fun s => K.mul (M (t + 1) (r + 1)) (K.mul (M (r + 1) 0) (M (s + 1) (s + 1)))) (rng n)
        = K.mul (K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (trace (toSemi K) n (sh M)) := by
      refine Eq.trans (sum_ext (toSemi K) _ (fun s => K.mul (K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) (M (s + 1) (s + 1))) (fun s => by
        generalize M (t + 1) (r + 1) = x; generalize M (r + 1) 0 = y; generalize M (s + 1) (s + 1) = z; lib_ring) _) ?_
      exact (mul_sum (toSemi K) _ _ _).symm
    have e2 : sum (toSemi K) (fun s => K.mul (M (t + 1) (r + 1)) (K.mul (M (r + 1) (s + 1)) (M (s + 1) 0))) (rng n)
        = K.mul (M (t + 1) (r + 1)) (Nc K n M r) := (mul_sum (toSemi K) _ _ _).symm
    rw [e1, e2]; rfl) _) ?_
  refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
  rw [LibSum.sum_neg K]
  refine congr (congrArg K.add ?_) rfl
  refine Eq.trans (LibSum.sum_mul (toSemi K) _ (fun r => K.mul (M (t + 1) (r + 1)) (M (r + 1) 0)) _).symm ?_
  rfl

theorem Q3_form (t : Nat) :
    Q3 K M n t = K.add (K.mul (M (t + 1) 0) (e2 K n (sh M)))
      (K.neg (K.add (K.mul (Nc K n M t) (trace (toSemi K) n (sh M)))
        (K.neg (sum (toSemi K) (fun l => K.mul (M (t + 1) (l + 1)) (Nc K n M l)) (rng n))))) := by
  unfold Q3
  refine Eq.trans (sum_ext (toSemi K) _ (fun r => sum (toSemi K) (fun s => K.add (K.mul (indK (toSemi K) (decide (r < s))) (K.mul (M (t + 1) 0) (m2 K (sh M) r s)))
      (K.neg (K.add (K.mul (indK (toSemi K) (decide (r < s))) (F K M t r s)) (K.mul (indK (toSemi K) (decide (r < s))) (F K M t s r))))) (rng n)) (fun r =>
    sum_ext (toSemi K) _ _ (fun s => by
      rw [q_split]
      generalize indK (toSemi K) (decide (r < s)) = d; generalize m2 K (sh M) r s = x; generalize F K M t r s = f1; generalize F K M t s r = f2
      generalize M (t + 1) 0 = c; lib_ring) _) _) ?_
  rw [dsub]
  have hA : sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.mul (indK (toSemi K) (decide (r < s))) (K.mul (M (t + 1) 0) (m2 K (sh M) r s))) (rng n)) (rng n)
      = K.mul (M (t + 1) 0) (e2 K n (sh M)) := by
    rw [e2_minors K n (sh M)]; unfold S2m
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro r
    refine Eq.trans ?_ (mul_sum (toSemi K) _ _ _).symm
    apply sum_ext (toSemi K); intro s
    show _ = K.mul _ (K.mul _ _)
    generalize indK (toSemi K) (decide (r < s)) = d; generalize m2 K (sh M) r s = x; generalize M (t + 1) 0 = c; lib_ring
  have hB : sum (toSemi K) (fun r => sum (toSemi K) (fun s => K.add (K.mul (indK (toSemi K) (decide (r < s))) (F K M t r s)) (K.mul (indK (toSemi K) (decide (r < s))) (F K M t s r))) (rng n)) (rng n)
      = sum (toSemi K) (fun r => sum (toSemi K) (fun s => F K M t r s) (rng n)) (rng n) := by
    refine Eq.trans (sum_ext (toSemi K) _ _ (fun r => LibSum.sum_add (toSemi K) _ _ _) _) ?_
    refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
    rw [sum_swap (toSemi K) (fun r s => K.mul (indK (toSemi K) (decide (r < s))) (F K M t s r))]
    refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _).symm ?_
    apply sum_ext (toSemi K); intro r
    refine Eq.trans (LibSum.sum_add (toSemi K) _ _ _).symm ?_
    apply sum_ext (toSemi K); intro s
    show K.add (K.mul (indK (toSemi K) (decide (r < s))) (F K M t r s)) (K.mul (indK (toSemi K) (decide (s < r))) (F K M t r s)) = F K M t r s
    cases Nat.lt_or_ge r s with
    | inl h => rw [decide_eq_true h, decide_eq_false (Nat.not_lt_of_le (Nat.le_of_lt h))]; show K.add (K.mul K.one _) (K.mul K.zero _) = _; generalize F K M t r s = f; lib_ring
    | inr h =>
      cases Nat.lt_or_ge s r with
      | inl h' => rw [decide_eq_false (Nat.not_lt_of_le h), decide_eq_true h']; show K.add (K.mul K.zero _) (K.mul K.one _) = _; generalize F K M t r s = f; lib_ring
      | inr h' =>
        have e : r = s := Nat.le_antisymm h' h
        subst e
        rw [decide_eq_false (Nat.lt_irrefl r), F_diag]; show K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero) = K.zero; lib_ring
  rw [hA, hB, FF]

theorem sumQ3 :
    sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (Q3 K M n t)) (rng n)
      = K.add (K.mul (sbc K n M) (e2 K n (sh M))) (K.neg (K.add (K.mul (bNc K n M) (trace (toSemi K) n (sh M))) (K.neg (w2 K n M)))) := by
  rw [sum_ext (toSemi K) _ _ (fun t => congrArg (K.mul (M 0 (t + 1))) (Q3_form K n M t))]
  have hw : sum (toSemi K) (fun t => K.mul (M 0 (t + 1)) (sum (toSemi K) (fun l => K.mul (M (t + 1) (l + 1)) (Nc K n M l)) (rng n))) (rng n) = w2 K n M := by
    unfold w2 bN
    refine Eq.trans (sum_ext (toSemi K) _ (fun t => sum (toSemi K) (fun l => K.mul (K.mul (M 0 (t + 1)) (M (t + 1) (l + 1))) (Nc K n M l)) (rng n)) (fun t => by
      refine Eq.trans (mul_sum (toSemi K) _ _ _) ?_
      exact sum_ext (toSemi K) _ _ (fun l => by
        show K.mul (M 0 (t + 1)) (K.mul (M (t + 1) (l + 1)) (Nc K n M l)) = _
        generalize M 0 (t + 1) = x; generalize M (t + 1) (l + 1) = y; generalize Nc K n M l = z; lib_ring) _) _) ?_
    rw [sum_swap (toSemi K)]
    exact sum_ext (toSemi K) _ _ (fun l => (LibSum.sum_mul (toSemi K) _ _ _).symm) _
  refine Eq.trans (sum_ext (toSemi K) _ (fun t => K.add (K.mul (K.mul (M 0 (t + 1)) (M (t + 1) 0)) (e2 K n (sh M)))
      (K.neg (K.add (K.mul (K.mul (M 0 (t + 1)) (Nc K n M t)) (trace (toSemi K) n (sh M)))
        (K.neg (K.mul (M 0 (t + 1)) (sum (toSemi K) (fun l => K.mul (M (t + 1) (l + 1)) (Nc K n M l)) (rng n))))))) (fun t => by
    generalize e2 K n (sh M) = E; generalize Nc K n M t = q; generalize trace (toSemi K) n (sh M) = T
    generalize sum (toSemi K) (fun l => K.mul (M (t + 1) (l + 1)) (Nc K n M l)) (rng n) = S
    generalize M 0 (t + 1) = b; generalize M (t + 1) 0 = c; lib_ring) _) ?_
  refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
  rw [LibSum.sum_neg K]
  refine congr (congrArg K.add ((LibSum.sum_mul (toSemi K) _ _ _).symm)) (congrArg K.neg ?_)
  refine (LibSum.sum_add (toSemi K) _ _ _).trans ?_
  rw [LibSum.sum_neg K, hw]
  exact congr (congrArg K.add (LibSum.sum_mul (toSemi K) _ _ _).symm) rfl

end LibQ3Form

#print axioms LibQ3Form.q_split
#print axioms LibQ3Form.Q3_form
#print axioms LibQ3Form.sumQ3

#print axioms LibQ3Form.F_diag
#print axioms LibQ3Form.dsub
#print axioms LibQ3Form.FF
