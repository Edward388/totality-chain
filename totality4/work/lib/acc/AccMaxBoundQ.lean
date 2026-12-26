/-
  lib/acc/AccMaxBoundQ.lean — T46 shared library, P vs NP cell 5' (round 1138). The facet lemma and the largest-
  support bound counting only the selected gates q (gates outside q must have empty support): the injection of the
  facet gates and g0 is composed with the rank cnt q g of a selected gate among the first g gates (rank_lt,
  rank_inj), giving k + 5 <= cnt q r (facet_lowdeg_q) and cnt (S g0) n + 1 <= cnt q r (max_bound_q).
    cnt_le_mono, rank_lt, rank_inj, facet_lowdeg_q, max_bound_q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMaxBound
namespace LibAccMaxBoundQ
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev cntB bself bne)
open LibAccSubXorTop (xsF)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd allL allL_t beqT)
open LibAccOneFacet (exB exB_t exB_f)
open LibAccFacetLemma (rmv mem_rmv nd_rmv len_rmv allL_of_mem mem_cons_rmv fnd fnd_spec nth mem_nth nth_inj)
open LibAccFacetLow (LowD facet_gateT)
open LibAccMaxBound (cnt supL mem_supL nd_supL len_supL allL_supL cnt_eq)

theorem cnt_le_mono (q : Nat → Bool) (a : Nat) : ∀ b, a ≤ b → cnt q a ≤ cnt q b
  | 0, h => by rw [Nat.eq_zero_of_le_zero h]; exact Nat.le_refl _
  | b + 1, h => by
    match Nat.eq_or_lt_of_le h with
    | .inl e => rw [e]; exact Nat.le_refl _
    | .inr l => exact Nat.le_trans (cnt_le_mono q a b (Nat.le_of_lt_succ l)) (Nat.le_add_right _ _)

/-- The rank of a selected gate is below the number of selected gates. -/
theorem rank_lt (q : Nat → Bool) (g r : Nat) (hg : g < r) (hq : q g = true) : cnt q g < cnt q r := by
  have s : cnt q (g + 1) = cnt q g + 1 := by show cnt q g + cond (q g) 1 0 = _; rw [hq]; rfl
  exact Nat.lt_of_lt_of_le (by rw [s]; exact Nat.lt_succ_self _) (cnt_le_mono q (g + 1) r hg)

theorem rank_inj (q : Nat → Bool) (g g' : Nat) (hq : q g = true) (hq' : q g' = true) (e : cnt q g = cnt q g') : g = g' := by
  cases Nat.lt_or_ge g g' with
  | inl l => exact absurd e (Nat.ne_of_lt (rank_lt q g g' l hq))
  | inr h =>
    match Nat.eq_or_lt_of_le h with
    | .inl e' => exact e'.symm
    | .inr l => exact absurd e.symm (Nat.ne_of_lt (rank_lt q g' g l hq'))

theorem facet_lowdeg_q (n r k : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (M : List Nat) (g0 : Nat)
    (hnd : nd M = true) (hlen : M.length = k + 4) (hlt : ∀ j, memB M j = true → j < n)
    (T : Nat) (hD : LowD n r T S t) (hT : T ≤ k + 3)
    (hg0 : g0 < r) (hc0 : allL (S g0) M = true)
    (huniq : ∀ g, g < r → g ≠ g0 → allL (S g) M = false) (hnc : nc (t g0) = true)
    (q : Nat → Bool) (hq0 : q g0 = true) (hq : ∀ g, g < r → q g = false → ∀ i, S g i = false) :
    k + 5 ≤ cnt q r := by
  let p : Nat → Nat → Bool := fun a g => allL (S g) (rmv (nth M a) M) && !S g (nth M a) && !Nat.beq g g0
  have ex : ∀ a, a < k + 4 → exB (p a) r = true := by
    intro a ha
    obtain ⟨g, hg, hne, hA, hS⟩ := facet_gateT n r k S t M g0 (nth M a) hnd hlen hlt T hD hT hg0 hc0 huniq hnc
      (mem_nth M a (by rw [hlen]; exact ha))
    cases e : exB (p a) r
    · have z := exB_f (p a) r e g hg
      have z' : (allL (S g) (rmv (nth M a) M) && !S g (nth M a) && !Nat.beq g g0) = false := z
      rw [hA, hS, bne g g0 hne] at z'; exact Bool.noConfusion z'
    · rfl
  have spec : ∀ a, a < k + 4 → fnd (p a) r < r ∧ allL (S (fnd (p a) r)) (rmv (nth M a) M) = true
      ∧ S (fnd (p a) r) (nth M a) = false ∧ fnd (p a) r ≠ g0 := by
    intro a ha
    obtain ⟨l, q⟩ := fnd_spec (p a) r (ex a ha)
    have q' : (allL (S (fnd (p a) r)) (rmv (nth M a) M) && !S (fnd (p a) r) (nth M a) && !Nat.beq (fnd (p a) r) g0) = true := q
    refine ⟨l, ?_, ?_, ?_⟩
    · cases h : allL (S (fnd (p a) r)) (rmv (nth M a) M)
      · rw [h] at q'; exact Bool.noConfusion q'
      · rfl
    · cases h : S (fnd (p a) r) (nth M a)
      · rfl
      · rw [h, Bool.not_true, Bool.and_false, Bool.false_and] at q'; exact Bool.noConfusion q'
    · intro e
      rw [e, bself, Bool.not_true, Bool.and_false] at q'; exact Bool.noConfusion q'
  let f : Nat → Nat := fun a => cond (Nat.beq a (k + 4)) g0 (fnd (p a) r)
  have fl : ∀ a, a < k + 4 → f a = fnd (p a) r := fun a ha => by
    show cond (Nat.beq a (k + 4)) g0 (fnd (p a) r) = _
    rw [bne a (k + 4) (Nat.ne_of_lt ha)]; rfl
  have ftop : f (k + 4) = g0 := by show cond (Nat.beq (k + 4) (k + 4)) g0 _ = g0; rw [bself]; rfl
  have hf : ∀ a, a < k + 5 → f a < r := by
    intro a ha
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with
    | .inl e => rw [e, ftop]; exact hg0
    | .inr l => rw [fl a l]; exact (spec a l).1
  have hinj : ∀ a b, a < k + 5 → b < k + 5 → f a = f b → a = b := by
    intro a b ha hb e
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha), Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with
    | .inl ea, .inl eb => rw [ea, eb]
    | .inl ea, .inr lb =>
      rw [ea, ftop, fl b lb] at e; exact absurd e.symm (spec b lb).2.2.2
    | .inr la, .inl eb =>
      rw [eb, ftop, fl a la] at e; exact absurd e (spec a la).2.2.2
    | .inr la, .inr lb =>
      rw [fl a la, fl b lb] at e
      cases Nat.decEq (nth M a) (nth M b) with
      | isTrue q => exact nth_inj M hnd a b (by rw [hlen]; exact la) (by rw [hlen]; exact lb) q
      | isFalse q =>
        exfalso
        have s1 := (spec a la).2.2.1
        have s2 := allL_t _ _ (spec b lb).2.1 (nth M a) (by
          rw [mem_rmv, mem_nth M a (by rw [hlen]; exact la), bne _ _ q]; rfl)
        rw [e] at s1; rw [s1] at s2; exact Bool.noConfusion s2
  have hqf : ∀ a, a < k + 5 → q (f a) = true := by
    intro a ha
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with
    | .inl e => rw [e, ftop]; exact hq0
    | .inr l =>
      rw [fl a l]
      cases hqa : q (fnd (p a) r)
      · exfalso
        have hl : 0 < (rmv (nth M a) M).length := by
          rw [Nat.succ.inj (show (rmv (nth M a) M).length + 1 = k + 3 + 1 by rw [len_rmv _ M hnd (mem_nth M a (by rw [hlen]; exact l)), hlen])]
          exact Nat.zero_lt_succ _
        have m0 := mem_nth (rmv (nth M a) M) 0 hl
        have s := allL_t _ _ (spec a l).2.1 _ m0
        rw [hq _ (spec a l).1 hqa] at s
        exact Bool.noConfusion s
      · rfl
  exact LibPigeonhole.inj_le (k + 5) (cnt q r) (fun a => cnt q (f a))
    (fun a ha => rank_lt q (f a) r (hf a ha) (hqf a ha))
    (fun a b ha hb e => hinj a b ha hb (rank_inj q (f a) (f b) (hqf a ha) (hqf b hb) e))

/-- **Selected-gate count at least largest support size plus one** (gates outside q have empty support). A degree-below-T XOR of MOD_3 gates (T >= 3) whose
  supports below n are pairwise different: if gate g0 has a support of largest size, of size at least T + 1, and a
  non-constant table, there are at least that size plus one gates. -/
theorem max_bound_q (n r T : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (g0 : Nat)
    (hD : LowD n r T S t) (hT3 : 3 ≤ T) (hfan : T + 1 ≤ cnt (S g0) n)
    (hdist : ∀ g, g < r → g ≠ g0 → (∀ j, j < n → S g0 j = S g j) → False)
    (hmax : ∀ g, g < r → cnt (S g) n ≤ cnt (S g0) n) (hg0 : g0 < r) (hnc : nc (t g0) = true)
    (q : Nat → Bool) (hq0 : q g0 = true) (hq : ∀ g, g < r → q g = false → ∀ i, S g i = false) :
    cnt (S g0) n + 1 ≤ cnt q r := by
  obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_trans (Nat.succ_le_succ hT3) hfan)
  have hk' : cnt (S g0) n = k + 4 := by rw [← hk, Nat.add_comm]
  have hT : T ≤ k + 3 := Nat.le_of_succ_le_succ (show T + 1 ≤ k + 3 + 1 by rw [← hk']; exact hfan)
  have hlen : (supL (S g0) n).length = k + 4 := by rw [len_supL]; exact hk'
  have hlt : ∀ j, memB (supL (S g0) n) j = true → j < n := fun j h => (mem_supL (S g0) n j h).2
  have hc0 : allL (S g0) (supL (S g0) n) = true :=
    LibAccFacetLemma.allL_of_mem _ _ (fun j h => (mem_supL (S g0) n j h).1)
  have huniq : ∀ g, g < r → g ≠ g0 → allL (S g) (supL (S g0) n) = false := fun g hg hne => by
    cases a : allL (S g) (supL (S g0) n)
    · rfl
    · exact absurd (cnt_eq (S g0) (S g) n (allL_supL (S g0) (S g) n a) (hmax g hg)) (hdist g hg hne)
  rw [hk']
  exact facet_lowdeg_q n r k S t (supL (S g0) n) g0 (nd_supL (S g0) n) hlen hlt T hD hT hg0 hc0 huniq hnc q hq0 hq

end LibAccMaxBoundQ

#print axioms LibAccMaxBoundQ.cnt_le_mono
#print axioms LibAccMaxBoundQ.rank_lt
#print axioms LibAccMaxBoundQ.rank_inj
#print axioms LibAccMaxBoundQ.facet_lowdeg_q
#print axioms LibAccMaxBoundQ.max_bound_q
