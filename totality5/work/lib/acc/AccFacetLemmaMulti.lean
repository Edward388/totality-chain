/-
  lib/acc/AccFacetLemmaMulti.lean — T46 shared library, P vs NP cell 5' (round 552). The facet lemma without the
  "one gate per support" hypothesis: for an XOR-of-MOD_3 circuit (0/1 weights) with r gates computing the second count
  bit, if the XOR of the tables of the gates whose support contains a set M of k+4 positions is non-constant, then
  k + 5 <= r (facet_lemma_multi). Same-support gates are merged by linearity (AccOneFacetMulti).
    allL_eqv, xT_congr, facet_gate_multi, facet_lemma_multi
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOneFacetMulti
import lib.acc.AccFacetLemma
namespace LibAccFacetLemmaMulti
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev cntB bself bne)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd allL allL_t beqT)
open LibAccOneFacet (exB exB_t exB_f)
open LibAccFacetLin (xT tx nc_xT_ne)
open LibAccFacetLemma (rmv mem_rmv nd_rmv len_rmv allL_of_mem mem_cons_rmv fnd fnd_spec nth mem_nth nth_inj)

/-- Two lists with the same members give the same allL. -/
theorem allL_eqv (P : Nat → Bool) (A B : List Nat) (h : ∀ j, memB A j = memB B j) : allL P A = allL P B := by
  cases a : allL P B
  · cases b : allL P A
    · rfl
    · have q := allL_of_mem P B (fun j hj => allL_t P A b j (by rw [h j]; exact hj))
      rw [a] at q; exact Bool.noConfusion q
  · exact allL_of_mem P A (fun j hj => allL_t P B a j (by rw [← h j]; exact hj))

theorem xT_congr (p q : Nat → Bool) (t : Nat → T3) : ∀ r, (∀ g, g < r → p g = q g) → xT p t r = xT q t r
  | 0, _ => rfl
  | r + 1, h => by
    show cond (p r) (tx (xT p t r) (t r)) (xT p t r) = cond (q r) (tx (xT q t r) (t r)) (xT q t r)
    rw [xT_congr p q t r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]

/-- **Facet gate for position i of M, merged gates.** -/
theorem facet_gate_multi (n r k : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (M : List Nat) (i : Nat)
    (hnd : nd M = true) (hlen : M.length = k + 4) (hlt : ∀ j, memB M j = true → j < n)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hnc : nc (xT (fun g => allL (S g) M) t r) = true) (hi : memB M i = true) :
    ∃ g, g < r ∧ allL (S g) (rmv i M) = true ∧ S g i = false := by
  have hnd' : nd (i :: rmv i M) = true := by
    show (!memB (rmv i M) i && nd (rmv i M)) = true
    rw [mem_rmv, bself, nd_rmv i M hnd]; cases memB M i <;> rfl
  have hlen' : (rmv i M).length = k + 3 := by
    have q := len_rmv i M hnd hi
    rw [hlen] at q
    exact Nat.succ.inj q
  have e : xT (fun g => allL (S g) (i :: rmv i M)) t r = xT (fun g => allL (S g) M) t r :=
    xT_congr _ _ t r (fun g _ => allL_eqv (S g) _ _ (fun j => mem_cons_rmv M i j hi))
  exact LibAccOneFacetMulti.one_facet_multi n r k S t (rmv i M) i hnd' hlen'
    (fun j hj => hlt j (by rw [← mem_cons_rmv M i j hi]; exact hj)) hC (by rw [e]; exact hnc)

/-- **Facet lemma, merged gates.** -/
theorem facet_lemma_multi (n r k : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (M : List Nat)
    (hnd : nd M = true) (hlen : M.length = k + 4) (hlt : ∀ j, memB M j = true → j < n)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hnc : nc (xT (fun g => allL (S g) M) t r) = true) :
    k + 5 ≤ r := by
  have ex0 := nc_xT_ne (fun g => allL (S g) M) t r hnc
  let g0 := fnd (fun g => allL (S g) M) r
  have s0 := fnd_spec (fun g => allL (S g) M) r ex0
  have hg0 : g0 < r := s0.1
  have hc0 : allL (S g0) M = true := s0.2
  let p : Nat → Nat → Bool := fun a g => allL (S g) (rmv (nth M a) M) && !S g (nth M a)
  have ex : ∀ a, a < k + 4 → exB (p a) r = true := by
    intro a ha
    obtain ⟨g, hg, hA, hS⟩ := facet_gate_multi n r k S t M (nth M a) hnd hlen hlt hC hnc
      (mem_nth M a (by rw [hlen]; exact ha))
    cases e : exB (p a) r
    · have z := exB_f (p a) r e g hg
      have z' : (allL (S g) (rmv (nth M a) M) && !S g (nth M a)) = false := z
      rw [hA, hS] at z'; exact Bool.noConfusion z'
    · rfl
  have spec : ∀ a, a < k + 4 → fnd (p a) r < r ∧ allL (S (fnd (p a) r)) (rmv (nth M a) M) = true
      ∧ S (fnd (p a) r) (nth M a) = false := by
    intro a ha
    obtain ⟨l, q⟩ := fnd_spec (p a) r (ex a ha)
    have q' : (allL (S (fnd (p a) r)) (rmv (nth M a) M) && !S (fnd (p a) r) (nth M a)) = true := q
    refine ⟨l, ?_, ?_⟩
    · cases h : allL (S (fnd (p a) r)) (rmv (nth M a) M)
      · rw [h] at q'; exact Bool.noConfusion q'
      · rfl
    · cases h : S (fnd (p a) r) (nth M a)
      · rfl
      · rw [h, Bool.not_true, Bool.and_false] at q'; exact Bool.noConfusion q'
  have ne0 : ∀ a, a < k + 4 → fnd (p a) r ≠ g0 := by
    intro a ha e
    have s1 := (spec a ha).2.2
    have s2 := allL_t _ M hc0 (nth M a) (mem_nth M a (by rw [hlen]; exact ha))
    rw [e] at s1; rw [s1] at s2; exact Bool.noConfusion s2
  let f : Nat → Nat := fun a => cond (Nat.beq a (k + 4)) g0 (fnd (p a) r)
  have fl : ∀ a, a < k + 4 → f a = fnd (p a) r := fun a ha => by
    show cond (Nat.beq a (k + 4)) g0 (fnd (p a) r) = _
    rw [bne a (k + 4) (Nat.ne_of_lt ha)]; rfl
  have ftop : f (k + 4) = g0 := by show cond (Nat.beq (k + 4) (k + 4)) g0 _ = g0; rw [bself]; rfl
  apply LibPigeonhole.inj_le (k + 5) r f
  · intro a ha
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with
    | .inl e => rw [e, ftop]; exact hg0
    | .inr l => rw [fl a l]; exact (spec a l).1
  · intro a b ha hb e
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha), Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with
    | .inl ea, .inl eb => rw [ea, eb]
    | .inl ea, .inr lb =>
      rw [ea, ftop, fl b lb] at e; exact absurd e.symm (ne0 b lb)
    | .inr la, .inl eb =>
      rw [eb, ftop, fl a la] at e; exact absurd e (ne0 a la)
    | .inr la, .inr lb =>
      rw [fl a la, fl b lb] at e
      cases Nat.decEq (nth M a) (nth M b) with
      | isTrue q => exact nth_inj M hnd a b (by rw [hlen]; exact la) (by rw [hlen]; exact lb) q
      | isFalse q =>
        exfalso
        have s1 := (spec a la).2.2
        have s2 := allL_t _ _ (spec b lb).2.1 (nth M a) (by
          rw [mem_rmv, mem_nth M a (by rw [hlen]; exact la), bne _ _ q]; rfl)
        rw [e] at s1; rw [s1] at s2; exact Bool.noConfusion s2

end LibAccFacetLemmaMulti

#print axioms LibAccFacetLemmaMulti.allL_eqv
#print axioms LibAccFacetLemmaMulti.xT_congr
#print axioms LibAccFacetLemmaMulti.facet_gate_multi
#print axioms LibAccFacetLemmaMulti.facet_lemma_multi
