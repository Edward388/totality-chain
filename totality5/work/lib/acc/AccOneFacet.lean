/-
  lib/acc/AccOneFacet.lean — T46 shared library, P vs NP cell 5' (round 543). One facet step of the facet lemma for
  XOR-of-MOD_3 circuits (0/1 weights) computing the second count bit: if gate g0 is the only gate whose support
  contains the positions i::L (|L| >= 3) and its table is non-constant, then some other gate contains L but not i
  (one_facet). Evaluating at the all-zero input removes the outer counts (cnt0).
    cnt0, xsF_zero, xsF_single, exB, exB_t, exB_f, one_facet
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFacetList
namespace LibAccOneFacet
set_option autoImplicit false
open LibAccDelta3 (T3 it nc no_two_zero)
open LibAccSubXor (ev cntB bself bne)
open LibAccSubXor2 (rotN)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd allL Pm facet_countL beqT)

theorem cnt0 (P : Nat → Bool) : ∀ n, cntS P (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by
    show cntS P (fun _ => false) n + cond (P n && false) 1 0 = 0
    rw [cnt0 P n, Bool.and_false]; rfl

theorem xsF_zero (A : Nat → (Nat → Bool) → Bool) (x : Nat → Bool) : ∀ r, (∀ g, g < r → A g x = false) → xsF A r x = false
  | 0, _ => rfl
  | r + 1, h => by
    show xor (xsF A r x) (A r x) = false
    rw [xsF_zero A x r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]; rfl

theorem xsF_single (A : Nat → (Nat → Bool) → Bool) (x : Nat → Bool) (g0 : Nat) : ∀ r, g0 < r →
    (∀ g, g < r → g ≠ g0 → A g x = false) → xsF A r x = A g0 x
  | 0, h, _ => absurd h (Nat.not_lt_zero g0)
  | r + 1, h, hz => by
    show xor (xsF A r x) (A r x) = A g0 x
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | .inl e =>
      subst e
      rw [xsF_zero A x g0 (fun g hg => hz g (Nat.lt_succ_of_lt hg) (Nat.ne_of_lt hg))]
      cases A g0 x <;> rfl
    | .inr l =>
      rw [xsF_single A x g0 r l (fun g hg hne => hz g (Nat.lt_succ_of_lt hg) hne), hz r (Nat.lt_succ_self r) (Nat.ne_of_gt l)]
      cases A g0 x <;> rfl

def exB (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | r + 1 => exB p r || p r

theorem exB_t (p : Nat → Bool) : ∀ r, exB p r = true → ∃ g, g < r ∧ p g = true
  | 0, h => Bool.noConfusion h
  | r + 1, h => by
    have h' : (exB p r || p r) = true := h
    cases a : exB p r
    · rw [a, Bool.false_or] at h'; exact ⟨r, Nat.lt_succ_self r, h'⟩
    · obtain ⟨g, hg, hp⟩ := exB_t p r a; exact ⟨g, Nat.lt_succ_of_lt hg, hp⟩

theorem exB_f (p : Nat → Bool) : ∀ r, exB p r = false → ∀ g, g < r → p g = false
  | 0, _, g, hg => absurd hg (Nat.not_lt_zero g)
  | r + 1, h, g, hg => by
    have h' : (exB p r || p r) = false := h
    cases a : exB p r
    · rw [a, Bool.false_or] at h'
      match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hg) with
      | .inl e => rw [e]; exact h'
      | .inr l => exact exB_f p r a g l
    · rw [a] at h'; exact Bool.noConfusion h'

/-- **One facet step.** -/
theorem one_facet (n r k : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (L : List Nat) (i g0 : Nat)
    (hnd : nd (i :: L) = true) (hlen : L.length = k + 3) (hlt : ∀ j, memB (i :: L) j = true → j < n)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hg0 : g0 < r) (hc0 : allL (S g0) (i :: L) = true)
    (huniq : ∀ g, g < r → g ≠ g0 → allL (S g) (i :: L) = false) (hnc : nc (t g0) = true) :
    ∃ g, g < r ∧ g ≠ g0 ∧ allL (S g) L = true ∧ S g i = false := by
  let x0 : Nat → Bool := fun _ => false
  have ndL : nd L = true := by
    have h' : (!memB L i && nd L) = true := hnd
    cases a : nd L
    · rw [a, Bool.and_false] at h'; exact Bool.noConfusion h'
    · rfl
  have hltL : ∀ j, memB L j = true → j < n := fun j hj =>
    hlt j (show (Nat.beq j i || memB L j) = true by rw [hj, Bool.or_true])
  have top := facet_countL n r (k + 1) S t (i :: L) hnd (show L.length + 1 = k + 1 + 3 by rw [hlen]) hlt hC x0
  rw [xsF_single _ x0 g0 r hg0 (fun g hg hne => by show cond (allL (S g) (i :: L)) _ false = false; rw [huniq g hg hne]; rfl)] at top
  have top' : (it (k + 4) (t g0)).a = false := by
    have q : cond (allL (S g0) (i :: L)) (it (k + 1 + 3) (rotN (cntS (Pm (i :: L) (S g0)) x0 n) (t g0))).a false = false := top
    rw [hc0, cnt0] at q
    exact q
  have hL : allL (S g0) L = true := by
    have h' : (S g0 i && allL (S g0) L) = true := hc0
    cases a : allL (S g0) L
    · rw [a, Bool.and_false] at h'; exact Bool.noConfusion h'
    · rfl
  have mid : (it (k + 3) (t g0)).a = true := by
    cases no_two_zero (t g0) hnc (k + 2) with
    | inl h => exact h
    | inr h => rw [top'] at h; exact Bool.noConfusion h
  have fac := facet_countL n r k S t L ndL hlen hltL hC x0
  cases e : exB (fun g => allL (S g) L && !Nat.beq g g0) r
  · exfalso
    have z := exB_f _ r e
    rw [xsF_single _ x0 g0 r hg0 (fun g hg hne => by
      have zg := z g hg
      rw [bne g g0 hne, Bool.not_false, Bool.and_true] at zg
      show cond (allL (S g) L) _ false = false
      rw [zg]; rfl)] at fac
    have q : cond (allL (S g0) L) (it (k + 3) (rotN (cntS (Pm L (S g0)) x0 n) (t g0))).a false = false := fac
    rw [hL, cnt0] at q
    have q' : (it (k + 3) (t g0)).a = false := q
    rw [mid] at q'; exact Bool.noConfusion q'
  · obtain ⟨g, hg, hp⟩ := exB_t _ r e
    have hA : allL (S g) L = true := by
      cases a : allL (S g) L
      · rw [a] at hp; exact Bool.noConfusion hp
      · rfl
    have hne : g ≠ g0 := by
      intro q; rw [q, bself, Bool.not_true, Bool.and_false] at hp; exact Bool.noConfusion hp
    refine ⟨g, hg, hne, hA, ?_⟩
    have u : (S g i && allL (S g) L) = false := huniq g hg hne
    rw [hA, Bool.and_true] at u
    exact u

end LibAccOneFacet

#print axioms LibAccOneFacet.cnt0
#print axioms LibAccOneFacet.xsF_zero
#print axioms LibAccOneFacet.xsF_single
#print axioms LibAccOneFacet.exB_t
#print axioms LibAccOneFacet.exB_f
#print axioms LibAccOneFacet.one_facet
