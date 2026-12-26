/-
  lib/acc/AccOneFacetMulti.lean — T46 shared library, P vs NP cell 5' (round 551). The facet step without the
  "only one gate on the facet" hypothesis: for an XOR-of-MOD_3 circuit (0/1 weights) computing the second count bit,
  if the XOR of the tables of all gates whose support contains i::L (|L| >= 3) is non-constant, then some gate
  contains L but not i (one_facet_multi). Gates on the same support are merged by linearity (AccFacetLin.xs_it).
    top_zero, one_facet_multi
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFacetLin
namespace LibAccOneFacetMulti
set_option autoImplicit false
open LibAccDelta3 (T3 it nc no_two_zero)
open LibAccSubXor (ev cntB)
open LibAccSubXor2 (rotN)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS xsF_congr)
open LibAccFacetList (memB nd allL Pm facet_countL)
open LibAccOneFacet (cnt0 exB exB_t exB_f)
open LibAccFacetLin (xT xs_it xs_split)

/-- At the all-zero input the facet sum is the top coefficient of the merged table. -/
theorem top_zero (n r d : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (L : List Nat) (p : Nat → Bool)
    (hp : ∀ g, p g = allL (S g) L) :
    xsF (fun g _ => cond (allL (S g) L) (it d (rotN (cntS (Pm L (S g)) (fun _ => false) n) (t g))).a false) r
      (fun _ => false) = (it d (xT p t r)).a := by
  rw [← xs_it p t d (fun _ => false) r]
  apply xsF_congr
  intro g _
  show cond (allL (S g) L) (it d (rotN (cntS (Pm L (S g)) (fun _ => false) n) (t g))).a false
    = cond (p g) (it d (t g)).a false
  rw [cnt0, hp g]; rfl

/-- **Facet step with merged gates.** -/
theorem one_facet_multi (n r k : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (L : List Nat) (i : Nat)
    (hnd : nd (i :: L) = true) (hlen : L.length = k + 3) (hlt : ∀ j, memB (i :: L) j = true → j < n)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hnc : nc (xT (fun g => allL (S g) (i :: L)) t r) = true) :
    ∃ g, g < r ∧ allL (S g) L = true ∧ S g i = false := by
  let p : Nat → Bool := fun g => allL (S g) (i :: L)
  have ndL : nd L = true := by
    have h' : (!memB L i && nd L) = true := hnd
    cases a : nd L
    · rw [a, Bool.and_false] at h'; exact Bool.noConfusion h'
    · rfl
  have hltL : ∀ j, memB L j = true → j < n := fun j hj =>
    hlt j (show (Nat.beq j i || memB L j) = true by rw [hj, Bool.or_true])
  have top := facet_countL n r (k + 1) S t (i :: L) hnd (show L.length + 1 = k + 1 + 3 by rw [hlen]) hlt hC
    (fun _ => false)
  rw [top_zero n r (k + 1 + 3) S t (i :: L) p (fun _ => rfl)] at top
  have mid : (it (k + 3) (xT p t r)).a = true := by
    cases no_two_zero (xT p t r) hnc (k + 2) with
    | inl h => exact h
    | inr h =>
      have h' : (it (k + 4) (xT p t r)).a = true := h
      have top' : (it (k + 4) (xT p t r)).a = false := top
      rw [top'] at h'; exact Bool.noConfusion h'
  have fac := facet_countL n r k S t L ndL hlen hltL hC (fun _ => false)
  rw [top_zero n r (k + 3) S t L (fun g => allL (S g) L) (fun _ => rfl)] at fac
  -- split the gates containing L by whether they also contain i
  have sp := xs_split (fun g => cond (allL (S g) L) (it (k + 3) (t g)).a false) p (fun _ => false) r
  rw [xs_it (fun g => allL (S g) L) t (k + 3) (fun _ => false) r, fac] at sp
  have first : xsF (fun g _ => cond (p g) (cond (allL (S g) L) (it (k + 3) (t g)).a false) false) r (fun _ => false)
      = (it (k + 3) (xT p t r)).a := by
    rw [← xs_it p t (k + 3) (fun _ => false) r]
    apply xsF_congr
    intro g _
    show cond (p g) (cond (allL (S g) L) (it (k + 3) (t g)).a false) false = cond (p g) (it (k + 3) (t g)).a false
    cases e : p g
    · rfl
    · have h' : (S g i && allL (S g) L) = true := e
      cases a : allL (S g) L
      · rw [a, Bool.and_false] at h'; exact Bool.noConfusion h'
      · rfl
  rw [first, mid] at sp
  cases e : exB (fun g => allL (S g) L && !p g) r
  · exfalso
    have z := exB_f _ r e
    have zero : xsF (fun g _ => cond (p g) false (cond (allL (S g) L) (it (k + 3) (t g)).a false)) r (fun _ => false)
        = false := LibAccOneFacet.xsF_zero _ _ r (fun g hg => by
      have zg := z g hg
      show cond (p g) false (cond (allL (S g) L) (it (k + 3) (t g)).a false) = false
      cases a : p g
      · rw [a, Bool.not_false, Bool.and_true] at zg
        show cond (allL (S g) L) (it (k + 3) (t g)).a false = false
        rw [zg]; rfl
      · rfl)
    rw [zero] at sp
    exact Bool.noConfusion sp
  · obtain ⟨g, hg, hq⟩ := exB_t _ r e
    have hA : allL (S g) L = true := by
      cases a : allL (S g) L
      · rw [a, Bool.false_and] at hq; exact Bool.noConfusion hq
      · rfl
    refine ⟨g, hg, hA, ?_⟩
    have np : p g = false := by
      cases a : p g
      · rfl
      · rw [a, Bool.not_true, Bool.and_false] at hq; exact Bool.noConfusion hq
    have u : (S g i && allL (S g) L) = false := np
    rw [hA, Bool.and_true] at u
    exact u

end LibAccOneFacetMulti

#print axioms LibAccOneFacetMulti.top_zero
#print axioms LibAccOneFacetMulti.one_facet_multi
