/-
  lib/acc/AccFacetLow.lean — T46 shared library, P vs NP cell 5' (round 1123). The facet lemma at an arbitrary
  degree threshold T: for an XOR of 0/1-weight MOD_3 gates whose subset XORs over every T or more distinct positions
  vanish (LowD, i.e. F_2 degree below T), if gate g0 is the only gate whose support contains the D = k + 4 distinct
  positions of M, its table is non-constant and T <= D - 1, then there are at least D + 1 gates (facet_lowdeg).
  The second count bit case (round 544, AccFacetLemma.facet_lemma) is T = 3.
    LowD, facet_countT, one_facetT, facet_gateT, facet_lowdeg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFacetLemma
namespace LibAccFacetLow
set_option autoImplicit false
open LibAccDelta3 (T3 it nc no_two_zero)
open LibAccSubXor (ev upd sub sub_congr' sub_xor sub_ev cntB bself bne)
open LibAccSubXor2 (rotN ev_shift)
open LibAccSubXorTop (xsF)
open LibAccFacetCount (cntS cntS_all xsF_congr)
open LibAccFacetList (memB nd allL allL_t allL_f Pm subXL cntL subXL_congr subXL_zero subXL_cnt cnt_split cntS_off ign_cnt subXL_xs beqT)
open LibAccOneFacet (cnt0 xsF_single exB exB_t exB_f)
open LibAccFacetLemma (rmv mem_rmv nd_rmv len_rmv allL_of_mem mem_cons_rmv fnd fnd_spec nth mem_nth nth_inj)

/-- **Low degree below T**: every subset XOR over at least T distinct positions below n of the gate XOR vanishes. -/
def LowD (n r T : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) : Prop :=
  ∀ (L : List Nat) (x : Nat → Bool), nd L = true → (∀ j, memB L j = true → j < n) → T ≤ L.length →
    subXL L (xsF (fun g y => ev (t g) (cntS (S g) y n)) r) x = false

/-- **Facet count from a single vanishing subset XOR over L** (no circuit target needed). -/
theorem facet_countT (n r m : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (L : List Nat)
    (hnd : nd L = true) (hlen : L.length = m) (hlt : ∀ j, memB L j = true → j < n) (x : Nat → Bool)
    (hZ : subXL L (xsF (fun g y => ev (t g) (cntS (S g) y n)) r) x = false) :
    xsF (fun g _ => cond (allL (S g) L) (it m (rotN (cntS (Pm L (S g)) x n) (t g))).a false) r x = false := by
  have Lq := hZ
  rw [subXL_xs] at Lq
  refine Eq.trans (xsF_congr _ _ x r (fun g _ => ?_)) Lq
  cases a : allL (S g) L
  · obtain ⟨i, hi, hp⟩ := allL_f (S g) L a
    exact (subXL_zero _ i (fun y y' h => by rw [ign_cnt (S g) i hp y y' h n]) L hi x).symm
  · have hall := allL_t (S g) L a
    show (it m (rotN (cntS (Pm L (S g)) x n) (t g))).a = _
    rw [← hlen, ← sub_ev]
    refine Eq.symm (Eq.trans (subXL_congr L _ (fun y => ev (t g) (cntS (Pm L (S g)) y n + cntL L y)) x
      (fun y _ => by rw [cnt_split y n L (S g) hnd (fun j hj => ⟨hall j hj, hlt j hj⟩)])) ?_)
    rw [subXL_cnt (ev (t g)) L _ x hnd (fun y y' h => cntS_off _ L y y' h n)]
    exact sub_congr' _ _ _ (fun w => ev_shift _ (t g) w)

/-- **One facet step.** -/
theorem one_facetT (n r k : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (L : List Nat) (i g0 : Nat)
    (hnd : nd (i :: L) = true) (hlen : L.length = k + 3) (hlt : ∀ j, memB (i :: L) j = true → j < n)
    (T : Nat) (hD : LowD n r T S t) (hT : T ≤ k + 3)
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
  have top := facet_countT n r (k + 1 + 3) S t (i :: L) hnd (show L.length + 1 = k + 1 + 3 by rw [hlen]) hlt x0
    (hD (i :: L) x0 hnd hlt (show T ≤ L.length + 1 by rw [hlen]; exact Nat.le_succ_of_le hT))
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
  have fac := facet_countT n r (k + 3) S t L ndL hlen hltL x0 (hD L x0 ndL hltL (by rw [hlen]; exact hT))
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


theorem facet_gateT (n r k : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (M : List Nat) (g0 i : Nat)
    (hnd : nd M = true) (hlen : M.length = k + 4) (hlt : ∀ j, memB M j = true → j < n)
    (T : Nat) (hD : LowD n r T S t) (hT : T ≤ k + 3)
    (hg0 : g0 < r) (hc0 : allL (S g0) M = true)
    (huniq : ∀ g, g < r → g ≠ g0 → allL (S g) M = false) (hnc : nc (t g0) = true) (hi : memB M i = true) :
    ∃ g, g < r ∧ g ≠ g0 ∧ allL (S g) (rmv i M) = true ∧ S g i = false := by
  have hnd' : nd (i :: rmv i M) = true := by
    show (!memB (rmv i M) i && nd (rmv i M)) = true
    rw [mem_rmv, bself, nd_rmv i M hnd]; cases memB M i <;> rfl
  have hlen' : (rmv i M).length = k + 3 := by
    have q := len_rmv i M hnd hi
    rw [hlen] at q
    exact Nat.succ.inj q
  refine one_facetT n r k S t (rmv i M) i g0 hnd' hlen' (fun j hj => hlt j (by rw [← mem_cons_rmv M i j hi]; exact hj)) T hD hT hg0
    (allL_of_mem _ _ (fun j hj => allL_t _ M hc0 j (by rw [← mem_cons_rmv M i j hi]; exact hj))) (fun g hg hne => ?_) hnc
  cases a : allL (S g) (i :: rmv i M)
  · rfl
  · have b := huniq g hg hne
    rw [allL_of_mem _ M (fun j hj => allL_t _ _ a j (by rw [mem_cons_rmv M i j hi]; exact hj))] at b
    exact Bool.noConfusion b


theorem facet_lowdeg (n r k : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (M : List Nat) (g0 : Nat)
    (hnd : nd M = true) (hlen : M.length = k + 4) (hlt : ∀ j, memB M j = true → j < n)
    (T : Nat) (hD : LowD n r T S t) (hT : T ≤ k + 3)
    (hg0 : g0 < r) (hc0 : allL (S g0) M = true)
    (huniq : ∀ g, g < r → g ≠ g0 → allL (S g) M = false) (hnc : nc (t g0) = true) :
    k + 5 ≤ r := by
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
  apply LibPigeonhole.inj_le (k + 5) r f
  · intro a ha
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with
    | .inl e => rw [e, ftop]; exact hg0
    | .inr l => rw [fl a l]; exact (spec a l).1
  · intro a b ha hb e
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


end LibAccFacetLow

#print axioms LibAccFacetLow.facet_countT
#print axioms LibAccFacetLow.one_facetT
#print axioms LibAccFacetLow.facet_gateT
#print axioms LibAccFacetLow.facet_lowdeg
