/-
  lib/acc/AccMod3Gates.lean — T46 shared library, P vs NP cell 5' (round 546). Gate-count lower bound for XOR-of-
  MOD_3 circuits with 0/1 weights computing the second count bit b2 on n inputs: if the r gates have pairwise
  different supports and non-constant tables, then n*n <= n + r*((r+3)*(r+3)), i.e. r >= c*n^(2/3) (gates_lower).
  The largest support is the only one containing itself, so the facet lemma bounds it by r - 1 (or it is <= 3);
  every pair of inputs shares a support (pair_cover), and pair_count finishes.
    supL, mem_supL, nd_supL, len_supL, allL_supL, sz, sz_strict, am, am_spec, max_le, gates_lower
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairCover3
import lib.acc.AccPairCount
namespace LibAccMod3Gates
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev cntB bself bne)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd allL allL_t beqT)
open LibAccFacetLemma (facet_lemma allL_of_mem nd_cons)
open LibAccPairCover3 (pair_cover)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)

/-- The positions j < n with P j, largest first. -/
def supL (P : Nat → Bool) : Nat → List Nat
  | 0 => []
  | n + 1 => cond (P n) (n :: supL P n) (supL P n)

theorem mem_supL (P : Nat → Bool) (j : Nat) : ∀ n, memB (supL P n) j = true → P j = true ∧ j < n
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    have h' : memB (cond (P n) (n :: supL P n) (supL P n)) j = true := h
    cases a : P n
    · rw [a] at h'
      obtain ⟨p, l⟩ := mem_supL P j n h'
      exact ⟨p, Nat.lt_succ_of_lt l⟩
    · rw [a] at h'
      have h2 : (Nat.beq j n || memB (supL P n) j) = true := h'
      cases b : Nat.beq j n
      · rw [b, Bool.false_or] at h2
        obtain ⟨p, l⟩ := mem_supL P j n h2
        exact ⟨p, Nat.lt_succ_of_lt l⟩
      · rw [beqT j n b]; exact ⟨a, Nat.lt_succ_self n⟩

theorem supL_mem (P : Nat → Bool) (j : Nat) (hp : P j = true) : ∀ n, j < n → memB (supL P n) j = true
  | 0, h => absurd h (Nat.not_lt_zero j)
  | n + 1, h => by
    show memB (cond (P n) (n :: supL P n) (supL P n)) j = true
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | .inl e =>
      subst e
      rw [hp]; show (Nat.beq j j || _) = true; rw [bself]; rfl
    | .inr l =>
      cases P n
      · exact supL_mem P j hp n l
      · show (Nat.beq j n || memB (supL P n) j) = true
        rw [supL_mem P j hp n l, Bool.or_true]

theorem nomem_supL (P : Nat → Bool) : ∀ n, memB (supL P n) n = false
  | 0 => rfl
  | n + 1 => by
    cases a : memB (supL P (n + 1)) (n + 1)
    · rfl
    · exact absurd (mem_supL P (n + 1) (n + 1) a).2 (Nat.lt_irrefl _)

theorem nomem_supL' (P : Nat → Bool) (j : Nat) : ∀ n, n ≤ j → memB (supL P n) j = false := by
  intro n h
  cases a : memB (supL P n) j
  · rfl
  · exact absurd (mem_supL P j n a).2 (Nat.not_lt_of_ge h)

theorem nd_supL (P : Nat → Bool) : ∀ n, nd (supL P n) = true
  | 0 => rfl
  | n + 1 => by
    show nd (cond (P n) (n :: supL P n) (supL P n)) = true
    cases P n
    · exact nd_supL P n
    · show (!memB (supL P n) n && nd (supL P n)) = true
      rw [nomem_supL' P n n (Nat.le_refl n), nd_supL P n]; rfl

def sz (P : Nat → Bool) (n : Nat) : Nat := cntS P (fun _ => true) n

theorem len_supL (P : Nat → Bool) : ∀ n, (supL P n).length = sz P n
  | 0 => rfl
  | n + 1 => by
    show (cond (P n) (n :: supL P n) (supL P n)).length = cntS P (fun _ => true) n + cond (P n && true) 1 0
    rw [Bool.and_true]
    cases P n
    · exact len_supL P n
    · show (supL P n).length + 1 = _
      rw [len_supL P n]; rfl

theorem sz_gsum (P : Nat → Bool) : ∀ n, gsum (fun b => ind (P b)) n = sz P n
  | 0 => rfl
  | n + 1 => by
    show gsum (fun b => ind (P b)) n + cond (P n) 1 0 = cntS P (fun _ => true) n + cond (P n && true) 1 0
    rw [sz_gsum P n, Bool.and_true]; rfl

theorem sz_mono (P Q : Nat → Bool) : ∀ n, (∀ j, j < n → P j = true → Q j = true) → sz P n ≤ sz Q n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    show cntS P (fun _ => true) n + cond (P n && true) 1 0 ≤ cntS Q (fun _ => true) n + cond (Q n && true) 1 0
    have ih := sz_mono P Q n (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [Bool.and_true, Bool.and_true]
    cases a : P n
    · exact Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_trans ih (Nat.le_add_right _ _))
    · rw [h n (Nat.lt_succ_self n) a]; exact Nat.succ_le_succ ih

theorem sz_strict (P Q : Nat → Bool) : ∀ n, (∀ j, j < n → P j = true → Q j = true) →
    ∀ i, i < n → P i = false → Q i = true → sz P n + 1 ≤ sz Q n
  | 0, _, i, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi, hp, hq => by
    show cntS P (fun _ => true) n + cond (P n && true) 1 0 + 1 ≤ cntS Q (fun _ => true) n + cond (Q n && true) 1 0
    rw [Bool.and_true, Bool.and_true]
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | .inl e =>
      subst e
      rw [hp, hq]
      exact Nat.succ_le_succ (sz_mono P Q i (fun j hj => h j (Nat.lt_succ_of_lt hj)))
    | .inr l =>
      have ih := sz_strict P Q n (fun j hj => h j (Nat.lt_succ_of_lt hj)) i l hp hq
      cases a : P n
      · show sz P n + 0 + 1 ≤ _
        rw [Nat.add_zero]; exact Nat.le_trans ih (Nat.le_add_right _ _)
      · rw [h n (Nat.lt_succ_self n) a]
        show sz P n + 1 + 1 ≤ sz Q n + 1
        exact Nat.succ_le_succ ih

theorem bltF : ∀ a b : Nat, b ≤ a → Nat.blt a b = false
  | _, 0, _ => rfl
  | 0, b + 1, h => absurd h (Nat.not_succ_le_zero b)
  | a + 1, b + 1, h => bltF a b (Nat.le_of_succ_le_succ h)

/-- Index of a largest support among gates 0..r. -/
def am (S : Nat → Nat → Bool) (n : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => cond (Nat.blt (sz (S (am S n r)) n) (sz (S (r + 1)) n)) (r + 1) (am S n r)

theorem am_spec (S : Nat → Nat → Bool) (n : Nat) : ∀ r, am S n r ≤ r ∧ ∀ g, g ≤ r → sz (S g) n ≤ sz (S (am S n r)) n
  | 0 => ⟨Nat.le_refl 0, fun g hg => by
      match g, hg with
      | 0, _ => exact Nat.le_refl _
      | g + 1, h => exact absurd h (Nat.not_succ_le_zero g)⟩
  | r + 1 => by
    obtain ⟨h1, h2⟩ := am_spec S n r
    show cond (Nat.blt (sz (S (am S n r)) n) (sz (S (r + 1)) n)) (r + 1) (am S n r) ≤ r + 1 ∧
      ∀ g, g ≤ r + 1 → sz (S g) n ≤ sz (S (cond (Nat.blt (sz (S (am S n r)) n) (sz (S (r + 1)) n)) (r + 1) (am S n r))) n
    cases b : Nat.blt (sz (S (am S n r)) n) (sz (S (r + 1)) n)
    · have nl : ¬ sz (S (am S n r)) n < sz (S (r + 1)) n := fun q => by
        rw [LibAccSignQ.blt_lt q] at b; exact Bool.noConfusion b
      refine ⟨Nat.le_trans h1 (Nat.le_succ r), fun g hg => ?_⟩
      match Nat.eq_or_lt_of_le hg with
      | .inl e => rw [e]; exact Nat.ge_of_not_lt nl
      | .inr l => exact h2 g (Nat.le_of_lt_succ l)
    · have lt : sz (S (am S n r)) n < sz (S (r + 1)) n := by
        cases Nat.lt_or_ge (sz (S (am S n r)) n) (sz (S (r + 1)) n) with
        | inl q => exact q
        | inr q => rw [bltF _ _ q] at b; exact Bool.noConfusion b
      refine ⟨Nat.le_refl _, fun g hg => ?_⟩
      match Nat.eq_or_lt_of_le hg with
      | .inl e => rw [e]; exact Nat.le_refl _
      | .inr l => exact Nat.le_trans (h2 g (Nat.le_of_lt_succ l)) (Nat.le_of_lt lt)

/-- **The largest support has at most r + 3 positions.** -/
theorem max_le (n R : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) (R + 1) y = b2f (cntB y n))
    (hdist : ∀ g g', g < R + 1 → g' < R + 1 → g ≠ g' → ∃ j, j < n ∧ S g j ≠ S g' j)
    (hnc : ∀ g, g < R + 1 → nc (t g) = true) :
    sz (S (am S n R)) n ≤ R + 4 := by
  obtain ⟨h1, h2⟩ := am_spec S n R
  let g0 := am S n R
  have hg0 : g0 < R + 1 := Nat.lt_succ_of_le h1
  let M := supL (S g0) n
  cases Nat.lt_or_ge (sz (S g0) n) 4 with
  | inl l => exact Nat.le_trans (Nat.le_of_lt l) (Nat.le_add_left 4 R)
  | inr ge =>
    obtain ⟨k, hk⟩ := Nat.le.dest ge
    have hlen : M.length = k + 4 := by
      show (supL (S g0) n).length = k + 4
      rw [len_supL, ← hk, Nat.add_comm]
    have hc0 : allL (S g0) M = true := allL_of_mem _ _ (fun j hj => (mem_supL _ j n hj).1)
    have huniq : ∀ g, g < R + 1 → g ≠ g0 → allL (S g) M = false := by
      intro g hg hne
      cases a : allL (S g) M
      · rfl
      · exfalso
        have sub : ∀ j, j < n → S g0 j = true → S g j = true := fun j hj hp =>
          allL_t _ M a j (supL_mem _ j hp n hj)
        obtain ⟨j, hj, hd⟩ := hdist g g0 hg hg0 hne
        cases b : S g0 j
        · cases c : S g j
          · rw [b, c] at hd; exact hd rfl
          · have st := sz_strict (S g0) (S g) n sub j hj b c
            have le := h2 g (Nat.le_of_lt_succ hg)
            exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans st le)) (Nat.lt_irrefl _)
        · rw [b, sub j hj b] at hd; exact hd rfl
    have f := facet_lemma n (R + 1) k S t M g0 (nd_supL _ n) hlen (fun j hj => (mem_supL _ j n hj).2) hC hg0 hc0 huniq
      (hnc g0 hg0)
    show sz (S g0) n ≤ R + 4
    rw [← hk, Nat.add_comm]
    exact Nat.le_trans (Nat.le_of_succ_le_succ f) (Nat.le_add_right _ _)

/-- **Gate-count lower bound: n*n <= n + r*((r+3)*(r+3)).** -/
theorem gates_lower (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hdist : ∀ g g', g < r → g' < r → g ≠ g' → ∃ j, j < n ∧ S g j ≠ S g' j)
    (hnc : ∀ g, g < r → nc (t g) = true) :
    n * n ≤ n + r * ((r + 3) * (r + 3)) := by
  have pc := LibAccPairCount.pair_count n r (fun g b => S g b) (fun b c hb hc hbc => by
    obtain ⟨g, hg, h1, h2⟩ := pair_cover n r S t hC b c hb hc hbc
    exact ⟨g, hg, h1, h2⟩)
  refine Nat.le_trans pc (Nat.add_le_add_left ?_ n)
  have bd : ∀ g, g < r → sz (S g) n ≤ r + 3 := by
    intro g hg
    match r, hg, hC, hdist, hnc with
    | R + 1, hg, hC, hdist, hnc =>
      exact Nat.le_trans ((am_spec S n R).2 g (Nat.le_of_lt_succ hg)) (max_le n R S t hC hdist hnc)
  refine Nat.le_trans (LibAccHashAvg.gsum_le _ (fun _ => (r + 3) * (r + 3)) r (fun g hg => ?_)) (Nat.le_of_eq (LibAccHashCnt.gsum_const _ r))
  show gsum (fun b => ind (S g b)) n * gsum (fun b => ind (S g b)) n ≤ (r + 3) * (r + 3)
  rw [sz_gsum]
  exact Nat.mul_le_mul (bd g hg) (bd g hg)

end LibAccMod3Gates

#print axioms LibAccMod3Gates.mem_supL
#print axioms LibAccMod3Gates.supL_mem
#print axioms LibAccMod3Gates.nomem_supL
#print axioms LibAccMod3Gates.nomem_supL'
#print axioms LibAccMod3Gates.nd_supL
#print axioms LibAccMod3Gates.len_supL
#print axioms LibAccMod3Gates.sz_gsum
#print axioms LibAccMod3Gates.sz_mono
#print axioms LibAccMod3Gates.sz_strict
#print axioms LibAccMod3Gates.bltF
#print axioms LibAccMod3Gates.am_spec
#print axioms LibAccMod3Gates.max_le
#print axioms LibAccMod3Gates.gates_lower
