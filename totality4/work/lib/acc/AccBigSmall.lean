/-
  lib/acc/AccBigSmall.lean — T46 shared library, P vs NP cell 5' (round 1143). Gate-count bound for XOR∘MOD_3
  circuits (0/1 weights) computing the second count bit, with large gates allowed: if the gates are small (at most
  U inputs, U >= 3) or large (non-constant, pairwise different supports, at least U + 2 inputs), then some M has
  n <= M + (number of large gates) and M*M <= M + r*U*U (gates_big_small). The inputs untouched by large gates
  (at least n minus the number of large gates, by LibAccCoverQ.big_cover) are pairwise covered by small gates
  (free_untouched, via LibAccLivePair.live_pair and LibAccPairFree.pair_countP).
    cnt_gsum, cnt_sz, cnt_compl, free_untouched, gates_big_small
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCoverQ
import lib.acc.AccPairFree
namespace LibAccBigSmall
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le)
open LibAccMod3Gates (sz sz_gsum)
open LibAccMaxBound (cnt)
open LibAccDegGe (exB_any exB_any_t exB_any_f)
open LibAccPairFree (pair_countP ind_and_le)
open LibAccCoverQ (big_cover)

theorem cnt_gsum (P : Nat → Bool) : ∀ n, cnt P n = gsum (fun b => ind (P b)) n
  | 0 => rfl
  | k + 1 => by
    show cnt P k + cond (P k) 1 0 = gsum (fun b => ind (P b)) k + cond (P k) 1 0
    rw [cnt_gsum P k]

theorem cnt_sz (P : Nat → Bool) : ∀ n, cnt P n = sz P n
  | 0 => rfl
  | k + 1 => by
    show cnt P k + cond (P k) 1 0 = cntS P (fun _ => true) k + cond (P k && true) 1 0
    rw [Bool.and_true]
    exact congrArg (· + cond (P k) 1 0) (cnt_sz P k)

theorem cnt_compl (P : Nat → Bool) : ∀ n, cnt P n + cnt (fun b => !P b) n = n
  | 0 => rfl
  | k + 1 => by
    show cnt P k + cond (P k) 1 0 + (cnt (fun b => !P b) k + cond (!P k) 1 0) = k + 1
    have ih := cnt_compl P k
    cases P k
    · show cnt P k + 0 + (cnt (fun b => !P b) k + 1) = k + 1
      rw [Nat.add_zero, ← Nat.add_assoc, ih]
    · show cnt P k + 1 + (cnt (fun b => !P b) k + 0) = k + 1
      rw [Nat.add_zero]
      exact (Nat.add_right_comm (cnt P k) 1 (cnt (fun b => !P b) k)).trans (congrArg (· + 1) ih)

/-- **Inputs untouched by the selected gates are pairwise covered by small gates**, so their number m satisfies
  m*m <= m + r*s*s when every unselected gate has at most s inputs. -/
theorem free_untouched (n r s : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (q : Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hsmall : ∀ g, g < r → q g = false → cnt (S g) n ≤ s) :
    gsum (fun b => ind (!exB_any (fun g => q g && S g b) r)) n * gsum (fun b => ind (!exB_any (fun g => q g && S g b) r)) n
      ≤ gsum (fun b => ind (!exB_any (fun g => q g && S g b) r)) n + r * (s * s) := by
  have p := pair_countP n r (fun g b => !q g && S g b) (fun b => !exB_any (fun g => q g && S g b) r)
    (fun b c hb hc hbc fb fc => by
      obtain ⟨g, hg, hA, _⟩ := LibAccLivePair.live_pair n r S t hC b c hb hc hbc (fun _ => false)
      have hA' : (S g b && (S g c && true)) = true := hA
      have nb : exB_any (fun g => q g && S g b) r = false := by
        revert fb; cases exB_any (fun g => q g && S g b) r <;> intro h <;> first | rfl | exact Bool.noConfusion h
      have qg := exB_any_f _ r nb g hg
      refine ⟨g, hg, ?_⟩
      revert hA' qg
      cases q g <;> cases S g b <;> cases S g c <;> intro h1 h2 <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h1 | exact Bool.noConfusion h2)
  refine Nat.le_trans p (Nat.add_le_add_left (Nat.le_trans (gsum_le _ (fun _ => s * s) r (fun g hg => ?_))
    (Nat.le_of_eq (gsum_const _ r))) _)
  have one : gsum (fun b => ind ((!q g && S g b) && !exB_any (fun g => q g && S g b) r)) n ≤ s := by
    cases a : q g
    · refine Nat.le_trans (gsum_le _ (fun b => ind (S g b)) n (fun b _ => ?_)) ?_
      · show ind ((true && S g b) && _) ≤ ind (S g b)
        exact ind_and_le _ _
      · rw [sz_gsum, ← cnt_sz]; exact hsmall g hg a
    · refine Nat.le_trans (Nat.le_of_eq (Eq.trans (LibAccDep2Sep.gsum_congr _ (fun _ => 0) n (fun b _ => rfl)) ?_)) (Nat.zero_le s)
      exact Eq.trans (gsum_const 0 n) (Nat.mul_zero n)
  exact Nat.mul_le_mul one one

/-- **Gate-count bound with large gates.** An XOR of 0/1-weight MOD_3 gates computing the second count bit on n
  inputs, whose gates are small (at most U inputs, U >= 3) or large (in q: non-constant, on pairwise different
  supports, at least U + 2 inputs), has some M with n <= M + (number of large gates) and M*M <= M + r*U*U. -/
theorem gates_big_small (n r U : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (q : Nat → Bool) (hU : 3 ≤ U)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hsmall : ∀ g, g < r → q g = false → cnt (S g) n ≤ U)
    (hnc : ∀ g, g < r → q g = true → nc (t g) = true)
    (hdist : ∀ g g', g < r → g' < r → q g = true → q g' = true → g ≠ g' → (∀ i, i < n → S g i = S g' i) → False)
    (hfan : ∀ g, g < r → q g = true → U + 2 ≤ cnt (S g) n) :
    ∃ M, n ≤ M + cnt q r ∧ M * M ≤ M + r * (U * U) := by
  refine ⟨gsum (fun b => ind (!exB_any (fun g => q g && S g b) r)) n, ?_, free_untouched n r U S t q hC hsmall⟩
  have bc := big_cover n r U S t q hU hC hsmall hnc hdist hfan
  have e := cnt_compl (fun j => exB_any (fun g => q g && S g j) r) n
  refine Nat.le_trans (Nat.le_of_eq e.symm) ?_
  rw [← cnt_gsum (fun b => !exB_any (fun g => q g && S g b) r) n, Nat.add_comm _ (cnt q r)]
  exact Nat.add_le_add_right bc _

end LibAccBigSmall

#print axioms LibAccBigSmall.cnt_gsum
#print axioms LibAccBigSmall.cnt_sz
#print axioms LibAccBigSmall.cnt_compl
#print axioms LibAccBigSmall.free_untouched
#print axioms LibAccBigSmall.gates_big_small
