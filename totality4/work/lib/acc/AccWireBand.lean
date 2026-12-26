/-
  lib/acc/AccWireBand.lean — T46 shared library, P vs NP cell 5' (round 1149). Wire versions of the large/small
  gate counts for XOR∘MOD_3 circuits (0/1 weights) computing the second count bit: the inputs untouched by large
  gates satisfy m*m <= m + U*W with W the total number of wires (free_untouched_w); large gates (fan-in >= U + 1)
  number at most W/(U + 1) (large_wires); the gates of fan-in exactly U + 1 number at most their own wires over
  U + 1 (band_wires, wSel); and gates_band_w: some M has n <= M + (large gates) + (U + 1)*(band gates) and
  M*M <= M + U*W.
    free_untouched_w, large_wires, wSel, band_wires, gates_band_w
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBandGates
namespace LibAccWireBand
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS xsF_congr)
open LibAccFacetList (subXL_congr cntS_eqOn)
open LibAccFacetLow (LowD)
open LibAccLowDeriv (tz0 ev_tz0)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccMod3Gates (sz sz_gsum)
open LibAccMaxBound (cnt)
open LibAccDegGe (cnt_congr exB_any exB_any_t exB_any_f)
open LibAccPairFree (pair_countP ind_and_le)
open LibAccCoverB (sumN sum_congr sum_cond)
open LibAccLowDegLarge (low_deg_large)
open LibAccBigSmall (cnt_gsum cnt_sz cnt_compl)
open LibAccBandGates (exB_of cnt_imp cnt_or cnt_union cover_good)

/-- **Inputs untouched by the selected gates are pairwise covered by small gates**, so their number m satisfies
  m*m <= m + s*W (W the total number of wires) when every unselected gate has at most s inputs. -/
theorem free_untouched_w (n r s : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (q : Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hsmall : ∀ g, g < r → q g = false → cnt (S g) n ≤ s) :
    gsum (fun b => ind (!exB_any (fun g => q g && S g b) r)) n * gsum (fun b => ind (!exB_any (fun g => q g && S g b) r)) n
      ≤ gsum (fun b => ind (!exB_any (fun g => q g && S g b) r)) n + s * gsum (fun g => cnt (S g) n) r := by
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
  refine Nat.le_trans p (Nat.add_le_add_left (Nat.le_trans (gsum_le _ (fun g => s * cnt (S g) n) r (fun g hg => ?_))
    (Nat.le_of_eq (gsum_mul s _ r))) _)
  cases a : q g
  · have one : gsum (fun b => ind ((!false && S g b) && !exB_any (fun g => q g && S g b) r)) n ≤ cnt (S g) n := by
      refine Nat.le_trans (gsum_le _ (fun b => ind (S g b)) n (fun b _ => ?_)) ?_
      · exact ind_and_le _ _
      · rw [sz_gsum, ← cnt_sz]; exact Nat.le_refl _
    exact Nat.mul_le_mul (Nat.le_trans one (hsmall g hg a)) one
  · have z : gsum (fun b => ind ((!true && S g b) && !exB_any (fun g => q g && S g b) r)) n = 0 :=
      Eq.trans (LibAccDep2Sep.gsum_congr _ (fun _ => 0) n (fun b _ => rfl)) (Eq.trans (gsum_const 0 n) (Nat.mul_zero n))
    rw [z]; exact Nat.zero_le _


/-- **Large gates are paid by wires**: (U + 1) * (number of gates with fan-in >= U + 1) <= W. -/
theorem large_wires (n U : Nat) (S : Nat → Nat → Bool) (q : Nat → Bool) : ∀ r,
    (∀ g, g < r → q g = true → U + 1 ≤ cnt (S g) n) → (U + 1) * cnt q r ≤ gsum (fun g => cnt (S g) n) r
  | 0, _ => Nat.le_refl 0
  | r + 1, h => by
    show (U + 1) * (cnt q r + cond (q r) 1 0) ≤ gsum (fun g => cnt (S g) n) r + cnt (S r) n
    rw [Nat.left_distrib]
    refine Nat.add_le_add (large_wires n U S q r (fun g l a => h g (Nat.lt_succ_of_lt l) a)) ?_
    cases a : q r
    · exact Nat.zero_le _
    · show (U + 1) * 1 ≤ _
      rw [Nat.mul_one]; exact h r (Nat.lt_succ_self r) a

/-- the wires of the gates selected by p. -/
def wSel (n : Nat) (S : Nat → Nat → Bool) (p : Nat → Bool) (r : Nat) : Nat :=
  gsum (fun g => cond (p g) (cnt (S g) n) 0) r

theorem band_wires (n U : Nat) (S : Nat → Nat → Bool) (q : Nat → Bool) (r : Nat) :
    (U + 1) * cnt (fun g => q g && Nat.beq (cnt (S g) n) (U + 1)) r ≤ wSel n S (fun g => q g && Nat.beq (cnt (S g) n) (U + 1)) r := by
  have l := large_wires n U (fun g i => (q g && Nat.beq (cnt (S g) n) (U + 1)) && S g i) (fun g => q g && Nat.beq (cnt (S g) n) (U + 1)) r
    (fun g _ a => by
      have b : Nat.beq (cnt (S g) n) (U + 1) = true := by
        revert a; cases Nat.beq (cnt (S g) n) (U + 1) <;> cases q g <;> intro h <;> first | rfl | exact Bool.noConfusion h
      rw [cnt_congr _ (S g) n (fun i _ => by rw [a]; rfl)]
      exact Nat.le_of_eq (Nat.eq_of_beq_eq_true b).symm)
  refine Nat.le_trans l (Nat.le_of_eq (LibAccDep2Sep.gsum_congr _ _ r (fun g _ => ?_)))
  show cnt (fun i => (q g && Nat.beq (cnt (S g) n) (U + 1)) && S g i) n = cond (q g && Nat.beq (cnt (S g) n) (U + 1)) (cnt (S g) n) 0
  cases (q g && Nat.beq (cnt (S g) n) (U + 1))
  · exact LibAccDegGe.cnt_false _ (fun _ => rfl) n
  · exact cnt_congr _ _ n (fun i _ => rfl)

/-- **Wire version of gates_band** (M*M <= M + U*W, W the total wires). An XOR of 0/1-weight MOD_3 gates computing the second count
  bit on n inputs whose gates are small (at most U inputs, U >= 3) or large (in q: non-constant, on pairwise different
  supports, at least U + 1 inputs) has some M with n <= M + (large gates) + (U + 1) * (large gates of exactly U + 1
  inputs) and M*M <= M + r*U*U. -/
theorem gates_band_w (n r U : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (q : Nat → Bool) (hU : 3 ≤ U)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = b2f (cntB y n))
    (hsmall : ∀ g, g < r → q g = false → cnt (S g) n ≤ U)
    (hnc : ∀ g, g < r → q g = true → nc (t g) = true)
    (hdist : ∀ g g', g < r → g' < r → q g = true → q g' = true → g ≠ g' → (∀ i, i < n → S g i = S g' i) → False)
    (hfan1 : ∀ g, g < r → q g = true → U + 1 ≤ cnt (S g) n) :
    ∃ M, n ≤ M + cnt q r + (U + 1) * cnt (fun g => q g && Nat.beq (cnt (S g) n) (U + 1)) r ∧ M * M ≤ M + U * gsum (fun g => cnt (S g) n) r := by
  have L0 := low_deg_large n r U S t q (Nat.le_trans (Nat.le_succ 2) hU) hC hsmall
  have L1 : LowD n r (U + 1) (fun g i => q g && S g i) (fun g => cond (q g) (t g) tz0) := by
    intro L x hnd hlt hlen
    refine Eq.trans (subXL_congr L _ _ x (fun y _ => xsF_congr _ _ y r (fun g _ => ?_))) (L0 L x hnd hlt hlen)
    show ev (cond (q g) (t g) tz0) (cntS (fun i => q g && S g i) y n) = ev (cond (q g) (t g) tz0) (cntS (S g) y n)
    cases a : q g
    · show ev tz0 _ = ev tz0 _
      rw [ev_tz0, ev_tz0]
    · show ev (t g) _ = ev (t g) _
      rw [cntS_eqOn (fun i => true && S g i) (S g) y n (fun i _ => by cases S g i <;> rfl)]
  have same : ∀ g, q g = true → cnt (fun i => q g && S g i) n = cnt (S g) n := fun g a =>
    cnt_congr _ _ n (fun i _ => by show (q g && S g i) = S g i; rw [a]; rfl)
  have good := cover_good n r U (fun g i => q g && S g i) (fun g => cond (q g) (t g) tz0) hU L1 q
    (fun g a i => by show (q g && S g i) = false; rw [a]; rfl)
    (fun g hg a => by show nc (cond (q g) (t g) tz0) = true; rw [a]; exact hnc g hg a)
    (fun g g' hg hg' a a' hne e => hdist g g' hg hg' a a' hne (fun i hi => by
      have ei := e i hi
      have u : (q g && S g i) = S g i := by rw [a]; rfl
      have v : (q g' && S g' i) = S g' i := by rw [a']; rfl
      rw [u, v] at ei; exact ei))
    (fun g hg a => by rw [same g a]; exact hfan1 g hg a)
  have band := cnt_union S (fun g => q g && Nat.beq (cnt (S g) n) (U + 1)) n r
  have sumB : sumN (fun g => cond (q g && Nat.beq (cnt (S g) n) (U + 1)) (cnt (S g) n) 0) r
      = (U + 1) * cnt (fun g => q g && Nat.beq (cnt (S g) n) (U + 1)) r := by
    refine Eq.trans (sum_congr _ (fun g => cond (q g && Nat.beq (cnt (S g) n) (U + 1)) (U + 1) 0) r (fun g _ => ?_))
      (sum_cond _ (U + 1) r)
    cases a : (q g && Nat.beq (cnt (S g) n) (U + 1))
    · rfl
    · have b : Nat.beq (cnt (S g) n) (U + 1) = true := by
        revert a; cases Nat.beq (cnt (S g) n) (U + 1) <;> cases q g <;> intro h <;> first | rfl | exact Bool.noConfusion h
      show cnt (S g) n = U + 1
      exact Nat.eq_of_beq_eq_true b
  rw [sumB] at band
  have split := cnt_imp (fun j => exB_any (fun g => q g && S g j) r)
    (fun j => exB_any (fun g => (q g && S g j) && Nat.ble (U + 2) (cnt (fun i => q g && S g i) n)) r
      || exB_any (fun g => (q g && Nat.beq (cnt (S g) n) (U + 1)) && S g j) r) (fun j hj => by
      obtain ⟨g, hg, hqs⟩ := exB_any_t _ r hj
      have qg : q g = true := by revert hqs; cases q g <;> intro h <;> first | rfl | exact Bool.noConfusion h
      have sg : S g j = true := by revert hqs; rw [qg]; exact id
      cases b : Nat.ble (U + 2) (cnt (S g) n)
      · have lt : ¬ U + 2 ≤ cnt (S g) n := Nat.not_le_of_not_ble_eq_true (by rw [b]; exact Bool.noConfusion)
        have e : cnt (S g) n = U + 1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_le lt)) (hfan1 g hg qg)
        have bb : ((q g && Nat.beq (cnt (S g) n) (U + 1)) && S g j) = true := by
          rw [qg, sg, e, LibAccSubXor.bself]; rfl
        rw [exB_of (fun g => (q g && Nat.beq (cnt (S g) n) (U + 1)) && S g j) g bb r hg, Bool.or_true]
      · have gg : ((q g && S g j) && Nat.ble (U + 2) (cnt (fun i => q g && S g i) n)) = true := by
          rw [same g qg, qg, sg, b]; rfl
        rw [exB_of (fun g => (q g && S g j) && Nat.ble (U + 2) (cnt (fun i => q g && S g i) n)) g gg r hg, Bool.true_or]) n
  have tb := Nat.le_trans split (Nat.add_le_add (Nat.le_trans (Nat.le_of_eq rfl) good) band |> Nat.le_trans (cnt_or _ _ n))
  refine ⟨LibAccDep2Sep.gsum (fun b => LibAccHashCnt.ind (!exB_any (fun g => q g && S g b) r)) n, ?_, free_untouched_w n r U S t q hC hsmall⟩
  have e := cnt_compl (fun j => exB_any (fun g => q g && S g j) r) n
  refine Nat.le_trans (Nat.le_of_eq e.symm) ?_
  rw [← cnt_gsum (fun b => !exB_any (fun g => q g && S g b) r) n, Nat.add_assoc, Nat.add_comm _ (cnt q r + _)]
  exact Nat.add_le_add_right tb _

end LibAccWireBand

#print axioms LibAccWireBand.free_untouched_w
#print axioms LibAccWireBand.large_wires
#print axioms LibAccWireBand.band_wires
#print axioms LibAccWireBand.gates_band_w
