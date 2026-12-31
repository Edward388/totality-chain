/-
  lib/acc/AccPairCoverF.lean — T46 shared library, P vs NP cell 5' (round 732). **Pair cover for an XOR of arbitrary
  count gates.** The pair-cover argument of AccPairCover3 never uses the MOD_3 shape of a gate: for an XOR of gates
  y -> F g (|y and S_g|) with any functions F g (so every MOD_m gate, in particular MOD_6) computing the second count
  bit on n inputs, every two inputs share a gate set (pair_coverF), hence n^2 <= n + sum of squared set sizes
  (pair_sumF), and if every set has at most s inputs then n (n - 1) <= s * W where W is the total number of wires
  (wires_fanin). For fan-in at most 5 this gives W >= n (n - 1) / 5 against the n (n - 1) / 4 of the projective-plane
  circuits (AccB2Top2Up12).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairSum
namespace LibAccPairCoverF
set_option autoImplicit false
open LibAccSubXor (ev cntB sub bself bne)
open LibAccSubXorTop (xsF b2f b2_step2)
open LibAccFacetCount (cntS cntS_all xsF_congr)
open LibAccFacetList (memB nd subXL subXL_congr subXL_cnt subXL_xs subXL_zero cnt_split cntS_off ign_cnt Pm beqT)
open LibAccOneFacet (exB exB_t exB_f xsF_zero)

open LibAccSubXor (cntB)
open LibAccDep2Sep (gsum)
open LibAccHashCnt (ind)
open LibAccMod3Gates (sz sz_gsum)

/-- **Every two inputs share a gate support (any gate functions of the count).** -/
theorem pair_coverF (n r : Nat) (S : Nat → Nat → Bool) (F : Nat → Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => F g (cntS (S g) y n)) r y = b2f (cntB y n))
    (i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    ∃ g, g < r ∧ S g i = true ∧ S g j = true := by
  let x0 : Nat → Bool := fun _ => false
  let L : List Nat := [i, j]
  have hnd : nd L = true := by
    show (!(Nat.beq i j || false) && (!false && true)) = true
    rw [bne i j hij]; rfl
  have memL : ∀ m, memB L m = true → m < n := by
    intro m hm
    have hm' : (Nat.beq m i || (Nat.beq m j || false)) = true := hm
    cases a : Nat.beq m i
    · rw [a, Bool.false_or, Bool.or_false] at hm'; rw [beqT m j hm']; exact hj
    · rw [beqT m i a]; exact hi
  have Lq : subXL L (xsF (fun g y => F g (cntS (S g) y n)) r) x0 = subXL L (fun y => b2f (cntB y n)) x0 :=
    subXL_congr L _ _ x0 (fun y _ => hC y)
  rw [subXL_xs] at Lq
  have R : subXL L (fun y => b2f (cntB y n)) x0 = true := by
    have split : ∀ y : Nat → Bool, cntB y n = cntS (Pm L (fun _ => true)) y n + LibAccFacetList.cntL L y := fun y => by
      rw [← cntS_all (fun _ => true) y n (fun _ _ => rfl)]
      exact cnt_split y n L (fun _ => true) hnd (fun m hm => ⟨rfl, memL m hm⟩)
    refine Eq.trans (subXL_congr L _ (fun y => b2f (cntS (Pm L (fun _ => true)) y n + LibAccFacetList.cntL L y)) x0
      (fun y _ => by rw [split y])) ?_
    rw [subXL_cnt b2f L _ x0 hnd (fun y y' h => cntS_off _ L y y' h n)]
    exact LibAccPairCover3.sub2_b2 _
  rw [R] at Lq
  cases e : exB (fun g => S g i && S g j) r
  · exfalso
    have z := exB_f _ r e
    rw [xsF_zero _ x0 r (fun g hg => by
      have zg : (S g i && S g j) = false := z g hg
      show subXL L (fun y => F g (cntS (S g) y n)) x0 = false
      cases a : S g i
      · exact subXL_zero _ i (fun y y' h => by rw [ign_cnt (S g) i a y y' h n]) L
          (show (Nat.beq i i || _) = true by rw [bself]; rfl) x0
      · rw [a, Bool.true_and] at zg
        exact subXL_zero _ j (fun y y' h => by rw [ign_cnt (S g) j zg y y' h n]) L
          (show (Nat.beq j i || (Nat.beq j j || false)) = true by rw [bself, Bool.true_or, Bool.or_true]) x0)] at Lq
    exact Bool.noConfusion Lq
  · obtain ⟨g, hg, hp⟩ := exB_t _ r e
    refine ⟨g, hg, ?_, ?_⟩
    · cases a : S g i
      · rw [a] at hp; exact Bool.noConfusion hp
      · rfl
    · cases a : S g j
      · rw [a, Bool.and_false] at hp; exact Bool.noConfusion hp
      · rfl


/-- **Pair cover, summed.** -/
theorem pair_sumF (n r : Nat) (S : Nat → Nat → Bool) (F : Nat → Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => F g (cntS (S g) y n)) r y = b2f (cntB y n)) :
    n * n ≤ n + gsum (fun g => sz (S g) n * sz (S g) n) r := by
  have pc := LibAccPairCount.pair_count n r (fun g b => S g b) (fun b c hb hc hbc => by
    obtain ⟨g, hg, h1, h2⟩ := pair_coverF n r S F hC b c hb hc hbc
    exact ⟨g, hg, h1, h2⟩)
  refine Nat.le_trans pc (Nat.add_le_add_left (LibAccHashAvg.gsum_le _ _ r (fun g _ => ?_)) n)
  show gsum (fun b => ind (S g b)) n * gsum (fun b => ind (S g b)) n ≤ sz (S g) n * sz (S g) n
  rw [sz_gsum]
  exact Nat.le_refl _

/-- **Bounded fan-in forces quadratically many wires.** -/
theorem wires_fanin (n r s : Nat) (S : Nat → Nat → Bool) (F : Nat → Nat → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => F g (cntS (S g) y n)) r y = b2f (cntB y n))
    (hs : ∀ g, g < r → sz (S g) n ≤ s) :
    n * n ≤ n + s * gsum (fun g => sz (S g) n) r := by
  refine Nat.le_trans (pair_sumF n r S F hC) (Nat.add_le_add_left ?_ n)
  rw [← LibAccHashAvg.gsum_mul]
  exact LibAccHashAvg.gsum_le _ _ r (fun g hg => Nat.mul_le_mul_right _ (hs g hg))

end LibAccPairCoverF

#print axioms LibAccPairCoverF.pair_coverF
#print axioms LibAccPairCoverF.pair_sumF
#print axioms LibAccPairCoverF.wires_fanin
