/-
  lib/acc/AccQuadPartner.lean — T46 shared library, P vs NP cell 5' (round 859). **Pair gates for any target with a
  nonzero pair coefficient (0/1 weights).** AccAffPair.pair_two with the second count bit replaced by any target T:
  in an XOR of counting gates y -> F_g(|y and S_g|) computing T, if the F2 coefficient of T on the pair {i, j} is 1
  (hpair), some gate contains both i and j and has nonzero second difference (pair_twoQ); if the coefficient of T on a list
  L vanishes, the gate coefficients on L cancel (deg_cancelQ) and a gate with nonzero |L|-th difference on L has a
  partner gate (partnerQ, from AccDegPartner.partner). First step of porting the
  0/1 n^2 wire bound (AccWires2) to degree-2 targets such as the AND of two half parities (AccPandCoef).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPandCoef
import lib.acc.AccWires2
namespace LibAccQuadPartner
set_option autoImplicit false
open LibAccSubXor (sub cntB)
open LibAccSubXorTop (xsF)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd subXL subXL_congr subXL_xs)
open LibAccDegCancel (allB allB_mem gate_eval coefX xs_coef)
open LibAccDegPartner (xorF xorF_true coefX_eq)

/-- **Every pair with a nonzero coefficient lies in a gate with a nonzero pair coefficient.** -/
theorem pair_twoQ (n r : Nat) (S F : Nat → Nat → Bool) (T : (Nat → Bool) → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => F g (cntS (S g) y n)) r y = T y)
    (i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j) (hpair : subXL [i, j] T (fun _ => false) = true) :
    ∃ g, g < r ∧ S g i = true ∧ S g j = true ∧ sub 2 (F g) = true := by
  let L : List Nat := [i, j]
  have hnd : nd L = true := by
    show (!(Nat.beq i j || false) && (!false && true)) = true
    rw [LibAccSubXor.bne i j hij]; rfl
  have hm : ∀ m, memB L m = true → m < n := by
    intro m hm
    have hm' : (Nat.beq m i || (Nat.beq m j || false)) = true := hm
    cases a : Nat.beq m i
    · rw [a, Bool.false_or, Bool.or_false] at hm'; rw [LibAccFacetList.beqT m j hm']; exact hj
    · rw [LibAccFacetList.beqT m i a]; exact hi
  have Lq : subXL L (xsF (fun g y => F g (cntS (S g) y n)) r) (fun _ => false) = subXL L T (fun _ => false) :=
    subXL_congr L _ _ _ (fun y _ => hC y)
  rw [subXL_xs, xs_coef n L S F hnd hm r] at Lq
  have t : coefX L S F r = true := by rw [Lq]; exact hpair
  rw [coefX_eq] at t
  obtain ⟨g, hg, cg⟩ := xorF_true _ r t
  have cg' : (allB L (S g) && sub 2 (F g)) = true := cg
  cases a : allB L (S g)
  · rw [a] at cg'; exact Bool.noConfusion cg'
  · rw [a, Bool.true_and] at cg'
    refine ⟨g, hg, allB_mem (S g) L a i ?_, allB_mem (S g) L a j ?_, cg'⟩
    · show (Nat.beq i i || _) = true; rw [LibMod.beq_self]; rfl
    · show (Nat.beq j i || (Nat.beq j j || false)) = true; rw [LibMod.beq_self, Bool.true_or, Bool.or_true]

/-- **Degree cancellation for any target of degree at most 2.** -/
theorem deg_cancelQ (n r : Nat) (S F : Nat → Nat → Bool) (T : (Nat → Bool) → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => F g (cntS (S g) y n)) r y = T y)
    (L : List Nat) (hnd : nd L = true) (hm : ∀ j, memB L j = true → j < n) (hbig : subXL L T (fun _ => false) = false) :
    coefX L S F r = false := by
  have Lq : subXL L (xsF (fun g y => F g (cntS (S g) y n)) r) (fun _ => false) = subXL L T (fun _ => false) :=
    subXL_congr L _ _ _ (fun y _ => hC y)
  rw [subXL_xs, xs_coef n L S F hnd hm r] at Lq
  rw [Lq]; exact hbig

/-- **A nonzero high-degree coefficient needs a partner gate, any degree-2 target.** -/
theorem partnerQ (n r k : Nat) (S F : Nat → Nat → Bool) (T : (Nat → Bool) → Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => F g (cntS (S g) y n)) r y = T y)
    (L : List Nat) (hnd : nd L = true) (hm : ∀ j, memB L j = true → j < n) (hl : L.length = k + 3)
    (hbig : subXL L T (fun _ => false) = false)
    (g0 : Nat) (hg0 : g0 < r) (hin : allB L (S g0) = true) (hco : sub (k + 3) (F g0) = true) :
    ∃ g, g < r ∧ g ≠ g0 ∧ allB L (S g) = true ∧ sub (k + 3) (F g) = true := by
  have z := deg_cancelQ n r S F T hC L hnd hm hbig
  rw [coefX_eq] at z
  have h0 : (allB L (S g0) && sub L.length (F g0)) = true := by rw [hin, hl, hco]; rfl
  obtain ⟨g, hg, hne, cg⟩ := LibAccDegPartner.other _ r g0 hg0 h0 z
  refine ⟨g, hg, hne, ?_, ?_⟩
  · cases a : allB L (S g)
    · rw [a] at cg; exact Bool.noConfusion cg
    · rfl
  · cases a : sub (k + 3) (F g)
    · rw [hl, a, Bool.and_false] at cg; exact Bool.noConfusion cg
    · rfl

end LibAccQuadPartner

#print axioms LibAccQuadPartner.pair_twoQ
#print axioms LibAccQuadPartner.deg_cancelQ
#print axioms LibAccQuadPartner.partnerQ
