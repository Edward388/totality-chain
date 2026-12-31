/-
  ym/GridIn — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 22): the reference sum from below at a smaller scale.
  ym/GridBe.rf_lo measures the reference sum with the points at distance η, the size of the small set.  The bump has to be much narrower than the
  small set, and then (1 − 3 η²)^M is far too small.  Here the points at distance η₀ ≤ η are used, η₀ = a₀ h.
    rf_in    **(2 a₀)³ (1 − 3 η₀²)^M ≤ Rf**
    z_rf     so (8a)³ ζ ≤ δ Rf when (8a)³ ζ ≤ δ (2 a₀)³ (1 − 3 η₀²)^M
    z_ex     **and for r < 1 − 3 η₀² and a ≤ c a₀ there is M ≥ K0 with (8a)³ F r^M ≤ δ Rf for all such grids**: the far points of ym/GridIv.osc
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridIv

namespace GridIn

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open GridCmp GridBump BumpIn GridCount BumpTail BumpPick GridBe GridCnt
open RadMom (ab)
open YMChain (Pos)

section
variable (η η0 h : Q) (a a0 : Nat) (h0 : ratO.le ratR.zero h) (g : Ah η h a) (g0 : Ah η0 h a0) (ha : a0 ≤ a) (B1 : ratO.le ratR.zero (Bq η0))

include h0 g g0 ha B1 in
/-- **the points at distance η₀** -/
theorem rf_in (M : Nat) : ratO.le (cu (a0 * 2) (PolyCut.pw ratR (Bq η0) (M + M))) (Rf η h a (M + M)) := by
  obtain ⟨r, hr⟩ := ConcHalf.le_ex a0 (a * 2) (Nat.le_trans ha (Nat.le_mul_of_pos_right a (by decide)))
  have en : r + a0 * 2 + r = a * 4 := Eq.trans (show r + a0 * 2 + r = (a0 + r) * 2 by lib_nat) (by
    rw [← hr]
    lib_nat)
  have er : ratR.add (ratR.mul (cN ratR r) h) (ratR.neg (ratR.add η η)) = ratR.neg η0 := by
    have c := c2 η h a g
    rw [hr, SU2Char.cN_add] at c
    have g0' : ratR.mul (cN ratR a0) h = η0 := g0
    rw [← c, ← g0']
    lib_ring
  unfold Rf sg
  rw [← en]
  refine co_3 _ (fun _ _ _ => pw_even _ M) _ r (a0 * 2) r (fun i j k hi hj hk => ?_)
  have v : ∀ i, i < a0 * 2 → ab ratR ratO (pt h (ratR.add η η) (r + i)) η0 := fun i hi => by
    have b := ih h h0 i (a0 * 2) (Nat.le_of_lt hi)
    rw [c2 η0 h a0 g0] at b
    have e : pt h (ratR.add η η) (r + i) = ratR.add (ratR.mul (cN ratR i) h) (ratR.neg η0) := by
      unfold pt
      rw [SU2Char.cN_add, ← er]
      lib_ring
    rw [e]
    exact ⟨of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b.2) (by lib_ring), of_cert ratR ratO _ _ _ b.1 (by lib_ring)⟩
  have s := fun x (hx : ab ratR ratO x η0) => to_sub ratR ratO _ _ (TrunProd.ab_mul2 _ _ _ _ hx hx).1
  refine (pw_m _ _ B1 ?_ (M + M)).1
  unfold ga Bq
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (s _ (v i hi)) (s _ (v j hj))) (s _ (v k hk))) (by lib_ring)

include h0 g g0 ha B1 in
theorem z_rf (M : Nat) (ζ δ : Q) (d0 : ratO.le ratR.zero δ) (hz : ratO.le (cu (a * 8) ζ) (ratR.mul δ (cu (a0 * 2) (PolyCut.pw ratR (Bq η0) (M + M))))) :
    ratO.le (cu (a * 8) ζ) (ratR.mul δ (Rf η h a (M + M))) :=
  ratO.le_trans _ _ _ hz (MeasLoss.ml _ _ _ d0 (rf_in η η0 h a a0 h0 g g0 ha B1 M))
end

/-- **the far points** -/
theorem z_ex (K0 c : Nat) (η0 r F δ : Q) (r0 : ratO.le ratR.zero r) (B0 : Pos ratR ratO (Bq η0)) (hr : Pos ratR ratO (ratR.add (Bq η0) (ratR.neg r)))
    (F0 : ratO.le ratR.zero F) (d0 : Pos ratR ratO δ) : ∃ M1, K0 ≤ M1 ∧ ∀ M, M1 ≤ M → ∀ (η h : Q) (a a0 : Nat), ratO.le ratR.zero h → Ah η h a → Ah η0 h a0 → a0 ≤ a →
      a ≤ c * a0 → ratO.le (cu (a * 8) (ratR.mul (PolyCut.pw ratR r (M + M)) F)) (ratR.mul δ (Rf η h a (M + M))) := by
  obtain ⟨M1, hK, hM⟩ := pk_ge K0 r (Bq η0) (ratR.mul (c3 (c * 4)) F) δ r0 B0 hr (ratO.mul_nonneg _ _ (c3_nn _) F0) d0
  refine ⟨M1, hK, fun M hm η h a a0 h0 g g0 ha hc => z_rf η η0 h a a0 h0 g g0 ha B0.1 M _ δ d0.1 ?_⟩
  -- the comparison at M1 passes to every larger degree
  obtain ⟨i, hi⟩ := ConcHalf.le_ex M1 (M + M) (Nat.le_trans hm (Nat.le_add_right M M))
  have up : ratO.le (ratR.mul (ratR.mul (c3 (c * 4)) F) (PolyCut.pw ratR r (M + M))) (ratR.mul δ (PolyCut.pw ratR (Bq η0) (M + M))) := by
    have p := pw_m r (Bq η0) r0 (of_cert ratR ratO _ _ _ hr.1 (by lib_ring)) i
    have b := ratO.mul_nonneg _ _ p.2 (to_sub ratR ratO _ _ hM)
    have d := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ d0.1 (pw_pos _ B0 M1).1) (to_sub ratR ratO _ _ p.1)
    rw [hi, BallMass.pw_ad, BallMass.pw_ad]
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ b d) ?_
    generalize c3 (c * 4) = z
    lib_ring
  have n0 := ratO.mul_nonneg _ _ (pw_m r r r0 (ratO.le_refl _) (M + M)).2 F0
  have s := cu_sc (c * 4) (a0 * 2) (a * 8) (Nat.le_trans (Nat.mul_le_mul_right 8 hc) (Nat.le_of_eq (show c * a0 * 8 = c * 4 * (a0 * 2) by lib_nat))) _ n0
  have t := cu_mo (a0 * 2) _ _ up
  rw [cu_c, cu_c] at t
  refine ratO.le_trans _ _ _ s (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) t)
  unfold cu
  generalize c3 (c * 4) = z
  lib_ring

end GridIn
#print axioms GridIn.rf_in
#print axioms GridIn.z_rf
#print axioms GridIn.z_ex
