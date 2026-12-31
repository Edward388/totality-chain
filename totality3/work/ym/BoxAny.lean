/-
  ym/BoxAny — T45, CL1-b3 (Band0, region of BandP, step 47m-15ct): **the Gaussian comparison of a box with any twist in time with the box doubled in time without twist in time**.
  A flat base of the box has four commuting holonomies; that in time is the twist w₀.  The doubled box is compared at the base with w₀ = 1, which we choose.
    form   the form of the box with the twist (c, d) in time as a sum over the times (ym/TimeNum.form has c = 1 and c = −1 only)
    scal   **∏p(scalar box, no twist in time) ≤ 2 ∏p(scalar box, any twist in time)**, from ym/TimeTurn.ratio, with no hypothesis on modes
    gauge  the gauge-fixed form of ym/GaugeBox, with one more factor 4 in the constant
    twice  the form of all colours, as ym/BoxTwo.twice
    gau    **the grid sums, as ym/BoxGau.gau, for every w₀**
  The bases here are flat.  That the action of the lattice is close to these weights on the whole grid is not shown here; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TimeTurn
import ym.BoxGau

namespace BoxAny

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open SU2Char (cN)
open OrthSys OpHodge SiteForm LinkBox GaugeLow TreeMass RootUp HalfOb RingForm RingMode AddRing RingShift BoxShift ScalDbl CurlPiv DblRing
open PivAdd (PD pd pd_nn)
open PivFun (Is su)
open NumSys (Nm' nj uu)
open ModeSum (su_ext su_add su_mul su_nn bx pot)
open BoxPiv (pf pf_t pf_e su_le)
open TimeNum (kt_v kt_n sum_t Kt qq qs en_ex)
open RootLow (o1)
open BoxAt (u1)

section
variable {Y : Type} {s : (Y → Q) → Q} (hs : Sm s) (i N V : Nat) (τ : Nat → Pt i) (τ' : Pt i → Nat) (κ : Nat → Sum Y Y) (κ' : Sum Y Y → Nat)
  (hτ : Nm' (ps i) (N + 1) τ τ') (hN : Nm' (sd s s) V κ κ')

include hs hτ hN in
/-- **the form as a sum over the times, any twist** -/
theorem form (h0 : τ 0 = p0 i) (h1 : τ N = p1 i) (h2 : ∀ t, t < N → sc i (τ t) = some (τ (t + 1))) (U : Nat → (Sum Y Y → Q) → Sum Y Y → Q) (hU : ∀ d, Ln (U d)) (n : Nat) (μ c d : Q)
    (A : (Nat → Q) → Q) (hA : ∀ g, A g = ratR.add (en s U n (fun x => g (κ' x))) (ratR.mul μ (su V (fun y => ratR.mul (g y) (g y)))))
    (f : Nat → Q) (g : Nat → Nat → Q) (hg : ∀ t, t < N + 1 → g t = fun y => f (V * t + y)) (hc : ∀ y, g (N + 1) y = TimeTurn.rt κ κ' c d (fun y => f (V * 0 + y)) y) :
    G s i c d U n μ (fun z => f (Kt i V τ' κ' z)) = bx V A g N := by
  have hr := ps_sm i
  have va : ∀ t y, t < N + 1 → y < V → f (Kt i V τ' κ' (k1 (τ t, κ y))) = g t y := fun t y ht hy => by rw [kt_n i N V τ τ' κ κ' hτ hN t y ht hy, hg t ht]
  have vb : ∀ t y, t < N + 1 → y < V → tB (Us i c d) (fun z => f (Kt i V τ' κ' z)) (k1 (τ t, κ y)) = g (t + 1) y := fun t y ht hy => by
    refine (cb i c d (fun z => f (Kt i V τ' κ' z)) (τ t) (κ y)).trans ?_
    cases Nat.lt_or_ge t N with
    | inl l =>
      rw [h2 t l]
      exact va (t + 1) y (Nat.succ_lt_succ l) hy
    | inr l =>
      have e : t = N := Nat.le_antisymm (Nat.le_of_lt_succ ht) l
      rw [e, h1, sc_p1, hc, ← h0]
      have j : Ji (a1 (fun z => f (Kt i V τ' κ' z)) (τ 0)) (κ y) = Ji (fun x => f (V * 0 + κ' x)) (κ y) := ji_ex _ _ (fun x => by
        show f (Kt i V τ' κ' (k1 (τ 0, x))) = _
        rw [kt_v, hτ.2.2.1 0 (Nat.succ_pos N)]) (κ y)
      show ratR.add (ratR.mul c (f (Kt i V τ' κ' (k1 (τ 0, κ y))))) (ratR.mul d (Ji (a1 (fun z => f (Kt i V τ' κ' z)) (τ 0)) (κ y))) = _
      rw [kt_n i N V τ τ' κ κ' hτ hN 0 y (Nat.succ_pos N) hy, j]
      rfl
  have e1 : Fd (sp (ps i) s) (tB (Us i c d)) (fun z => f (Kt i V τ' κ' z)) = su (N + 1) (fun t => su V (fun y => ratR.mul (ratR.add (g (t + 1) y) (ratR.neg (g t y))) (ratR.add (g (t + 1) y) (ratR.neg (g t y))))) :=
    (sum_t i N V τ τ' κ κ' hτ hN _).trans (su_ext (N + 1) _ _ (fun t ht => su_ext V _ _ (fun y hy => qq (vb t y ht hy) (va t y ht hy))))
  have e2 : su n (fun d => Fd (sp (ps i) s) (tA (U d)) (fun z => f (Kt i V τ' κ' z))) = su (N + 1) (fun t => en s U n (fun x => g t (κ' x))) := by
    rw [su_ext n _ (fun d => ps i (fun x => Fd s (U d) (a1 (fun z => f (Kt i V τ' κ' z)) x))) (fun d _ => fd_A hr hs (U d) _), ← s_su hr (fun x d => Fd s (U d) (a1 (fun z => f (Kt i V τ' κ' z)) x)) n, hτ.2.2.2]
    refine su_ext (N + 1) _ _ (fun t ht => en_ex hs U hU n _ _ (fun k => ?_))
    show f (Kt i V τ' κ' (k1 (τ t, k))) = _
    rw [kt_v, hτ.2.2.1 t ht, hg t ht]
  have e3 : sd (sp (ps i) s) (sp (ps i) s) (fun k => ratR.mul (f (Kt i V τ' κ' k)) (f (Kt i V τ' κ' k))) = su (N + 1) (fun t => su V (fun y => ratR.mul (g t y) (g t y))) :=
    (sum_t i N V τ τ' κ κ' hτ hN _).trans (su_ext (N + 1) _ _ (fun t ht => su_ext V _ _ (fun y hy => qs (va t y ht hy))))
  unfold G en
  rw [su_0]
  show ratR.add (ratR.add (su n (fun d => Fd (sp (ps i) s) (tA (U d)) (fun z => f (Kt i V τ' κ' z)))) (Fd (sp (ps i) s) (tB (Us i c d)) (fun z => f (Kt i V τ' κ' z)))) (ratR.mul μ (sd (sp (ps i) s) (sp (ps i) s) (fun k => ratR.mul (f (Kt i V τ' κ' k)) (f (Kt i V τ' κ' k))))) = _
  rw [e1, e2, e3, ← su_mul, ← su_add, ← su_add]
  unfold bx
  refine su_ext (N + 1) _ _ (fun t _ => ?_)
  rw [hA (g t)]
  show ratR.add (ratR.add (en s U n (fun x => g t (κ' x))) (su V (fun y => ratR.mul (ratR.add (g (t + 1) y) (ratR.neg (g t y))) (ratR.add (g (t + 1) y) (ratR.neg (g t y)))))) (ratR.mul μ (su V (fun y => ratR.mul (g t y) (g t y)))) =
    ratR.add (su V (fun y => ratR.mul (ratR.add (g (t + 1) y) (ratR.neg (g t y))) (ratR.add (g (t + 1) y) (ratR.neg (g t y))))) (ratR.add (en s U n (fun x => g t (κ' x))) (ratR.mul μ (su V (fun y => ratR.mul (g t y) (g t y)))))
  generalize en s U n (fun x => g t (κ' x)) = x1
  generalize su V (fun y => ratR.mul (ratR.add (g (t + 1) y) (ratR.neg (g t y))) (ratR.add (g (t + 1) y) (ratR.neg (g t y)))) = x2
  generalize su V (fun y => ratR.mul (g t y) (g t y)) = x3
  lib_ring
end

/-! ## the numbered box, modes chosen -/

set_option maxHeartbeats 4000000 in
/-- **no twist in time against any twist in time** -/
theorem ratio (j N : Nat) (w1 w2 w3 : Q × Q) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3) (μ : Q) (hμ : Pos ratR ratO μ) (V : Nat)
    (κ : Nat → Sum (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1)))) (κ' : Sum (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) → Nat)
    (hN : Nm' (sd (sp (ps (j + 1)) (sp (ps (j + 1)) (ps (j + 1)))) (sp (ps (j + 1)) (sp (ps (j + 1)) (ps (j + 1))))) V κ κ') (c d : Q) (hc : ratR.add (ratR.mul c c) (ratR.mul d d) = ratR.one)
    (D E : PD (V * (N + 1))) (hD : Is (V * (N + 1)) D (fun f => bx V (ScalRat.Am j w1 w2 w3 μ V κ') (TimeTurn.tf V κ κ' c d N f) N)) (hE : Is (V * (N + 1)) E (fun f => bx V (ScalRat.Am j w1 w2 w3 μ V κ') (pf V N f) N)) :
    ratO.le (pd (V * (N + 1)) E) (ratR.mul (GaussLoss.tw ratR) (pd (V * (N + 1)) D)) := by
  have t0 : ratO.le ratR.zero (GaussLoss.tw ratR) := nn_add ratR ratO _ _ o1 o1
  have iμ := SphPos.inv_pos _ hμ
  have eμ : ratR.mul μ (invQ μ) = ratR.one := mul_invQ _ hμ.2
  have νp : Pos ratR ratO (ratR.mul (GaussLoss.tw ratR) (invQ μ)) := HomPos.pos_mul _ _ (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ o1 (by
    unfold GaussLoss.tw
    lib_ring))) iμ
  have ν0 := νp.1
  have C0 := ScalRat.Cf_nn N
  have Wp : Pos ratR ratO (ratR.mul (ratR.add ratR.one (ScalRat.Cf N)) (ratR.mul (GaussLoss.tw ratR) (invQ μ))) := HomPos.pos_mul _ _ (HomPos.pos_ge _ (of_cert ratR ratO _ _ _ C0 (by
    generalize ScalRat.Cf N = z
    lib_ring))) νp
  have iW := SphPos.inv_pos _ Wp
  have eW : ratR.mul (ratR.mul (ratR.add ratR.one (ScalRat.Cf N)) (ratR.mul (GaussLoss.tw ratR) (invQ μ))) (invQ (ratR.mul (ratR.add ratR.one (ScalRat.Cf N)) (ratR.mul (GaussLoss.tw ratR) (invQ μ)))) = ratR.one := mul_invQ _ Wp.2
  obtain ⟨x, px, r1⟩ := ScalRat.root2 (V * (N + 1))
  obtain ⟨h, ph, qh⟩ := GoodPt.hlf μ hμ
  obtain ⟨ε', pε', e1, e2⟩ := SphPos.qmin h (ratR.mul x (invQ (ratR.mul (ratR.add ratR.one (ScalRat.Cf N)) (ratR.mul (GaussLoss.tw ratR) (invQ μ))))) ph (HomPos.pos_mul _ _ px iW)
  obtain ⟨δ, pδ, δ1, hε⟩ := ScalRat.small ε' pε' j
  have ε0 := ScalRat.e3_nn δ pδ.1 j
  obtain ⟨s1, s2, s3, _, _, _, T, R, cs⟩ := RingDir.slice_dir δ pδ δ1 j w1 w2 w3 h1 h2 h3
  generalize RingDir.e3 δ j = ε at hε ε0 cs
  have lp : Pos ratR ratO (ratR.mul (l2 (j + 1)) (ratR.mul (l2 (j + 1)) (l2 (j + 1)))) := HomPos.pos_mul _ _ (ScalRat.l2_p _) (HomPos.pos_mul _ _ (ScalRat.l2_p _) (ScalRat.l2_p _))
  have A0 := NumSys.nums cs lp V κ κ' hN
  generalize ratR.mul (l2 (j + 1)) (ratR.mul (l2 (j + 1)) (l2 (j + 1))) = lam at cs lp A0
  have ip := SphPos.inv_pos _ lp
  have el' : ratR.mul (invQ lam) lam = ratR.one := (ratR.mul_comm _ _).trans (mul_invQ _ lp.2)
  have P := NumSys.P (sm_d cs.sm cs.sm) cs.ob V κ κ' hN (invQ lam) el'
  have E0 : ∀ g : Nat → Q, ratO.le ratR.zero (su V (fun y => ratR.mul (g y) (g y))) := fun g => su_nn V _ (fun y _ => TwistGap.sq0 ratR ratO _)
  have m0 : ∀ y, ratO.le ratR.zero (mm (RingDir.qm j s1) (mm (RingDir.qm j s2) (RingDir.qm j s3)) y) := fun y => nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO _) (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO _) (TwistGap.sq0 ratR ratO _))
  generalize mm (RingDir.qm j s1) (mm (RingDir.qm j s2) (RingDir.qm j s3)) = mo at cs A0 m0
  have pm : ∀ g, pot V (uu T κ κ') (fun _ => invQ lam) (TimeTurn.ma κ (fun y => ratR.add (mo y) μ)) g = ratR.add (pot V (uu T κ κ') (fun _ => invQ lam) (fun k => mo (pl (κ k))) g) (ratR.mul μ (su V (fun y => ratR.mul (g y) (g y)))) :=
    ScalRat.pot_mu V _ (fun _ => invQ lam) (fun k => mo (pl (κ k))) μ P
  have A1 : ∀ g, ratO.le (ScalRat.Am j w1 w2 w3 μ V κ' g) (ratR.add (pot V (uu T κ κ') (fun _ => invQ lam) (TimeTurn.ma κ (fun y => ratR.add (mo y) μ)) g) (ratR.mul ε (su V (fun y => ratR.mul (g y) (g y))))) := fun g => by
    rw [pm g]
    exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (A0 g).1) (by
      unfold ScalRat.Am
      generalize su V (fun y => ratR.mul (g y) (g y)) = n2
      lib_ring)
  have A2 : ∀ g, ratO.le (pot V (uu T κ κ') (fun _ => invQ lam) (TimeTurn.ma κ (fun y => ratR.add (mo y) μ)) g) (ratR.add (ScalRat.Am j w1 w2 w3 μ V κ' g) (ratR.mul ε (su V (fun y => ratR.mul (g y) (g y))))) := fun g => by
    rw [pm g]
    exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (A0 g).2) (by
      unfold ScalRat.Am
      generalize su V (fun y => ratR.mul (g y) (g y)) = n2
      lib_ring)
  have p0 : ∀ g, ratO.le ratR.zero (pot V (uu T κ κ') (fun _ => invQ lam) (fun k => mo (pl (κ k))) g) := fun g =>
    su_nn V _ (fun k _ => ratO.mul_nonneg _ _ ip.1 (ratO.mul_nonneg _ _ (m0 _) (TwistGap.sq0 ratR ratO _)))
  -- 2 A ≥ μ |g|²
  have hA : ∀ g, ratO.le (ratR.mul μ (su V (fun y => ratR.mul (g y) (g y)))) (ratR.mul (GaussLoss.tw ratR) (ScalRat.Am j w1 w2 w3 μ V κ' g)) := fun g => by
    have a := A2 g
    rw [pm g] at a
    have b := p0 g
    have d := ratO.mul_nonneg _ _ (E0 g) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hε) (to_sub ratR ratO _ _ e1))
    rw [← qh] at a ⊢
    generalize su V (fun y => ratR.mul (g y) (g y)) = n2 at a d ⊢
    generalize pot V (uu T κ κ') (fun _ => invQ lam) (fun k => mo (pl (κ k))) g = y at a b
    generalize ScalRat.Am j w1 w2 w3 (ratR.add h h) V κ' g = z at a ⊢
    have a2 := to_sub ratR ratO _ _ a
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a2 a2) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ b b) (nn_add ratR ratO _ _ d d))) ?_
    unfold GaussLoss.tw
    lib_ring
  have hν : ∀ f : Nat → Q, ratO.le (su (V * (N + 1)) (fun i => ratR.mul (f i) (f i))) (ratR.mul (ratR.mul (GaussLoss.tw ratR) (invQ μ)) (bx V (ScalRat.Am j w1 w2 w3 μ V κ') (TimeTurn.tf V κ κ' c d N f) N)) := fun f => by
    rw [← TimeTurn.nn_tf V κ κ' c d N f]
    unfold BoxPiv.nn bx
    rw [← su_mul]
    refine su_le (N + 1) _ _ (fun t _ => ?_)
    have a := hA (TimeTurn.tf V κ κ' c d N f t)
    have b : ratO.le ratR.zero (su V (fun y => ratR.mul (ratR.add (TimeTurn.tf V κ κ' c d N f (t + 1) y) (ratR.neg (TimeTurn.tf V κ κ' c d N f t y))) (ratR.add (TimeTurn.tf V κ κ' c d N f (t + 1) y) (ratR.neg (TimeTurn.tf V κ κ' c d N f t y))))) := su_nn V _ (fun y _ => TwistGap.sq0 ratR ratO _)
    generalize su V (fun y => ratR.mul (ratR.add (TimeTurn.tf V κ κ' c d N f (t + 1) y) (ratR.neg (TimeTurn.tf V κ κ' c d N f t y))) (ratR.add (TimeTurn.tf V κ κ' c d N f (t + 1) y) (ratR.neg (TimeTurn.tf V κ κ' c d N f t y)))) = b1 at b ⊢
    generalize ScalRat.Am j w1 w2 w3 μ V κ' (TimeTurn.tf V κ κ' c d N f t) = z at a ⊢
    generalize su V (fun y => ratR.mul (TimeTurn.tf V κ κ' c d N f t y) (TimeTurn.tf V κ κ' c d N f t y)) = n2 at a ⊢
    generalize invQ μ = q at iμ eμ ν0 ⊢
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ iμ.1 (to_sub ratR ratO _ _ a)) (ratO.mul_nonneg _ _ ν0 b)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (GaussLoss.tw ratR) q) (ratR.add b1 z)) (ratR.neg (ratR.mul (ratR.mul μ q) n2))) ?_ (by lib_ring)
    rw [eμ, ratR.one_mul]
  have M := TimeTurn.ratio cs.sm cs.mn cs.ob cs.ji V κ κ' hN (invQ lam) el' ip.1 (fun y => ratR.add (mo y) μ) (fun y => nn_add ratR ratO _ _ (m0 y) hμ.1) c d hc N (ScalRat.Am j w1 w2 w3 μ V κ') ε (ratR.mul (GaussLoss.tw ratR) (invQ μ)) ε0 ν0 A1 A2 hν D E hD hE
  have y1 : ratO.le (ratR.mul (ratR.mul ε (ratR.add ratR.one (ScalRat.Cf N))) (ratR.mul (GaussLoss.tw ratR) (invQ μ))) x := by
    have a := ratO.le_trans _ _ _ hε e2
    generalize ratR.mul (GaussLoss.tw ratR) (invQ μ) = ν at eW a Wp ⊢
    generalize ratR.add ratR.one (ScalRat.Cf N) = C1 at eW a Wp ⊢
    generalize invQ (ratR.mul C1 ν) = q at eW a
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ Wp.1 (to_sub ratR ratO _ _ a)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul x (ratR.mul (ratR.mul C1 ν) q)) (ratR.neg (ratR.mul (ratR.mul ε C1) ν))) ?_ (by lib_ring)
    rw [eW]
    lib_ring
  have z1 := r1 _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ε0 (nn_add ratR ratO _ _ o1 C0)) ν0) y1
  refine ratO.le_trans _ _ _ M ?_
  have w0 := pd_nn _ D hD.1
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ w0 (to_sub ratR ratO _ _ z1)) ?_
  generalize PivGau.pc (ratR.add ratR.one (ratR.mul (ratR.mul ε (ratR.add ratR.one (ScalRat.Cf N))) (ratR.mul (GaussLoss.tw ratR) (invQ μ)))) (V * (N + 1)) = a1
  generalize pd (V * (N + 1)) D = a2
  lib_ring

/-- **the scalar box, in any numbering** -/
theorem scal (i j : Nat) (w0 w1 w2 w3 : Q × Q) (h0 : PowTree.C1 w0) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3) (μ : Q) (hμ : Pos ratR ratO μ)
    (N : Nat) (κ : Nat → Sum (Pt i × Y3 (j + 1)) (Pt i × Y3 (j + 1))) (κ' : Sum (Pt i × Y3 (j + 1)) (Pt i × Y3 (j + 1)) → Nat) (hN : Nm' (sd (sp (ps i) (t3 (j + 1))) (sp (ps i) (t3 (j + 1)))) N κ κ')
    (D1 : PD N) (hD1 : Is N D1 (Wb i (j + 1) w1 w2 w3 ratR.one ratR.zero N κ κ' μ)) (DW : PD N) (hW : Is N DW (Wb i (j + 1) w1 w2 w3 w0.1 w0.2 N κ κ' μ)) :
    ratO.le (pd N D1) (ratR.mul (GaussLoss.tw ratR) (pd N DW)) := by
  obtain ⟨M, τ, τ', e, hτ, a0, a1, a2⟩ := TimeNum.ring_t i
  have n1 := NumSys.nu_p (NumSys.nu_p (NumSys.nu_ps (j + 1)) (j + 1)) (j + 1)
  obtain ⟨V, κs, κs', hS⟩ : ∃ V, ∃ (κs : Nat → Sum (Y3 (j + 1)) (Y3 (j + 1))) (κs' : Sum (Y3 (j + 1)) (Y3 (j + 1)) → Nat), Nm' (sd (t3 (j + 1)) (t3 (j + 1))) V κs κs' := ⟨_, NumSys.nu_d n1 n1⟩
  have ht := t3_sm (j + 1)
  obtain ⟨K, hK⟩ := TimeNum.num ht i M V τ τ' κs κs' hτ hS
  have eN := size hN hK
  subst eN
  obtain ⟨DP, hP⟩ := wb_ex i (j + 1) w1 w2 w3 h1 h2 h3 ratR.one ratR.zero c_1 _ K _ hK μ hμ
  obtain ⟨DA, hA⟩ := wb_ex i (j + 1) w1 w2 w3 h1 h2 h3 w0.1 w0.2 h0 _ K _ hK μ hμ
  rw [wb_f i (j + 1) w1 w2 w3 h1 h2 h3 ratR.one ratR.zero c_1 _ K κ _ κ' hK hN μ DP D1 hP hD1, wb_f i (j + 1) w1 w2 w3 h1 h2 h3 w0.1 w0.2 h0 _ K κ _ κ' hK hN μ DA DW hA hW]
  have sl := slice (j + 1) w1 w2 w3 h1 h2 h3
  have hAm : ∀ f, ScalRat.Am j w1 w2 w3 μ V κs' f = ratR.add (en (t3 (j + 1)) (sU (j + 1) w1 w2 w3) 3 (fun x => f (κs' x))) (ratR.mul μ (su V (fun y => ratR.mul (f y) (f y)))) := fun f =>
    congrArg (fun z => ratR.add z (ratR.mul μ (su V (fun y => ratR.mul (f y) (f y))))) (sl.2 (fun x => f (κs' x))).symm
  exact ratio j M w1 w2 w3 h1 h2 h3 μ hμ V κs κs' hS w0.1 w0.2 h0 DA DP
    ⟨hA.1, fun f => (hA.2 f).trans ((wb_g i (j + 1) w1 w2 w3 h1 h2 h3 _ _ h0 _ K _ hK μ f).trans
      (form ht i M V τ τ' κs κs' hτ hS a0 a1 a2 (sU (j + 1) w1 w2 w3) (fun d => (sl.1.ob d).lT) 3 μ w0.1 w0.2 _ hAm f (TimeTurn.tf V κs κs' w0.1 w0.2 M f) (fun t h => TimeTurn.tf_t V κs κs' w0.1 w0.2 M f t h) (fun y => by rw [TimeTurn.tf_e])))⟩
    ⟨hP.1, fun f => (hP.2 f).trans ((wb_g i (j + 1) w1 w2 w3 h1 h2 h3 _ _ c_1 _ K _ hK μ f).trans
      (TimeNum.form ht i M V τ τ' κs κs' hτ hS a0 a1 a2 (sU (j + 1) w1 w2 w3) (fun d => (sl.1.ob d).lT) 3 μ ratR.one _ hAm f (pf V M f) (fun t h => pf_t V M f t h) (fun y => by
        rw [pf_e]
        exact (ratR.one_mul _).symm)))⟩

/-! ## the gauge-fixed forms -/

/-- the constant of the scalar boxes -/
def Ks (p : Nat) (c : Q) : Q := ratR.mul (GaussLoss.fo ratR) (ratR.mul (GaussLoss.fo ratR) (ratR.mul (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)) (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c))))

theorem ks_nn (p : Nat) (c : Q) : ratO.le ratR.zero (Ks p c) := by
  have f0 : ratO.le ratR.zero (GaussLoss.fo ratR) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ o1 o1) (nn_add ratR ratO _ _ o1 o1)
  exact ratO.mul_nonneg _ _ f0 (ratO.mul_nonneg _ _ f0 (TwistGap.sq0 ratR ratO _))

/-- the constant of the doubled box -/
def Kd (p v : Nat) (μ c : Q) : Q := ratR.mul (GaugeTwo.Ch 2 (v + v) μ) (ratR.mul (Ks p c) (PivGau.pc (Kg 4 μ) 2))

/-- **the gauge-fixed box with any twist in time** -/
theorem gauge (i j p g n : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ n) (hi : nj i 1 = n + n) (w0 w1 w2 w3 : Q × Q) (h0 : PowTree.C1 w0) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3)
    (μ μ' c : Q) (hμ : Pos ratR ratO μ) (m0 : ratO.le ratR.zero μ') (c0 : ratO.le ratR.zero c) (hc : ratO.le (GaussLoss.fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (n + n)) (cN ratR (n + n))) μ)))
    (T : GaugeBox.Tree i (j + 1) w0 w1 w2 w3) (T2 : GaugeBox.Tree (i + 1) (j + 1) u1 w1 w2 w3) (hm : ratO.le (ratR.mul μ' (Cm 4 (T2.v + T2.v))) μ)
    (D : PD T.b) (hD : Is T.b D (T.H μ)) (D2 : PD T2.b) (hD2 : Is T2.b D2 (T2.H μ')) :
    ratO.le (ratR.mul (ratR.mul (BoxTwo.Ka p μ) (BoxTwo.Ka p μ)) (pd T2.b D2)) (ratR.mul (ratR.mul (Kd p T2.v μ c) (Kd p T2.v μ c)) (ratR.mul (pd T.b D) (pd T.b D))) := by
  have c1 := c_1
  obtain ⟨G1, _⟩ := BoxShift.box i (j + 1) w0 w1 w2 w3 h0 h1 h2 h3
  obtain ⟨G2, _⟩ := BoxShift.box (i + 1) (j + 1) u1 w1 w2 w3 c1 h1 h2 h3
  obtain ⟨D1, hD1⟩ := wb_ex i (j + 1) w1 w2 w3 h1 h2 h3 ratR.one ratR.zero c1 _ T.κ T.κ' T.hN μ hμ
  obtain ⟨DW, hW⟩ := wb_ex i (j + 1) w1 w2 w3 h1 h2 h3 w0.1 w0.2 h0 _ T.κ T.κ' T.hN μ hμ
  obtain ⟨DW2, hW2⟩ := wb_ex (i + 1) (j + 1) w1 w2 w3 h1 h2 h3 ratR.one ratR.zero c1 _ T2.κ T2.κ' T2.hN μ hμ
  refine GaugeBox.nums _ (pd _ DW2) (pd _ DW) _ _ _ _ _ _ (pd_nn _ DW2 hW2.1) (ks_nn p c) (GaugeLow.pc_nn _ (HomPos.pos_mul _ _ hμ hμ) 2) (TwistGap.sq0 ratR ratO _) ?_ ?_ ?_
  · exact GaugeTwo.high_box (GaugeBox.S4_sm (i + 1) (j + 1)) (bU (i + 1) u1 (j + 1) w1 w2 w3) (bR (i + 1) u1 (j + 1) w1 w2 w3) G2.ob G2.cm 2 (T2.v + T2.v) T2.b T2.κ T2.κ' T2.hN T2.σ T2.t1 T2.t2 T2.hb T2.hM T2.p T2.hp T2.hq
      μ μ' hμ m0 hm DW2 hW2 D2 hD2
  · have a := ScalDbl.twice i j p g n hH hT hi w1 w2 w3 h1 h2 h3 μ c hμ c0 hc _ T.κ T.κ' T.hN _ T2.κ T2.κ' T2.hN D1 hD1 DW2 hW2
    have b := scal i j w0 w1 w2 w3 h0 h1 h2 h3 μ hμ _ T.κ T.κ' T.hN D1 hD1 DW hW
    have b2 := GaugeTwo.sq_le _ _ (pd_nn _ D1 hD1.1) (ratO.le_trans _ _ _ (pd_nn _ D1 hD1.1) b) b
    refine ratO.le_trans _ _ _ a ?_
    have f0 : ratO.le ratR.zero (ratR.mul (GaussLoss.fo ratR) (ratR.mul (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)) (ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c)))) :=
      ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ o1 o1) (nn_add ratR ratO _ _ o1 o1)) (TwistGap.sq0 ratR ratO _)
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ f0 (to_sub ratR ratO _ _ b2)) ?_
    unfold Ks
    generalize ratR.mul (ModeRat.k2 p) (ratR.add ratR.one c) = k
    generalize pd _ DW = x1
    generalize pd _ D1 = x2
    unfold GaussLoss.fo GaussLoss.tw
    lib_ring
  · exact GaugeLow.low_box (GaugeBox.S4_sm i (j + 1)) (bU i w0 (j + 1) w1 w2 w3) (bR i w0 (j + 1) w1 w2 w3) G1.ob G1.cm 2 (T.v + T.v) T.b T.κ T.κ' T.hN T.σ T.t1 T.t2 T.hb T.hM T.p T.hp μ hμ DW hW D hD

open TreeAll AxOne GridBox BoxTwo in
/-- **the box doubled in time, all colours, any twist in time of the box** -/
theorem twice (i j p g n : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ n) (hi : nj i 1 = n + n) (w0 w1 w2 w3 : Q × Q) (h0 : PowTree.C1 w0) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3)
    (μ μ' c : Q) (hμ : Pos ratR ratO μ) (hμ' : Pos ratR ratO μ') (c0 : ratO.le ratR.zero c) (hc : ratO.le (GaussLoss.fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (n + n)) (cN ratR (n + n))) μ)))
    (T : Trs i (j + 1)) (T2 : Trs (i + 1) (j + 1)) (S : Sg T) (S2 : Sg T2) (hm : ratO.le (ratR.mul μ' (Cm 4 (T2.v + T2.v))) μ)
    (k0 : ratO.le ratR.zero (Ka p μ)) (C0 : ratO.le ratR.zero (Kd p T2.v μ c)) :
    ∃ (E : PD (T.b + S.b)) (E2 : PD (T2.b + S2.b)), Is (T.b + S.b) E (FF S w0 w1 w2 w3 μ) ∧ Is (T2.b + S2.b) E2 (FF S2 u1 w1 w2 w3 μ') ∧
      ratO.le (ratR.mul (ratR.mul (ratR.mul (Ka p μ) (Ka p μ)) (ratR.mul (Ka p μ) (Ka p μ))) (pd (T2.b + S2.b) E2))
        (ratR.mul (ratR.mul (ratR.mul (Kd p T2.v μ c) (ratR.add (Kd p T2.v μ c) (Ka p μ))) (ratR.mul (Kd p T2.v μ c) (ratR.add (Kd p T2.v μ c) (Ka p μ)))) (ratR.mul (pd (T.b + S.b) E) (pd (T.b + S.b) E))) := by
  have c1 := ScalDbl.c_1
  obtain ⟨D1, d1⟩ := AxOne.ex S μ hμ
  obtain ⟨D1', d1'⟩ := AxOne.ex S2 μ' hμ'
  obtain ⟨Dp, dp⟩ := GaugeBox.ex (T.T w0 w1 w2 w3) h0 h1 h2 h3 μ hμ
  obtain ⟨Dp', dp'⟩ := GaugeBox.ex (T2.T u1 w1 w2 w3) c1 h1 h2 h3 μ' hμ'
  obtain ⟨Da, da⟩ := GaugeBox.ex (T.T u1 u1 u1 u1) c1 c1 c1 c1 μ hμ
  obtain ⟨Da', da'⟩ := GaugeBox.ex (T2.T u1 u1 u1 u1) c1 c1 c1 c1 μ' hμ'
  have a := gauge i j p g n hH hT hi w0 w1 w2 w3 h0 h1 h2 h3 μ μ' c hμ hμ'.1 c0 hc (T.T w0 w1 w2 w3) (T2.T u1 w1 w2 w3) hm Dp dp Dp' dp'
  have b := gauge i j p g n hH hT hi u1 u1 u1 u1 c1 c1 c1 c1 μ μ' c hμ hμ'.1 c0 hc (T.T u1 u1 u1 u1) (T2.T u1 u1 u1 u1) hm Da da Da' da'
  have e1 : pd (T.T u1 u1 u1 u1).b Da = ratR.mul (pd S.b D1) (pd S.b D1) := AxOne.pair S μ D1 d1 Da da
  have e2 : pd (T2.T u1 u1 u1 u1).b Da' = ratR.mul (pd S2.b D1') (pd S2.b D1') := AxOne.pair S2 μ' D1' d1' Da' da'
  rw [e1, e2] at b
  obtain ⟨E, x1, x2⟩ := GridBox.piv S w0 w1 w2 w3 μ D1 d1 Dp dp
  obtain ⟨E2, y1, y2⟩ := GridBox.piv S2 u1 w1 w2 w3 μ' D1' d1' Dp' dp'
  refine ⟨E, E2, x1, y1, ?_⟩
  rw [x2, y2]
  exact BoxTwo.nums _ _ _ _ _ _ k0 C0 (pd_nn _ D1 d1.1) (pd_nn _ D1' d1'.1) (pd_nn _ Dp' dp'.1) a b

open TreeAll AxOne GridBox BoxTwo PivRan ExpWei CellDbl PivGau PivGrid in
/-- **the two boxes, any twist in time of the box** -/
theorem gau (i j p g n : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ n) (hn : nj i 1 = n + n) (w0 w1 w2 w3 : Q × Q) (h0 : PowTree.C1 w0) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3)
    (μ μ' c : Q) (hμ : Pos ratR ratO μ) (hμ' : Pos ratR ratO μ') (hle : ratO.le μ' μ) (c0 : ratO.le ratR.zero c)
    (hc : ratO.le (GaussLoss.fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (n + n)) (cN ratR (n + n))) μ)))
    (T : Trs i (j + 1)) (T2 : Trs (i + 1) (j + 1)) (S : Sg T) (S2 : Sg T2) (hm : ratO.le (ratR.mul μ' (Cm 4 (T2.v + T2.v))) μ)
    (k0 : ratO.le ratR.zero (Ka p μ)) (C0 : ratO.le ratR.zero (Kd p T2.v μ c))
    (R : Q) (Rp : Pos ratR ratO R) (io : Q) (i0 : ratO.le ratR.zero io) (hio : ratR.mul io (ratR.mul R R) = ratR.one) (M : Nat) (hh : Q) (ph : Pos ratR ratO hh) :
    ∃ (E : PD (T.b + S.b)) (E2 : PD (T2.b + S2.b)), Is (T.b + S.b) E (FF S w0 w1 w2 w3 μ) ∧ Is (T2.b + S2.b) E2 (FF S2 u1 w1 w2 w3 μ') ∧
      ∃ h X, Pos ratR ratO h ∧ ratO.le h hh ∧ ratO.le ratR.zero X ∧ ∀ (e : Q) (N : Nat), ratO.le e (ratR.neg X) → ratO.le X (ratR.add e (ratR.mul (cN ratR N) h)) →
        ∀ (a a2 : (n : Nat) → Vn Nat n → Q),
          (∀ k, k < T2.b + S2.b → ∀ r : Vn Nat k, Wi io M h e (pvs (T2.b + S2.b) E2) a2 k r = ratR.zero ∨ (ratO.le (ratR.add (a2 k r) e) (ratR.neg X) ∧ ratO.le X (ratR.add (ratR.add (a2 k r) e) (ratR.mul (cN ratR N) h)))) →
          ratO.le (ratR.mul (ratR.mul (Ka p μ) (Ka p μ)) (ratR.mul (JJ (J1 N) (T.b + S.b) (Wi io M h e (pvs (T.b + S.b) E) a (T.b + S.b))) (JJ (J1 N) (T.b + S.b) (Wi io M h e (pvs (T.b + S.b) E) a (T.b + S.b)))))
            (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul (ratR.mul (cN ratR N) (cN ratR N)) (ratR.add Kc μ))) (ratR.mul (ratR.mul (Kd p T2.v μ c) (ratR.add (Kd p T2.v μ c) (Ka p μ))) (ratR.add Kc μ)))
              (ratR.mul (cN ratR N) (JJ (J1 N) (T2.b + S2.b) (Wi io M h e (pvs (T2.b + S2.b) E2) a2 (T2.b + S2.b))))) := by
  obtain ⟨E, E2, x1, y1, z⟩ := twice i j p g n hH hT hn w0 w1 w2 w3 h0 h1 h2 h3 μ μ' c hμ hμ' c0 hc T T2 S S2 hm k0 C0
  refine ⟨E, E2, x1, y1, ?_⟩
  have r1 := ran S w0 w1 w2 w3 h0 h1 h2 h3 μ hμ.1 E x1
  have r2 := ran S2 u1 w1 w2 w3 ScalDbl.c_1 h1 h2 h3 μ' hμ'.1 E2 y1
  have q1 : ratO.le (ratR.add Kc μ') (ratR.add Kc μ) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ hle) (by
    generalize Kc = k
    lib_ring)
  have o1' : ratO.le ratR.one (ratR.add Kc μ) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ BoxGau.kc_1) hμ.1) (by
    generalize Kc = k
    lib_ring)
  have q01 : ratO.le μ' (ratR.add Kc μ) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ hle) PivRan.kc_nn) (by
    generalize Kc = k
    lib_ring)
  exact CellThree.cell R Rp io i0 hio M (T.b + S.b) (T2.b + S2.b) (count S S2) E E2 x1.1 y1.1 μ' (ratR.add Kc μ) hμ' q01 o1'
    (fun k hk => ⟨ratO.le_trans _ _ _ hle (r1 k hk).1, (r1 k hk).2⟩) (fun k hk => ⟨(r2 k hk).1, ratO.le_trans _ _ _ (r2 k hk).2 q1⟩)
    (ratR.mul (Ka p μ) (Ka p μ)) (ratR.mul (Kd p T2.v μ c) (ratR.add (Kd p T2.v μ c) (Ka p μ))) (ratO.mul_nonneg _ _ C0 (nn_add ratR ratO _ _ C0 k0)) z hh ph

end BoxAny
#print axioms BoxAny.form
#print axioms BoxAny.ratio
#print axioms BoxAny.scal
#print axioms BoxAny.ks_nn
#print axioms BoxAny.gauge
#print axioms BoxAny.twice
#print axioms BoxAny.gau
