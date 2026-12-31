/-
  ym/DefGap — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14t2): the condition on the plaquettes without two values of β.
    DefB s K   **the condition (OPEN)**: on the barrier of ym/BandDer there are numbers d(p) ≥ 0 with (1 + β) (number of sites) Σ_p d(p) ≤ s such that, in the limit, for every plane p
               ⟨w⟩_half ≤ ⟨w⟩_full + d(p) and ⟨w⟩_full + d(p) ≥ 0, where ⟨w⟩ is the normalised mean of the plaquette in the half box and in the full box
    plaq       **DefB gives BandPlaq.PlaqB**, and so BandZero.Band0 (band)
  In terms of the defect 1 − w: the volume times the difference of the mean defects of the full box and of the half box is at most s / (1 + β), only where the loss is on the barrier.
  By ym/PlaqAny each mean defect alone is at most a constant over β times a power of β; the difference times the volume is the open part.
  DefB, PlaqB, Band0, OneCell and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BetaLip
import ym.BandPlaq

namespace DefGap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SphPos SliceKer LatKer LimLe GSeq GBox BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open UVRec (to_sub of_cert nn_add)
open TwistBox (St pls sg)
open SU2Char (cN)
open YMChain (Pos)
open LinkIntegral (pwR)
open LossFall (Ls fq fq_big)
open LossSplit (hq hq_big)
open BandDer (bar slo)
open BandZero (Band0)
open BandPlaq (tot Pd PlaqB)
open PlaqMean (Qh Qf)
open RadMom (ab)
open BetaLip (lip)

/-! ## limits -/

theorem le_sub (a b : Sq) (h : Le a b) : Le (fun _ => ratR.zero) (fun m => ratR.add (b m) (ratR.neg (a m))) := fun δ hδ => by
  obtain ⟨m, k⟩ := h δ hδ
  refine ⟨m, fun i => ?_⟩
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (k i)) ?_
  show ratR.add (ratR.add (ratR.add (b (m + i)) (ratR.neg (a (m + i)))) δ) (ratR.neg ratR.zero) = _
  generalize a (m + i) = x
  generalize b (m + i) = y
  lib_ring

theorem sub_le (a b : Sq) (h : Le (fun _ => ratR.zero) (fun m => ratR.add (b m) (ratR.neg (a m)))) : Le a b := fun δ hδ => by
  obtain ⟨m, k⟩ := h δ hδ
  refine ⟨m, fun i => ?_⟩
  have q := to_sub ratR ratO _ _ (k i)
  refine of_cert ratR ratO _ _ _ q ?_
  show _ = ratR.add (ratR.add (ratR.add (b (m + i)) (ratR.neg (a (m + i)))) δ) (ratR.neg ratR.zero)
  generalize a (m + i) = x
  generalize b (m + i) = y
  lib_ring

/-- **products of sequences which are not negative in the limit** -/
theorem mul_0 (x y : Sq) (hx : Le (fun _ => ratR.zero) x) (hy : Le (fun _ => ratR.zero) y) (bx : Bd x) (yb : Bd y) : Le (fun _ => ratR.zero) (fun m => ratR.mul (x m) (y m)) := fun δ hδ => by
  obtain ⟨B, B0, hB⟩ := bx
  obtain ⟨C, C0, hC⟩ := yb
  have D0 := nn_add ratR ratO _ _ B0 C0
  obtain ⟨η, hη, h1, h2⟩ := ChessTop.small δ hδ
  obtain ⟨e, he, e2⟩ := part (ratR.add (ratR.add ratR.one ratR.one) (ratR.add B C)) η (pos_add _ _ two_pos D0) hη
  have e1 : ratO.le e ratR.one := ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ one_nn D0) he.1) (by
    rw [← e2]
    lib_ring)) h1
  obtain ⟨m, hm⟩ := hx e he
  obtain ⟨m', hm'⟩ := hy e he
  refine ⟨m + m', fun i => ?_⟩
  have a := hm (m' + i)
  have b := hm' (m + i)
  rw [show m + (m' + i) = m + m' + i by lib_nat] at a
  rw [show m' + (m + i) = m + m' + i by lib_nat] at b
  have c := (hB (m + m' + i)).1
  have d := (hC (m + m' + i)).1
  revert a b c d
  show ratO.le ratR.zero (ratR.add (x (m + m' + i)) e) → ratO.le ratR.zero (ratR.add (y (m + m' + i)) e) → _ → _ → ratO.le ratR.zero (ratR.add (ratR.mul (x (m + m' + i)) (y (m + m' + i))) δ)
  generalize x (m + m' + i) = u
  generalize y (m + m' + i) = v
  intro a b c d
  have t := ratO.mul_nonneg _ _ a b
  have t1 := ratO.mul_nonneg _ _ he.1 (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ c) (to_sub ratR ratO _ _ d))
  have t2 := ratO.mul_nonneg _ _ he.1 (to_sub ratR ratO _ _ e1)
  have t3 := nn_add ratR ratO _ _ he.1 (to_sub ratR ratO _ _ h2)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ t t1) (nn_add ratR ratO _ _ t2 t3)) ?_
  rw [← e2]
  lib_ring

/-! ## the statement -/

/-- **the defects on the barrier (open)** -/
def DefB (s K : Nat) : Prop := ∀ k, K ≤ k → ∀ g : Q, ratO.le ratR.zero g → Ls g k (bar s g) → ∃ d : Nat × Nat → Q, (∀ p, p ∈ pls → ratO.le ratR.zero (d p)) ∧
  ratO.le (ratR.mul (ratR.add ratR.one (b2 g)) (tot k d)) (cN ratR s) ∧
  ∀ p, p ∈ pls → Le (fun _ => ratR.zero) (fun m => ratR.add (Qf k g p m) (ratR.mul (d p) (PF (fq k) F0 (b2 g) m))) ∧
    Le (fun m => ratR.mul (PF (fq k) F0 (b2 g) m) (ratR.mul (PF (hq k) F0 (b2 g) m) (Qh k g p m)))
      (fun m => ratR.mul (sq (PF (hq k) F0 (b2 g)) m) (ratR.add (Qf k g p m) (ratR.mul (d p) (PF (fq k) F0 (b2 g) m))))

/-! ## at one value of β -/

theorem in0 (k : Nat) (hs : GSeq.Big (fq k)) : InS (fq k) (0, 0, 0, 0) := ⟨Nat.lt_of_succ_lt hs.1, Nat.lt_of_succ_lt hs.2.1, Nat.lt_of_succ_lt hs.2.2.1, Nat.lt_of_succ_lt hs.2.2.2⟩
theorem inh (k : Nat) (hs : GSeq.Big (hq k)) : InS (hq k) (0, 0, 0, 0) := ⟨Nat.lt_of_succ_lt hs.1, Nat.lt_of_succ_lt hs.2.1, Nat.lt_of_succ_lt hs.2.2.1, Nat.lt_of_succ_lt hs.2.2.2⟩

/-- **the comparison with the loss u** -/
theorem one_b (k : Nat) (g u d : Q) (hg : ratO.le ratR.zero g) (p : Nat × Nat) (hp : p ∈ pls) (hl : Ls g k u)
    (h0 : Le (fun _ => ratR.zero) (fun m => ratR.add (Qf k g p m) (ratR.mul d (PF (fq k) F0 (b2 g) m))))
    (h1 : Le (fun m => ratR.mul (PF (fq k) F0 (b2 g) m) (ratR.mul (PF (hq k) F0 (b2 g) m) (Qh k g p m)))
      (fun m => ratR.mul (sq (PF (hq k) F0 (b2 g)) m) (ratR.add (Qf k g p m) (ratR.mul d (PF (fq k) F0 (b2 g) m))))) :
    Le (fun m => ratR.mul (PF (hq k) F0 (b2 g) m) (Qh k g p m)) (fun m => ratR.mul u (ratR.add (Qf k g p m) (ratR.mul d (PF (fq k) F0 (b2 g) m)))) := by
  have nf := pf_nb _ (fq_big k) F0 (b2 g) (b2_nn g hg)
  have nh := pf_nb _ (hq_big k) F0 (b2 g) (b2_nn g hg)
  obtain ⟨C, C0, hC, _⟩ := lip (fq k) (b2 g) (b2_nn g hg)
  have qb : Bd (Qf k g p) := ⟨C, C0, fun m => (hC (b2 g) (b2_nn g hg) (of_cert ratR ratO _ _ _ one_nn (by
    generalize b2 g = t
    lib_ring)) m).2 _ (in0 k (fq_big k)) p hp⟩
  have yb : Bd (fun m => ratR.add (Qf k g p m) (ratR.mul d (PF (fq k) F0 (b2 g) m))) := bd_add _ _ qb (bd_mul _ _ (bd_const d) nf.bd)
  have xb : Bd (fun m => ratR.add (cm u (PF (fq k) F0 (b2 g)) m) (ratR.neg (sq (PF (hq k) F0 (b2 g)) m))) := by
    obtain ⟨B, B0, hB⟩ := bd_add _ _ (bd_mul _ _ (bd_const u) nf.bd) (bd_mul _ _ (bd_const (ratR.neg ratR.one)) (bd_mul _ _ nh.bd nh.bd))
    refine ⟨B, B0, fun m => ?_⟩
    have h := hB m
    change ab ratR ratO (ratR.add (ratR.mul u (PF (fq k) F0 (b2 g) m)) (ratR.mul (ratR.neg ratR.one) (ratR.mul (PF (hq k) F0 (b2 g) m) (PF (hq k) F0 (b2 g) m)))) B at h
    rw [show ratR.mul (ratR.neg ratR.one) (ratR.mul (PF (hq k) F0 (b2 g) m) (PF (hq k) F0 (b2 g) m)) = ratR.neg (ratR.mul (PF (hq k) F0 (b2 g) m) (PF (hq k) F0 (b2 g) m)) by
      generalize PF (hq k) F0 (b2 g) m = t
      lib_ring] at h
    exact h
  have z := mul_0 _ _ (le_sub _ _ hl) h0 xb yb
  have z1 : Le (fun m => ratR.mul (sq (PF (hq k) F0 (b2 g)) m) (ratR.add (Qf k g p m) (ratR.mul d (PF (fq k) F0 (b2 g) m))))
      (fun m => ratR.mul (PF (fq k) F0 (b2 g) m) (ratR.mul u (ratR.add (Qf k g p m) (ratR.mul d (PF (fq k) F0 (b2 g) m))))) := by
    refine sub_le _ _ (ClosedStep.le_cg _ _ _ _ (fun m => rfl) (fun m => ?_) z)
    show ratR.mul (ratR.add (ratR.mul u (PF (fq k) F0 (b2 g) m)) _) _ = _
    generalize PF (fq k) F0 (b2 g) m = x1
    generalize Qf k g p m = x2
    generalize sq (PF (hq k) F0 (b2 g)) m = x3
    lib_ring
  exact le_cancel _ _ (PF (fq k) F0 (b2 g)) ratR.one LimLe.one_pos (fun m => zn_low _ (fq_big k) _ _ m) (le_tran _ _ _ h1 z1)

/-! ## sums over the planes -/

theorem ss_ct {A : Type} (e : Q) : ∀ l : List A, ss (fun _ => e) l = ratR.mul (cN ratR l.length) e
  | [] => by
    show ratR.zero = ratR.mul ratR.zero e
    lib_ring
  | _ :: l => by
    show ratR.add e (ss (fun _ => e) l) = ratR.mul (ratR.add ratR.one (cN ratR l.length)) e
    rw [ss_ct e l]
    generalize cN ratR l.length = x
    lib_ring

theorem tot_li (k : Nat) (d : Nat × Nat → Q) (t e : Q) :
    tot k (fun p => ratR.add (ratR.mul t (d p)) e) = ratR.add (ratR.mul t (tot k d)) (ratR.mul (ratR.mul (cN ratR (stG (fq k)).length) (cN ratR pls.length)) e) := by
  unfold tot
  rw [GBox.ss_add, PlaqAny.ss_mu, ss_ct]
  generalize ss d pls = x
  generalize cN ratR (stG (fq k)).length = y
  generalize cN ratR pls.length = z
  lib_ring

theorem pw_1 (x : Q) (h : ratO.le ratR.one x) : ∀ n, ratO.le ratR.one (pwR ratR x n)
  | 0 => ratO.le_refl _
  | n + 1 => ExpSwap.ge1 _ _ (pw_1 x h n) h

/-! ## the reduction -/

/-- **PlaqB from the defects** -/
theorem plaq (s K : Nat) (H : DefB s K) : PlaqB s K := fun G hG k hk => by
  obtain ⟨C1, C10, hC1, L1⟩ := lip (hq k) G hG
  obtain ⟨C2, C20, hC2, L2⟩ := lip (fq k) G hG
  obtain ⟨h, hh, h2⟩ := half ratR.one LimLe.one_pos
  have h1 : ratO.le h ratR.one := of_cert ratR ratO _ _ _ hh.1 (by
    rw [← h2]
    lib_ring)
  have W0 := ratO.mul_nonneg _ _ (B2Box.cN_nn ratR ratO one_nn (stG (fq k)).length) (B2Box.cN_nn ratR ratO one_nn pls.length)
  obtain ⟨e0, he0, i0⟩ := part (ratR.add ratR.one (ratR.mul (cN ratR (stG (fq k)).length) (cN ratR pls.length))) h (pos_add _ _ LimLe.one_pos W0) hh
  have s0 := B2Box.cN_nn ratR ratO one_nn s
  have D0 := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ C10 C10) s0
  obtain ⟨e1, he1, i1⟩ := part (ratR.add ratR.one (ratR.add (ratR.add C1 C1) (cN ratR s))) e0 (pos_add _ _ LimLe.one_pos D0) he0
  obtain ⟨a1, ha1, k1, f1⟩ := L1 e1 he1
  obtain ⟨a2, ha2, k2, f2⟩ := L2 e1 he1
  refine ⟨ratR.mul a1 a2, ChessBox.pm _ _ ha1 ha2, fun g g' hg hg' hG' hl hu hL => ?_⟩
  obtain ⟨d, d0, dt, hd⟩ := H k hk g' hg' hL
  have aa1 : ratO.le (ratR.mul a1 a2) a1 := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ ha1.1 (to_sub ratR ratO _ _ k2)) (by lib_ring)
  have aa2 : ratO.le (ratR.mul a1 a2) a2 := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ ha2.1 (to_sub ratR ratO _ _ k1)) (by lib_ring)
  have u1 := ratO.le_trans _ _ _ hu (ratO.add_le_add _ _ _ _ (ratO.le_refl (b2 g')) aa1)
  have u2 := ratO.le_trans _ _ _ hu (ratO.add_le_add _ _ _ _ (ratO.le_refl (b2 g')) aa2)
  have F1 := f1 (b2 g) (b2 g') (b2_nn g' hg') hG' hl u1
  have F2 := f2 (b2 g) (b2 g') (b2_nn g' hg') hG' hl u2
  have g1 : ratO.le (b2 g) (ratR.add G ratR.one) := ratO.le_trans _ _ _ u1 (ratO.add_le_add _ _ _ _ hG' k1)
  have g1' : ratO.le (b2 g') (ratR.add G ratR.one) := ratO.le_trans _ _ _ hl g1
  have B1 := hC1 (b2 g) (b2_nn g hg) g1
  have B1' := hC1 (b2 g') (b2_nn g' hg') g1'
  have q1 : ratO.le ratR.one (ratR.add ratR.one (b2 g')) := of_cert ratR ratO _ _ _ (b2_nn g' hg') (by
    generalize b2 g' = t
    lib_ring)
  have P1 := pw_1 _ q1 s
  have l1 : ratO.le ratR.one (l 10170) := le_dec .o (.l 10170) (by decide +kernel)
  have l0 := ratO.le_trans _ _ _ one_nn l1
  have P0 := ratO.le_trans _ _ _ one_nn P1
  have U0 : ratO.le ratR.zero (bar s g') := ratO.mul_nonneg _ _ l0 (ratO.le_trans _ _ _ one_nn (pw_1 _ q1 (s + 1)))
  refine ⟨fun p => ratR.add (ratR.mul (ratR.mul (bar s g') (ratR.add ratR.one e1)) (d p)) e0, ?_, fun p hp => ?_⟩
  · rw [tot_li]
    have lp1 := ExpSwap.ge1 _ _ l1 P1
    have lp0 := ratO.le_trans _ _ _ one_nn lp1
    have t1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ lp0 (nn_add ratR ratO _ _ one_nn he1.1)) (to_sub ratR ratO _ _ dt)
    have t2 := ratO.mul_nonneg _ _ hh.1 (to_sub ratR ratO _ _ lp1)
    have t3 : ratO.le (ratR.mul (cN ratR s) e1) h := by
      have w := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ he1.1 (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ C10 C10) he1.1)) (ratO.mul_nonneg _ _ W0 he0.1)
      refine of_cert ratR ratO _ _ _ w ?_
      rw [← i0, show ratR.mul (ratR.add ratR.one (ratR.mul (cN ratR (stG (fq k)).length) (cN ratR pls.length))) e0 = ratR.add e0 (ratR.mul (ratR.mul (cN ratR (stG (fq k)).length) (cN ratR pls.length)) e0) by
        generalize ratR.mul (cN ratR (stG (fq k)).length) (cN ratR pls.length) = w
        lib_ring]
      generalize ratR.mul (ratR.mul (cN ratR (stG (fq k)).length) (cN ratR pls.length)) e0 = y
      rw [← i1]
      generalize cN ratR s = x
      lib_ring
    have t4 := ratO.mul_nonneg _ _ lp0 (to_sub ratR ratO _ _ t3)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ t1 t2) (nn_add ratR ratO _ _ t4 he0.1)) ?_
    unfold bar slo
    show ratR.add (ratR.mul (l 10170) (ratR.mul (ratR.add ratR.one (cN ratR s)) (pwR ratR (ratR.add ratR.one (b2 g')) s)))
      (ratR.neg (ratR.add (ratR.mul (ratR.mul (ratR.mul (l 10170) (ratR.mul (pwR ratR (ratR.add ratR.one (b2 g')) s) (ratR.add ratR.one (b2 g')))) (ratR.add ratR.one e1)) (tot k d))
        (ratR.mul (ratR.mul (cN ratR (stG (fq k)).length) (cN ratR pls.length)) e0))) = _
    have i0' : ratR.mul (ratR.mul (cN ratR (stG (fq k)).length) (cN ratR pls.length)) e0 = ratR.add h (ratR.neg e0) := by
      rw [← i0]
      generalize ratR.mul (cN ratR (stG (fq k)).length) (cN ratR pls.length) = w
      lib_ring
    rw [i0']
    generalize pwR ratR (ratR.add ratR.one (b2 g')) s = x1
    generalize cN ratR s = x2
    generalize tot k d = x3
    generalize l 10170 = x4
    generalize ratR.add ratR.one (b2 g') = x5
    have i2 : h = ratR.add ratR.one (ratR.neg h) := by
      rw [← h2]
      lib_ring
    have i3 : ratR.mul h (ratR.add (ratR.mul x4 x1) (ratR.neg ratR.one)) = ratR.add (ratR.add (ratR.mul x4 x1) (ratR.neg (ratR.mul h (ratR.mul x4 x1)))) (ratR.neg h) := by
      have r : ratR.mul h (ratR.mul x4 x1) = ratR.mul (ratR.add ratR.one (ratR.neg h)) (ratR.mul x4 x1) := congrArg (fun t => ratR.mul t (ratR.mul x4 x1)) i2
      have r1 : ratR.mul h (ratR.add (ratR.mul x4 x1) (ratR.neg ratR.one)) = ratR.add (ratR.mul h (ratR.mul x4 x1)) (ratR.neg h) := by lib_ring
      rw [r1]
      refine congrArg (fun t => ratR.add t (ratR.neg h)) (r.trans ?_)
      lib_ring
    rw [i3]
    lib_ring
  · have m1 := one_b k g' (bar s g') (d p) hg' p hp hL (hd p hp).1 (hd p hp).2
    have c1 : Le (fun m => ratR.mul (PF (hq k) F0 (b2 g) m) (Qh k g p m)) (fun m => ratR.add (ratR.mul (PF (hq k) F0 (b2 g') m) (Qh k g' p m)) (ratR.mul (ratR.add C1 C1) e1)) := le_of _ _ (fun m => by
      have r1 := HomPos.ab_mul2 _ _ _ _ (F1 m).1 ((B1 m).2 _ (inh k (hq_big k)) p hp)
      have r2 := HomPos.ab_mul2 _ _ _ _ (B1' m).1 ((F1 m).2 _ (inh k (hq_big k)) p hp)
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ r1.1) (to_sub ratR ratO _ _ r2.1)) ?_
      show ratR.add (ratR.add (ratR.mul (PF (hq k) F0 (b2 g') m) (PlaqMean.qp (hq k) (sg F0) (b2 g') (0, 0, 0, 0) p m)) _) (ratR.neg (ratR.mul (PF (hq k) F0 (b2 g) m) (PlaqMean.qp (hq k) (sg F0) (b2 g) (0, 0, 0, 0) p m))) = _
      generalize PF (hq k) F0 (b2 g) m = x1
      generalize PF (hq k) F0 (b2 g') m = x2
      generalize PlaqMean.qp (hq k) (sg F0) (b2 g) (0, 0, 0, 0) p m = x3
      generalize PlaqMean.qp (hq k) (sg F0) (b2 g') (0, 0, 0, 0) p m = x4
      lib_ring)
    have m2 := LimLe.le_add _ _ _ _ m1 (le_ref (fun _ => ratR.mul (ratR.add C1 C1) e1))
    refine le_tran _ _ _ c1 (le_tran _ _ _ m2 (le_of _ _ (fun m => ?_)))
    have z := zn_low _ (fq_big k) (sg F0) (b2 g) m
    have w1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ U0 (d0 p hp)) (to_sub ratR ratO _ _ (F2 m).1.2)
    have w2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ U0 (d0 p hp)) he1.1) (to_sub ratR ratO _ _ z)
    have w3 := ratO.mul_nonneg _ _ he0.1 (to_sub ratR ratO _ _ z)
    have w4 := nn_add ratR ratO _ _ he1.1 (ratO.mul_nonneg _ _ s0 he1.1)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ w1 w2) (nn_add ratR ratO _ _ w3 w4)) ?_
    show ratR.add (ratR.add (ratR.mul (bar s g') (Qf k g' p m)) (ratR.mul (ratR.add (ratR.mul (ratR.mul (bar s g') (ratR.add ratR.one e1)) (d p)) e0) (PF (fq k) F0 (b2 g) m)))
      (ratR.neg (ratR.add (ratR.mul (bar s g') (ratR.add (Qf k g' p m) (ratR.mul (d p) (PF (fq k) F0 (b2 g') m)))) (ratR.mul (ratR.add C1 C1) e1))) =
      ratR.add (ratR.add (ratR.mul (ratR.mul (bar s g') (d p)) (ratR.add e1 (ratR.neg (ratR.neg (ratR.add (PF (fq k) F0 (b2 g) m) (ratR.neg (PF (fq k) F0 (b2 g') m)))))))
        (ratR.mul (ratR.mul (ratR.mul (bar s g') (d p)) e1) (ratR.add (PF (fq k) F0 (b2 g) m) (ratR.neg ratR.one)))) (ratR.add (ratR.mul e0 (ratR.add (PF (fq k) F0 (b2 g) m) (ratR.neg ratR.one))) (ratR.add e1 (ratR.mul (cN ratR s) e1)))
    have j : ratR.mul (ratR.add C1 C1) e1 = ratR.add e0 (ratR.neg (ratR.add e1 (ratR.mul (cN ratR s) e1))) := by
      rw [← i1]
      generalize cN ratR s = x
      lib_ring
    rw [j]
    generalize PF (fq k) F0 (b2 g) m = x1
    generalize PF (fq k) F0 (b2 g') m = x2
    generalize Qf k g' p m = x3
    generalize bar s g' = x4
    generalize d p = x5
    generalize ratR.mul (cN ratR s) e1 = x6
    lib_ring

/-- **Band0 from the defects** -/
theorem band (s K : Nat) (H : DefB s K) : Band0 (l 10170) (s + 1) K := BandPlaq.band s K (plaq s K H)

end DefGap
#print axioms DefGap.le_sub
#print axioms DefGap.sub_le
#print axioms DefGap.mul_0
#print axioms DefGap.in0
#print axioms DefGap.inh
#print axioms DefGap.one_b
#print axioms DefGap.ss_ct
#print axioms DefGap.tot_li
#print axioms DefGap.pw_1
#print axioms DefGap.plaq
#print axioms DefGap.band
