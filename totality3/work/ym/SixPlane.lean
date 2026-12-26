/-
  ym/SixPlane — T45, CL1-b3 step 4b and CL3, route (1), step 20: the mean of a plaquette of any plane under the doubling of a side, after closing.
    root       limits: x² ≤ y² and 0 ≤ y give x ≤ y, and the same for the powers 2^j
    in_plane   if the loss of the time side is at most 1 + e, (1 + e) e² ≤ 1, then |a A − c| ≤ e A² for a plaquette in the plane (μ, 3)
    side3      **box with sides sd a, sd b, sd d, sd t, t + 1 = 2^(i+2), loss at most 1 + e, e ≤ 1/2, in the direction 3:  for all six planes the
               insertions a, c at the origin before and after the doubling of the side 3 satisfy |a A − c| ≤ e A²**
  A is the partition function before the doubling, so the mean changes by at most about e.  There is no constant depending on the volume and
  the coupling is arbitrary; the loss is a hypothesis.  The inequalities are those of the limits of the truncation.  Lean 4 core only, no axioms.
-/
import ym.InPlane
import ym.InsSwap
import ym.ExpCorr

namespace SixPlane

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct TrBox TrFlux LimLe GSeq BoxIter
open TwistBox (St pls sg)
open RadMom (ab)
open YMChain (Pos)
open LinkIntegral (pwR)
open PlaqMean (qp)
open BoxDbl (b2 An)
open ClosedStep (cm sq le_cg cm_mono sd hd sd_big F0)
open SideLim (dd)
open FluxSwap (PF s0 s0_ab pn_0)
open ClosedCyc (l le_dec)
open TimeDecay (pw pw_nn)
open WedgeConv (Mj pw_R p_mul p_nn)
open ExpLoss (Lz o1)
open GBox (all6)
open InsSwap (O qp_sg)
open InPlane (qt tp_eps)

/-! ## roots in the limit -/

theorem sq_pos (δ : Q) (h : Pos ratR ratO δ) : Pos ratR ratO (ratR.mul δ δ) := ⟨SphPos.sq0 δ, fun e => h.2 (by
  obtain ⟨t, _, ht⟩ := part δ ratR.one h one_pos
  refine Eq.trans (b := ratR.mul (ratR.mul δ δ) t) ?_ ?_
  · refine Eq.trans (b := ratR.mul δ (ratR.mul δ t)) ?_ ?_
    · rw [ht]
      lib_ring
    · lib_ring
  · rw [e]
    lib_ring)⟩

theorem root (x y : Sq) (hy : ∀ m, ratO.le ratR.zero (y m)) (h : Le (sq x) (sq y)) : Le x y := fun δ hδ => by
  obtain ⟨η, hη, e2⟩ := half _ (sq_pos δ hδ)
  obtain ⟨m, hm⟩ := h η hη
  refine ⟨m, fun i => ?_⟩
  cases ratO.le_total (x (m + i)) (ratR.add (y (m + i)) δ) with
  | inl k => exact k
  | inr k =>
    exfalso
    have p := hm i
    have y0 := hy (m + i)
    change ratO.le (ratR.mul (x (m + i)) (x (m + i))) (ratR.add (ratR.mul (y (m + i)) (y (m + i))) η) at p
    have s := OpPow.pw_le _ _ (add_nn _ _ y0 hδ.1) k 1
    change ratO.le (ratR.mul (ratR.add (y (m + i)) δ) (ratR.add (y (m + i)) δ)) (ratR.mul (x (m + i)) (x (m + i))) at s
    have t := UVRec.to_sub ratR ratO _ _ (ratO.le_trans _ _ _ s p)
    have w := ratO.mul_nonneg _ _ y0 hδ.1
    refine hη.2 (ratO.le_antisymm _ _ ?_ hη.1)
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (add_nn _ _ t (add_nn _ _ w w)) (R2aAbs.leq ratR ratO _ _ ?_)
    generalize y (m + i) = a at *
    rw [show ratR.mul (ratR.add a δ) (ratR.add a δ) = ratR.add (ratR.mul a a) (ratR.add (ratR.add (ratR.mul a δ) (ratR.mul a δ)) (ratR.mul δ δ)) by lib_ring, ← e2]
    lib_ring

theorem root_pw (x y : Sq) (hy : ∀ m, ratO.le ratR.zero (y m)) : ∀ j, Le (fun m => pw (x m) j) (fun m => pw (y m) j) → Le x y
  | 0, h => h
  | j + 1, h => root_pw x y hy j (root (fun m => pw (x m) j) (fun m => pw (y m) j) (fun m => pw_nn _ (hy m) j) h)

theorem pw_neg (x : Q) : ∀ j, pw (ratR.neg x) (j + 1) = pw x (j + 1)
  | 0 => by
    show ratR.mul (ratR.neg x) (ratR.neg x) = ratR.mul x x
    lib_ring
  | j + 1 => by
    show ratR.mul (pw (ratR.neg x) (j + 1)) (pw (ratR.neg x) (j + 1)) = ratR.mul (pw x (j + 1)) (pw x (j + 1))
    rw [pw_neg x j]

/-! ## the constant -/

theorem p_one (e : Q) (h0 : ratO.le ratR.zero e) (h1 : ratO.le e ratR.one) (n : Nat) : ratO.le (pwR ratR e n) ratR.one := by
  have q := WedgeConv.p_mono e ratR.one h0 h1 n
  have o : ∀ n, pwR ratR ratR.one n = ratR.one := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      show ratR.mul (pwR ratR ratR.one n) ratR.one = ratR.one
      rw [ih]
      exact ratR.one_mul _
  rw [o n] at q
  exact q

/-- (1 + e) (e²)^(2 M) ≤ e^(2 M + 2) for M = 2^(i+2) − 1 -/
theorem const (e : Q) (h0 : ratO.le ratR.zero e) (h1 : ratO.le e ratR.one) (hs : ratO.le (ratR.mul (ratR.add ratR.one e) (ratR.mul e e)) ratR.one) (i : Nat) :
    ratO.le (ratR.mul (ratR.add ratR.one e) (ratR.mul (pwR ratR (ratR.mul e e) (Mj (i + 2))) (pwR ratR (ratR.mul e e) (Mj (i + 2))))) (pw e (i + 2 + 1)) := by
  have k : ratO.le (pwR ratR e (Mj (i + 2))) (ratR.mul e e) := by
    have a := GramCorr.mr _ _ _ (p_one e h0 h1 (Mj (i + 1) + (Mj i + Mj i))) (SphPos.sq0 e)
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ a (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _)))
    show ratR.mul (ratR.mul (pwR ratR e (Mj (i + 1) + (Mj i + Mj i))) e) e = _
    generalize pwR ratR e (Mj (i + 1) + (Mj i + Mj i)) = c
    lib_ring
  have kn := p_nn e h0 (Mj (i + 2))
  have e2 : pw e (i + 2 + 1) = ratR.mul (ratR.mul (pwR ratR e (Mj (i + 2))) e) (ratR.mul (pwR ratR e (Mj (i + 2))) e) := by
    show ratR.mul (pw e (i + 2)) (pw e (i + 2)) = _
    rw [pw_R]
    rfl
  rw [e2, p_mul]
  generalize pwR ratR e (Mj (i + 2)) = q at *
  have k2 := OpPow.pw_le _ _ kn k 1
  change ratO.le (ratR.mul q q) (ratR.mul (ratR.mul e e) (ratR.mul e e)) at k2
  have o0 : ratO.le ratR.zero (ratR.add ratR.one e) := add_nn _ _ one_nn h0
  have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ o0 (SphPos.sq0 q)) (UVRec.to_sub ratR ratO _ _ k2)
  have b := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (SphPos.sq0 q) (SphPos.sq0 e)) (UVRec.to_sub ratR ratO _ _ hs)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (add_nn _ _ a b) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

/-! ## a plaquette in the plane of the doubled side -/

section
variable (L : Tr) (g : Q) (σ : Tr → Nat × Nat → Q) (hg : ratO.le ratR.zero g) (hσ : ∀ z p, ab ratR ratO (σ z p) ratR.one) (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2)
include hg hσ hL

theorem an_nn (n m : Nat) : ratO.le ratR.zero (An L g σ (n + 1) m) := ratO.le_trans _ _ _ one_nn (SideLim.an_ge L g σ hL n m)

/-- **the plane (μ, 3)** -/
theorem in_plane (i r : Nat) (hr : r = Mj (i + 2)) (z : Tr) (hz : In L z) (μ : Nat) (hμ : μ < 3) (e : Q) (h0 : ratO.le ratR.zero e) (h1 : ratO.le e ratR.one)
    (hs : ratO.le (ratR.mul (ratR.add ratR.one e) (ratR.mul e e)) ratR.one) (h : Le (sq (An L g σ (dd r))) (cm (ratR.add ratR.one e) (An L g σ (dd (dd r))))) :
    Le (fun m => ratR.mul (qt L g σ (dd (dd r)) z μ m) (An L g σ (dd (dd r)) m)) (fun m => ratR.add (qt L g σ (dd (dd (dd r))) z μ m) (ratR.mul e (sq (An L g σ (dd (dd r))) m))) ∧
    Le (qt L g σ (dd (dd (dd r))) z μ) (fun m => ratR.add (ratR.mul (qt L g σ (dd (dd r)) z μ m) (An L g σ (dd (dd r)) m)) (ratR.mul e (sq (An L g σ (dd (dd r))) m))) := by
  have hA := TimeDecay.dbl L g σ hg hσ r e h1 h0 (an_nn L g σ hg hσ hL (dd r + dd r)) h
  have q : Le (fun m => pw (ratR.add (ratR.mul (qt L g σ (dd (dd r)) z μ m) (An L g σ (dd (dd r)) m)) (ratR.neg (qt L g σ (dd (dd (dd r))) z μ m))) (i + 2 + 1))
      (cm (ratR.mul (ratR.add ratR.one e) (ratR.mul (pwR ratR (ratR.mul e e) (Mj (i + 2))) (pwR ratR (ratR.mul e e) (Mj (i + 2))))) (fun m => pw (sq (An L g σ (dd (dd r))) m) (i + 2 + 1))) :=
    tp_eps L g σ hg hσ hL (i + 2) (dd r) (by rw [hr]) z hz μ hμ (ratR.add ratR.one e) (ratR.mul e e) (SphPos.sq0 e) (add_nn _ _ one_nn h0) h hA
  have ne : ∀ m, ratO.le ratR.zero (ratR.mul e (sq (An L g σ (dd (dd r))) m)) := fun m => ratO.mul_nonneg _ _ h0 (SphPos.sq0 _)
  have q2 : Le (fun m => pw (ratR.add (ratR.mul (qt L g σ (dd (dd r)) z μ m) (An L g σ (dd (dd r)) m)) (ratR.neg (qt L g σ (dd (dd (dd r))) z μ m))) (i + 2 + 1))
      (fun m => pw (ratR.mul e (sq (An L g σ (dd (dd r))) m)) (i + 2 + 1)) := by
    refine le_tran _ _ _ q (le_of _ _ (fun m => ?_))
    rw [OpPow.pw_mul]
    exact GramCorr.mr _ _ _ (const e h0 h1 hs i) (pw_nn _ (SphPos.sq0 _) (i + 2 + 1))
  have u1 := root_pw _ _ ne (i + 2 + 1) q2
  have u2 := root_pw (fun m => ratR.neg (ratR.add (ratR.mul (qt L g σ (dd (dd r)) z μ m) (An L g σ (dd (dd r)) m)) (ratR.neg (qt L g σ (dd (dd (dd r))) z μ m)))) _ ne (i + 2 + 1)
    (le_cg _ _ _ _ (fun m => (pw_neg _ (i + 2)).symm) (fun _ => rfl) q2)
  constructor
  · refine le_cg _ _ _ _ (fun m => ?_) (fun m => ratR.add_comm _ _) (le_add _ _ _ _ u1 (le_ref (qt L g σ (dd (dd (dd r))) z μ)))
    generalize ratR.mul (qt L g σ (dd (dd r)) z μ m) (An L g σ (dd (dd r)) m) = x
    generalize qt L g σ (dd (dd (dd r))) z μ m = y
    lib_ring
  · refine le_cg _ _ _ _ (fun m => ?_) (fun m => ratR.add_comm _ _) (le_add _ _ _ _ u2 (le_ref (fun m => ratR.mul (qt L g σ (dd (dd r)) z μ m) (An L g σ (dd (dd r)) m))))
    generalize ratR.mul (qt L g σ (dd (dd r)) z μ m) (An L g σ (dd (dd r)) m) = x
    generalize qt L g σ (dd (dd (dd r))) z μ m = y
    lib_ring

end

/-! ## all planes -/

/-- **the change of the insertion at the origin**: |a A − c| ≤ e A² -/
def Dq (g : Q) (s s' : St) (p : Nat × Nat) (e : Q) : Prop :=
  Le (fun m => ratR.mul (qp s (sg F0) (b2 g) O p m) (PF s F0 (b2 g) m)) (fun m => ratR.add (qp s' (sg F0) (b2 g) O p m) (ratR.mul e (sq (PF s F0 (b2 g)) m))) ∧
  Le (qp s' (sg F0) (b2 g) O p) (fun m => ratR.add (ratR.mul (qp s (sg F0) (b2 g) O p m) (PF s F0 (b2 g) m)) (ratR.mul e (sq (PF s F0 (b2 g)) m)))

section
variable (g : Q) (hg : ratO.le ratR.zero g) (a b d : Nat)

theorem k_q (t : Nat) (p : Nat × Nat) (hp : p ∈ pls) (m : Nat) :
    qp (bx (sd a, sd b, sd d) t) (sg4 (sd a, sd b, sd d) s0 (fun _ => no)) (b2 g) O p m = qp (sd a, sd b, sd d, t + 1) (sg F0) (b2 g) O p m :=
  qp_sg (bx (sd a, sd b, sd d) t) _ _ (fun z _ => all6 (fun p => sg4 (sd a, sd b, sd d) s0 (fun _ => no) z p = sg [] z p) rfl rfl rfl rfl rfl rfl) (b2 g) O
    ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos t⟩ p hp m

include hg in
/-- **the doubling of the side 3, all six planes** -/
theorem side3 (i t : Nat) (ht : t = Mj (i + 2)) (x0 x1 x2 e : Q) (h : Lz g (a, b, d, t) x0 x1 x2 e) (h0 : ratO.le ratR.zero e) (h1 : ratO.le e (l 5000))
    (p : Nat × Nat) (hp : p ∈ pls) : Dq g (sd a, sd b, sd d, sd t) (sd a, sd b, sd d, sd (dd t)) p e := by
  have e1 : ratO.le e ratR.one := ratO.le_trans _ _ _ h1 (le_dec (.l 5000) .o (by decide +kernel))
  have es : ratO.le (ratR.mul (ratR.add ratR.one e) (ratR.mul e e)) ratR.one := by
    have o0 : ratO.le ratR.zero (ratR.add ratR.one e) := add_nn _ _ one_nn h0
    have q2 := FreeIter.q2_le _ _ h0 h1
    have a1 := le_mulr _ _ _ o0 q2
    have a2 := GramCorr.mr _ _ _ (ratO.add_le_add _ _ _ _ (ratO.le_refl ratR.one) h1) (SphPos.sq0 (l 5000))
    exact ratO.le_trans _ _ _ a1 (ratO.le_trans _ _ _ a2 (le_dec (.mul (.add .o (.l 5000)) (.mul (.l 5000) (.l 5000))) .o (by decide +kernel)))
  have pn : ∀ n m, An (sd a, sd b, sd d) g s0 n m = PF (sd a, sd b, sd d, n + 1) F0 (b2 g) m := fun n m => pn_0 m (sd a, sd b, sd d) n g
  have hL : 1 < sd a ∧ 1 < sd b ∧ 1 < sd d := ⟨sd_big a, sd_big b, sd_big d⟩
  have lz : Le (sq (An (sd a, sd b, sd d) g s0 (dd t))) (cm (ratR.add ratR.one e) (An (sd a, sd b, sd d) g s0 (dd (dd t)))) :=
    le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn (dd t) m).symm) (fun m => congrArg (ratR.mul (o1 e)) (pn (dd (dd t)) m).symm) h.l3
  have z0 : In (sd a, sd b, sd d) (0, 0, 0) := ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _⟩
  -- the change of notation
  have cv : ∀ p, p ∈ pls →
      Le (fun m => ratR.mul (qp (bx (sd a, sd b, sd d) (dd (dd t))) (sg4 (sd a, sd b, sd d) s0 (fun _ => no)) (b2 g) O p m) (An (sd a, sd b, sd d) g s0 (dd (dd t)) m))
        (fun m => ratR.add (qp (bx (sd a, sd b, sd d) (dd (dd (dd t)))) (sg4 (sd a, sd b, sd d) s0 (fun _ => no)) (b2 g) O p m) (ratR.mul e (sq (An (sd a, sd b, sd d) g s0 (dd (dd t))) m))) ∧
      Le (qp (bx (sd a, sd b, sd d) (dd (dd (dd t)))) (sg4 (sd a, sd b, sd d) s0 (fun _ => no)) (b2 g) O p)
        (fun m => ratR.add (ratR.mul (qp (bx (sd a, sd b, sd d) (dd (dd t))) (sg4 (sd a, sd b, sd d) s0 (fun _ => no)) (b2 g) O p m) (An (sd a, sd b, sd d) g s0 (dd (dd t)) m))
          (ratR.mul e (sq (An (sd a, sd b, sd d) g s0 (dd (dd t))) m))) →
      Dq g (sd a, sd b, sd d, sd t) (sd a, sd b, sd d, sd (dd t)) p e := fun p hp q =>
    ⟨le_cg _ _ _ _ (fun m => congr (congrArg ratR.mul (k_q g a b d _ p hp m)) (pn _ m))
        (fun m => congr (congrArg ratR.add (k_q g a b d _ p hp m)) (congrArg (fun x => ratR.mul e (ratR.mul x x)) (pn _ m))) q.1,
      le_cg _ _ _ _ (fun m => k_q g a b d _ p hp m)
        (fun m => congr (congrArg ratR.add (congr (congrArg ratR.mul (k_q g a b d _ p hp m)) (pn _ m))) (congrArg (fun x => ratR.mul e (ratR.mul x x)) (pn _ m))) q.2⟩
  -- planes of space
  have sp : ∀ p, p ∈ pl3 → Dq g (sd a, sd b, sd d, sd t) (sd a, sd b, sd d, sd (dd t)) p e := fun p hp => by
    have nn := an_nn (sd a, sd b, sd d) g s0 hg s0_ab hL
    have hA := TimeDecay.dbl (sd a, sd b, sd d) g s0 hg s0_ab t e e1 h0 (nn (dd t + dd t)) lz
    have q := PairBox.pair_eps (sd a, sd b, sd d) (dd t) g s0 hg s0_ab (0, 0, 0) z0 p hp (ratR.mul e e) hA
    have w : Le (fun m => ratR.mul (ratR.mul e e) (An (sd a, sd b, sd d) g s0 (dd (dd (dd t))) m)) (fun m => ratR.mul e (sq (An (sd a, sd b, sd d) g s0 (dd (dd t))) m)) := by
      refine le_tran _ (cm e (An (sd a, sd b, sd d) g s0 (dd (dd (dd t))))) _ (le_of _ _ (fun m => ?_)) (ClosedStep.cm_le e h0 _ _ (BoxDbl.an_dbl (sd a, sd b, sd d) g s0 hg s0_ab (dd t)))
      have ee : ratO.le (ratR.mul e e) e := ratO.le_trans _ _ _ (GramCorr.mr _ _ _ e1 h0) (R2aAbs.leq ratR ratO _ _ (ratR.one_mul e))
      exact GramCorr.mr _ _ _ ee (nn (dd (dd t) + dd (dd t)) m)
    exact cv p (TrIns.p6 p hp) ⟨le_tran _ _ _ q.1 (le_add _ _ _ _ (le_ref _) w), le_tran _ _ _ q.2 (le_add _ _ _ _ (le_ref _) w)⟩
  -- planes with the side 3
  have tp : ∀ μ, μ < 3 → Dq g (sd a, sd b, sd d, sd t) (sd a, sd b, sd d, sd (dd t)) (μ, 3) e := fun μ hμ =>
    cv (μ, 3) (TimeIns.p_mem μ hμ) (in_plane (sd a, sd b, sd d) g s0 hg s0_ab hL i t ht (0, 0, 0) z0 μ hμ e h0 e1 es lz)
  exact all6 (fun p => Dq g (sd a, sd b, sd d, sd t) (sd a, sd b, sd d, sd (dd t)) p e) (sp _ InsSwap.j01) (sp _ InsSwap.j02) (tp 0 (Nat.succ_pos _)) (sp _ InsSwap.j12)
    (tp 1 (Nat.succ_lt_succ (Nat.succ_pos _))) (tp 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)))) p hp

end

end SixPlane

#print axioms SixPlane.sq_pos
#print axioms SixPlane.root
#print axioms SixPlane.root_pw
#print axioms SixPlane.const
#print axioms SixPlane.in_plane
#print axioms SixPlane.side3
