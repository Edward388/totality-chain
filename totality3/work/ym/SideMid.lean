/-
  ym/SideMid — T45, CL3, boxes with general sides, step 13a: the losses between two doublings.
    le_root    a² ≤ b² in the limit of the truncation and b ≥ 1 give a ≤ b
    an_sub     Z(s + r) ≤ Z(s) Z(r) for even time sides s, r, in every slice
    mid        for two families a, b with b ≤ a² which are log-convex and submultiplicative in the time side:
               if a(T)² ≤ H b(T) and b(T)² ≤ F b(2T), then a(T + k)² ≤ F² H³ b(T + k) for every k ≤ T
    lmid       **if the losses of the box with sides sd a, sd b, sd d, sd t are at most 1 + x and the loss of the time side doubled is at
               most 1 + y, then for every i ≤ t + 1 the three other losses of the box with the time side sd (t + i) are at most
               (1 + y)² (1 + x)³, and the loss of the time side itself does not increase**
  The proof uses no power of fractional order: a(T+k)² a(2T−k)² ≤ (a(T) a(2T))², while b(T+k) b(2T−k) ≥ b(3T) ≥ b(2T)²/b(T), and the ratio
  a²/b is at least 1 at 2T − k.  No constant depends on the volume.  Lean 4 core only, no axioms.
-/
import ym.CorrDec

namespace SideMid

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SliceKer LatKer BoxKer StepAct TrBox LimLe GSeq BoxIter
open TwistBox (St)
open RadMom (ab)
open YMChain (Pos)
open BoxDbl (b2 b2_nn An an_bd an_dbl an_conv)
open ClosedStep (cm sq le_cg cm_le sd hd sd_big hd_big F0 bb Nb nb_sq dbl0)
open SideLim (dd)
open FluxSwap (PF s0 s0_ab pn_0 swA_0 swB_0)
open ExpLoss (Lz o1 o1_nn)
open InPlane (Eb eb_nb le_mulE)
open PairBox (t1 t2)
open CorrBox (cv)
open CorrDec (loss_mono)

/-- **the root** -/
theorem le_root (a b : Sq) (hb : ∀ m, ratO.le ratR.one (b m)) (h : Le (sq a) (sq b)) : Le a b := fun δ hδ => by
  obtain ⟨m, hm⟩ := h δ hδ
  refine ⟨m, fun i => ?_⟩
  have p := hm i
  have q := hb (m + i)
  have b0 := ratO.le_trans _ _ _ one_nn q
  refine CorrAny.of_sq _ _ (LimLe.add_nn _ _ b0 hδ.1) (ratO.le_trans _ _ _ p ?_)
  have u := ratO.mul_nonneg _ _ hδ.1 (UVRec.to_sub ratR ratO _ _ q)
  have v := ratO.mul_nonneg _ _ hδ.1 b0
  have w := SphPos.sq0 δ
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ u (LimLe.add_nn _ _ v w)) (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.add (ratR.mul (ratR.add (b (m + i)) δ) (ratR.add (b (m + i)) δ)) (ratR.neg (ratR.add (ratR.mul (b (m + i)) (b (m + i))) δ))
  generalize b (m + i) = x
  lib_ring

theorem ge2 (x y : Q) (hx : ratO.le ratR.one x) (hy : ratO.le ratR.one y) : ratO.le ratR.one (ratR.mul x y) := by
  have a := ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ hx) (ratO.le_trans _ _ _ one_nn hy)
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (LimLe.add_nn _ _ a (UVRec.to_sub ratR ratO _ _ hy)) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

/-! ## the comparison of two families -/

/-- **the loss between T and 2T** -/
theorem mid (a0 a1 aK aJ b0 b1 b3 bK bJ : Sq) (F H : Q) (hF : ratO.le ratR.zero F) (hH : ratO.le ratR.zero H)
    (ea0 : Nb a0) (ea1 : Nb a1) (eaK : Nb aK) (eaJ : Nb aJ) (eb0 : Nb b0) (eb1 : Nb b1) (ebK : Nb bK) (ebJ : Nb bJ)
    (g1 : ∀ m, ratO.le ratR.one (b1 m)) (gJ : ∀ m, ratO.le ratR.one (bJ m))
    (A1 : Le (fun m => ratR.mul (aK m) (aJ m)) (fun m => ratR.mul (a0 m) (a1 m))) (B1 : Le b3 (fun m => ratR.mul (bK m) (bJ m)))
    (B2 : Le (sq b1) (fun m => ratR.mul (b0 m) (b3 m))) (R : Le bJ (sq aJ)) (A2 : Le a1 (sq a0)) (hf : Le (sq b0) (cm F b1)) (hh : Le (sq a0) (cm H b0)) :
    Le (sq aK) (cm (ratR.mul (ratR.mul F F) (ratR.mul H (ratR.mul H H))) bK) := by
  have mul : ∀ x y : Sq, Nb x → Nb y → Nb (fun m => ratR.mul (x m) (y m)) := fun x y hx hy => ⟨bd_mul _ _ hx.bd hy.bd, fun m => ratO.mul_nonneg _ _ (hx.nn m) (hy.nn m)⟩
  have H2 := ratO.mul_nonneg _ _ hH (ratO.mul_nonneg _ _ hH hH)
  -- aK² bJ ≤ aK² aJ² ≤ a0² a1² ≤ a0⁶ ≤ H³ b0³
  have s1 : Le (fun m => ratR.mul (sq aK m) (bJ m)) (fun m => ratR.mul (sq aK m) (sq aJ m)) := le_mul _ _ _ (nb_sq _ eaK).bd (nb_sq _ eaK).nn R
  have s2 := ClosedStep.sq_le _ _ (mul _ _ eaK eaJ) (mul _ _ ea0 ea1) A1
  have s3 := le_mul _ _ _ (nb_sq _ ea0).bd (nb_sq _ ea0).nn (ClosedStep.sq_le _ _ ea1 (nb_sq _ ea0) A2)
  have p1 := ClosedStep.sq_le _ _ (nb_sq _ ea0) (ClosedStep.nb_cm H hH _ eb0) hh
  have p2 := le_mul _ _ _ (nb_sq _ ea0).bd (nb_sq _ ea0).nn p1
  have p3 := le_mul _ _ _ (nb_sq _ (ClosedStep.nb_cm H hH _ eb0)).bd (nb_sq _ (ClosedStep.nb_cm H hH _ eb0)).nn hh
  have t1' : Le (fun m => ratR.mul (sq aK m) (bJ m)) (cm (ratR.mul H (ratR.mul H H)) (fun m => ratR.mul (b0 m) (sq b0 m))) := by
    refine le_tran _ _ _ s1 (le_tran _ _ _ (le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) s2) (le_tran _ _ _ s3 (le_tran _ _ _ p2 (le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) p3))))
    · show ratR.mul (ratR.mul (aK m) (aJ m)) (ratR.mul (aK m) (aJ m)) = ratR.mul (ratR.mul (aK m) (aK m)) (ratR.mul (aJ m) (aJ m))
      lib_ring
    · show ratR.mul (ratR.mul (a0 m) (a1 m)) (ratR.mul (a0 m) (a1 m)) = ratR.mul (ratR.mul (a0 m) (a0 m)) (ratR.mul (a1 m) (a1 m))
      lib_ring
    · show ratR.mul (ratR.mul (ratR.mul H (b0 m)) (ratR.mul H (b0 m))) (ratR.mul (a0 m) (a0 m)) = ratR.mul (ratR.mul (a0 m) (a0 m)) (ratR.mul (ratR.mul H (b0 m)) (ratR.mul H (b0 m)))
      lib_ring
    · show ratR.mul (ratR.mul (ratR.mul H (b0 m)) (ratR.mul H (b0 m))) (ratR.mul H (b0 m)) = ratR.mul (ratR.mul H (ratR.mul H H)) (ratR.mul (b0 m) (ratR.mul (b0 m) (b0 m)))
      lib_ring
  -- times b1²
  have q1 := le_mul _ _ _ (nb_sq _ eb1).bd (nb_sq _ eb1).nn t1'
  have b03 := mul _ _ eb0 (nb_sq _ eb0)
  have q2 := cm_le _ H2 _ _ (le_mul _ _ _ b03.bd b03.nn B2)
  have b04 := mul _ _ (nb_sq _ eb0) (nb_sq _ eb0)
  have q3 := cm_le _ H2 _ _ (le_mul _ _ _ b04.bd b04.nn B1)
  have q4 := ClosedStep.sq_le _ _ (nb_sq _ eb0) (ClosedStep.nb_cm F hF _ eb1) hf
  have bb' := mul _ _ ebK ebJ
  have q5 := cm_le _ H2 _ _ (le_mul _ _ _ bb'.bd bb'.nn q4)
  have w : ∀ m, ratO.le ratR.one (ratR.mul (sq b1 m) (bJ m)) := fun m => ge2 _ _ (ge2 _ _ (g1 m) (g1 m)) (gJ m)
  refine le_cancel _ _ (fun m => ratR.mul (sq b1 m) (bJ m)) ratR.one one_pos w ?_
  refine le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) (le_tran _ _ _ q1 (le_tran _ _ _ (le_cg _ _ _ _ (fun m => ?_) (fun m => ?_) q2) (le_tran _ _ _ q3 (le_cg _ _ _ _ (fun m => ?_) (fun _ => rfl) q5))))
  · show ratR.mul (ratR.mul (b1 m) (b1 m)) (ratR.mul (ratR.mul (aK m) (aK m)) (bJ m)) = ratR.mul (ratR.mul (ratR.mul (b1 m) (b1 m)) (bJ m)) (ratR.mul (aK m) (aK m))
    lib_ring
  · show ratR.mul (ratR.mul H (ratR.mul H H)) (ratR.mul (ratR.mul (bK m) (bJ m)) (ratR.mul (ratR.mul F (b1 m)) (ratR.mul F (b1 m)))) =
      ratR.mul (ratR.mul (ratR.mul (b1 m) (b1 m)) (bJ m)) (ratR.mul (ratR.mul (ratR.mul F F) (ratR.mul H (ratR.mul H H))) (bK m))
    lib_ring
  · show ratR.mul (ratR.mul H (ratR.mul H H)) (ratR.mul (ratR.mul (b0 m) (ratR.mul (b0 m) (b0 m))) (ratR.mul (b1 m) (b1 m))) =
      ratR.mul (ratR.mul (b1 m) (b1 m)) (ratR.mul (ratR.mul H (ratR.mul H H)) (ratR.mul (b0 m) (ratR.mul (b0 m) (b0 m))))
    lib_ring
  · show ratR.mul (ratR.mul H (ratR.mul H H)) (ratR.mul (ratR.mul (b0 m) (ratR.mul (b0 m) (b0 m))) (ratR.mul (b0 m) (b3 m))) =
      ratR.mul (ratR.mul H (ratR.mul H H)) (ratR.mul (ratR.mul (ratR.mul (b0 m) (b0 m)) (ratR.mul (b0 m) (b0 m))) (b3 m))
    lib_ring
  · show ratR.mul (ratR.mul H (ratR.mul H H)) (ratR.mul (ratR.mul (bK m) (bJ m)) (ratR.mul (ratR.mul (b0 m) (b0 m)) (ratR.mul (b0 m) (b0 m)))) =
      ratR.mul (ratR.mul H (ratR.mul H H)) (ratR.mul (ratR.mul (ratR.mul (b0 m) (b0 m)) (ratR.mul (b0 m) (b0 m))) (ratR.mul (bK m) (bJ m)))
    lib_ring

/-! ## the slices -/

section
variable (L : Tr) (g : Q) (hg : ratO.le ratR.zero g) (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2)
include hg hL

theorem an_nb (n : Nat) : Nb (An L g s0 (n + 1)) := ⟨an_bd L g s0 hg s0_ab _, fun q => ratO.le_trans _ _ _ one_nn (SideLim.an_ge L g s0 hL n q)⟩

/-- **submultiplicative** -/
theorem an_sub (p q : Nat) : Le (An L g s0 (t1 (p + q + 1))) (fun m => ratR.mul (An L g s0 (t1 p) m) (An L g s0 (t1 q) m)) := by
  have gp := fun n m => SideLim.an_ge L g s0 hL n m
  refine le_root _ _ (fun m => ge2 _ _ (gp _ m) (gp _ m)) ?_
  have c := an_conv L g s0 hg s0_ab (t1 p) (t1 q)
  have e : An L g s0 (t1 p + t1 q + 1) = An L g s0 (t1 (p + q + 1)) := congrArg (An L g s0) (show p + p + 1 + (q + q + 1) + 1 = p + q + 1 + (p + q + 1) + 1 by lib_nat)
  rw [e] at c
  have d1 := an_dbl L g s0 hg s0_ab p
  have d2 := an_dbl L g s0 hg s0_ab q
  have np := an_nb L g hg hL (p + p)
  have nq := an_nb L g hg hL (t1 q + t1 q)
  have r1 := le_mul _ _ _ nq.bd nq.nn d1
  have r2 := le_mul _ _ _ (nb_sq _ np).bd (nb_sq _ np).nn d2
  refine le_tran _ _ _ c (le_tran _ _ _ (le_cg _ _ _ _ (fun m => ratR.mul_comm _ _) (fun m => ratR.mul_comm _ _) r1) (le_cg _ _ _ _ (fun _ => rfl) (fun m => ?_) r2))
  show ratR.mul (ratR.mul (An L g s0 (t1 p) m) (An L g s0 (t1 p) m)) (ratR.mul (An L g s0 (t1 q) m) (An L g s0 (t1 q) m)) =
    ratR.mul (ratR.mul (An L g s0 (t1 p) m) (An L g s0 (t1 q) m)) (ratR.mul (An L g s0 (t1 p) m) (An L g s0 (t1 q) m))
  lib_ring

end

/-- the loss of a side of the slice when the time side goes from T to T + k -/
theorem mid_an (L M : Tr) (g : Q) (hg : ratO.le ratR.zero g) (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2) (hM : 1 < M.1 ∧ 1 < M.2.1 ∧ 1 < M.2.2)
    (R : ∀ n, Le (An M g s0 (t1 n)) (sq (An L g s0 (t1 n)))) (p k k' : Nat) (hk : k + k' = p + 1) (F H : Q) (hF : ratO.le ratR.zero F) (hH : ratO.le ratR.zero H)
    (hf : Le (sq (An M g s0 (t1 p))) (cm F (An M g s0 (t2 p)))) (hh : Le (sq (An L g s0 (t1 p))) (cm H (An M g s0 (t1 p)))) :
    Le (sq (An L g s0 (t1 (p + k)))) (cm (ratR.mul (ratR.mul F F) (ratR.mul H (ratR.mul H H))) (An M g s0 (t1 (p + k)))) := by
  have nL := fun n => an_nb L g hg hL (n + n)
  have nM := fun n => an_nb M g hg hM (n + n)
  have gM := fun n m => SideLim.an_ge M g s0 hM (n + n) m
  have A1 := cv L g s0 hg s0_ab p k' k
  have B2 := cv M g s0 hg s0_ab p (p + 1) (p + 1)
  have B1 := an_sub M g hg hM (p + k) (p + k')
  have e1 : p + k' + k = p + p + 1 := by
    rw [Nat.add_assoc, Nat.add_comm k' k, hk]
    lib_nat
  have e2 : p + k + (p + k') + 1 = p + (p + 1) + (p + 1) := by
    rw [show p + k + (p + k') + 1 = p + p + 1 + (k + k') by lib_nat, hk]
    lib_nat
  rw [e1] at A1
  rw [e2] at B1
  exact mid (An L g s0 (t1 p)) (An L g s0 (t2 p)) (An L g s0 (t1 (p + k))) (An L g s0 (t1 (p + k'))) (An M g s0 (t1 p)) (An M g s0 (t2 p)) (An M g s0 (t1 (p + (p + 1) + (p + 1))))
    (An M g s0 (t1 (p + k))) (An M g s0 (t1 (p + k'))) F H hF hH (nL _) (nL _) (nL _) (nL _) (nM _) (nM _) (nM _) (nM _) (gM _) (gM _) A1 B1 B2 (R _) (an_dbl L g s0 hg s0_ab p) hf hh

/-! ## the box -/

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

/-- the doubling of the side 2 -/
theorem dbl2 (a b n t : Nat) : Le (PF (a, b, dd (dd n) + 1, t) F0 (b2 g)) (sq (PF (a, b, dd n + 1, t) F0 (b2 g))) :=
  le_cg _ _ _ _ (fun m => (swA_0 (a, b, dd (dd n) + 1, t) _ m).symm) (fun m => congrArg (fun x => ratR.mul x x) (swA_0 (a, b, dd n + 1, t) _ m).symm) (dbl0 g hg (b, a, t) n)

/-- the doubling of the side 1 -/
theorem dbl1 (a n d t : Nat) : Le (PF (a, dd (dd n) + 1, d, t) F0 (b2 g)) (sq (PF (a, dd n + 1, d, t) F0 (b2 g))) :=
  le_cg _ _ _ _ (fun m => (swB_0 (a, dd (dd n) + 1, d, t) _ m).symm) (fun m => congrArg (fun x => ratR.mul x x) (swB_0 (a, dd n + 1, d, t) _ m).symm) (dbl0 g hg (d, t, a) n)

/-- the doubling of the side 0 -/
theorem dblo (n b d t : Nat) : Le (PF (dd (dd n) + 1, b, d, t) F0 (b2 g)) (sq (PF (dd n + 1, b, d, t) F0 (b2 g))) :=
  le_cg _ _ _ _ (fun m => (swA_0 (dd (dd n) + 1, b, d, t) _ m).symm) (fun m => congrArg (fun x => ratR.mul x x) (swA_0 (dd n + 1, b, d, t) _ m).symm) (dbl1 g hg b n t d)

/-- the factor -/
abbrev fc (x y : Q) : Q := ratR.mul (ratR.mul (o1 y) (o1 y)) (ratR.mul (o1 x) (ratR.mul (o1 x) (o1 x)))

/-- **the losses between two doublings of the side 3** -/
theorem lmid (a b d t : Nat) (x0 x1 x2 x3 y x0' x1' x2' : Q) (h : Lz g (a, b, d, t) x0 x1 x2 x3) (hy : Le (sq (PF (bb (a, b, d, t)) F0 (b2 g))) (cm (o1 y) (PF (bb (a, b, d, dd t)) F0 (b2 g))))
    (p0 : ratO.le ratR.zero x0) (p1 : ratO.le ratR.zero x1) (p2 : ratO.le ratR.zero x2) (p3 : ratO.le ratR.zero x3) (py : ratO.le ratR.zero y)
    (e0 : ratO.le (fc x0 y) (o1 x0')) (e1 : ratO.le (fc x1 y) (o1 x1')) (e2 : ratO.le (fc x2 y) (o1 x2')) (i : Nat) (hi : i ≤ t + 1) : Lz g (a, b, d, t + i) x0' x1' x2' x3 := by
  have pn : ∀ (L : Tr) n m, An L g s0 n m = PF (L.1, L.2.1, L.2.2, n + 1) F0 (b2 g) m := fun L n m => pn_0 m L n g
  obtain ⟨j, hj⟩ := LibNatSub.le_ex hi
  have hM : 1 < sd a ∧ 1 < sd b ∧ 1 < sd d := ⟨sd_big _, sd_big _, sd_big _⟩
  have ix : t1 (dd t + (i + i)) = dd (dd (t + i)) := by
    show t + t + 1 + (i + i) + (t + t + 1 + (i + i)) + 1 = t + i + (t + i) + 1 + (t + i + (t + i) + 1) + 1
    lib_nat
  have hk : i + i + (j + j) = dd t + 1 := by
    rw [show i + i + (j + j) = (i + j) + (i + j) by lib_nat, ← hj]
    show t + 1 + (t + 1) = t + t + 1 + 1
    lib_nat
  have hf : Le (sq (An (sd a, sd b, sd d) g s0 (t1 (dd t)))) (cm (o1 y) (An (sd a, sd b, sd d) g s0 (t2 (dd t)))) :=
    le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn (sd a, sd b, sd d) (t1 (dd t)) m).symm) (fun m => congrArg (ratR.mul (o1 y)) (pn (sd a, sd b, sd d) (t2 (dd t)) m).symm) hy
  have B : ∀ x x', ratO.le (fc x y) (o1 x') → Le (cm (fc x y) (PF (bb (a, b, d, t + i)) F0 (b2 g))) (cm (o1 x') (PF (bb (a, b, d, t + i)) F0 (b2 g))) := fun x x' hx =>
    ClosedStep.cm_mono _ _ hx _ (ClosedStep.pf_nb _ ⟨sd_big _, sd_big _, sd_big _, sd_big _⟩ F0 (b2 g) (b2_nn g hg))
  have one : ∀ (L : Tr) (hL : 1 < L.1 ∧ 1 < L.2.1 ∧ 1 < L.2.2) (R : ∀ n, Le (An (sd a, sd b, sd d) g s0 (t1 n)) (sq (An L g s0 (t1 n)))) (x x' : Q), ratO.le ratR.zero x → ratO.le (fc x y) (o1 x') →
      Le (sq (PF (L.1, L.2.1, L.2.2, sd t) F0 (b2 g))) (cm (o1 x) (PF (bb (a, b, d, t)) F0 (b2 g))) →
      Le (sq (PF (L.1, L.2.1, L.2.2, sd (t + i)) F0 (b2 g))) (cm (o1 x') (PF (bb (a, b, d, t + i)) F0 (b2 g))) := fun L hL R x x' px ex hx => by
    have q := mid_an L (sd a, sd b, sd d) g hg hL hM R (dd t) (i + i) (j + j) hk (o1 y) (o1 x) (o1_nn y py) (o1_nn x px) hf
      (le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn L (t1 (dd t)) m).symm) (fun m => congrArg (ratR.mul (o1 x)) (pn (sd a, sd b, sd d) (t1 (dd t)) m).symm) hx)
    rw [ix] at q
    exact le_tran _ _ _ (le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn L (dd (dd (t + i))) m)) (fun m => congrArg (ratR.mul (fc x y)) (pn (sd a, sd b, sd d) (dd (dd (t + i))) m)) q) (B x x' ex)
  have pr : ∀ (L : Tr) n, Le (PF (sd a, sd b, sd d, t1 n + 1) F0 (b2 g)) (sq (PF (L.1, L.2.1, L.2.2, t1 n + 1) F0 (b2 g))) → Le (An (sd a, sd b, sd d) g s0 (t1 n)) (sq (An L g s0 (t1 n))) := fun L n q =>
    le_cg _ _ _ _ (fun m => (pn (sd a, sd b, sd d) (t1 n) m).symm) (fun m => congrArg (fun x => ratR.mul x x) (pn L (t1 n) m).symm) q
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact one (hd a, sd b, sd d) ⟨hd_big a, sd_big b, sd_big d⟩ (fun n => pr (hd a, sd b, sd d) n (dblo g hg a (sd b) (sd d) (t1 n + 1))) x0 x0' p0 e0 h.l0
  · exact one (sd a, hd b, sd d) ⟨sd_big a, hd_big b, sd_big d⟩ (fun n => pr (sd a, hd b, sd d) n (dbl1 g hg (sd a) b (sd d) (t1 n + 1))) x1 x1' p1 e1 h.l1
  · exact one (sd a, sd b, hd d) ⟨sd_big a, sd_big b, hd_big d⟩ (fun n => pr (sd a, sd b, hd d) n (dbl2 g hg (sd a) (sd b) d (t1 n + 1))) x2 x2' p2 e2 h.l2
  · have q := loss_mono (sd a, sd b, sd d) g s0 hg s0_ab hM t i (o1 x3) (o1_nn x3 p3)
      (le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn (sd a, sd b, sd d) (t1 t) m).symm) (fun m => congrArg (ratR.mul (o1 x3)) (pn (sd a, sd b, sd d) (t2 t) m).symm) h.l3)
    exact le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn (sd a, sd b, sd d) (t1 (t + i)) m)) (fun m => congrArg (ratR.mul (o1 x3)) (pn (sd a, sd b, sd d) (t2 (t + i)) m)) q

end

end SideMid

#print axioms SideMid.le_root
#print axioms SideMid.mid
#print axioms SideMid.an_sub
#print axioms SideMid.mid_an
#print axioms SideMid.lmid
