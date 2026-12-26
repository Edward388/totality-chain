/-
  ym/InsPow — T45, CL1-b3 step 4b and CL3, route (1), step 18: the bound of ym/WedgeConv in a form that passes to the limit.
    chain2    a nonnegative sequence with g_(i+1)² ≤ g_i g_(i+2) has g_n^(n+1) ≤ g_0 g_(n+1)^n
    ins_bd2   **for T = 2^(j+2), D = I_T z_T − I_(2T) and δ = z_T² − z_(2T): D^(T/2) ≤ z_(T/2)² z_T³ δ^(T/2 − 2)**
  There is no hypothesis on the loss and no division, and both sides are homogeneous of the same degree in the number of steps, so the
  inequality holds for the normalised traces at every order of truncation.  Kernel level.  Lean 4 core only, no axioms.
-/
import ym.WedgeConv

namespace InsPow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open OpPow (Dom sqk)
open LinkIntegral (pwR)
open WedgeConv

/-- **the interpolation without division** -/
theorem chain2 (g : Nat → Q) (h0 : ∀ i, ratO.le ratR.zero (g i)) (hc : ∀ i, ratO.le (ratR.mul (g (i + 1)) (g (i + 1))) (ratR.mul (g i) (g (i + 2)))) :
    ∀ n, ratO.le (pwR ratR (g n) (n + 1)) (ratR.mul (g 0) (pwR ratR (g (n + 1)) n))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul ratR.one (g 0) = ratR.mul (g 0) ratR.one
      lib_ring)
  | n + 1 => by
    have ih := chain2 g h0 hc n
    have cv := hc n
    have hy := h0 (n + 1)
    have hz := h0 (n + 2)
    have hg := h0 0
    show ratO.le (pwR ratR (g (n + 1)) (n + 2)) (ratR.mul (g 0) (pwR ratR (g (n + 2)) (n + 1)))
    generalize g n = x at *
    generalize g (n + 1) = y at *
    generalize g (n + 2) = z at *
    generalize g 0 = w at *
    cases HaarGenS.q_dec y with
    | inl e =>
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.mul_nonneg _ _ hg (p_nn z hz (n + 1)))
      rw [e]
      show ratR.mul (pwR ratR ratR.zero (n + 1)) ratR.zero = ratR.zero
      generalize pwR ratR ratR.zero (n + 1) = a
      lib_ring
    | inr hn =>
      have s1 := p_mono _ _ (ratO.mul_nonneg _ _ hy hy) cv (n + 1)
      rw [p_mul, p_mul] at s1
      have s3 := GramCorr.mr _ _ _ ih (p_nn z hz (n + 1))
      refine p_canc y hy hn _ _ n ?_
      show ratO.le (ratR.mul (ratR.mul (ratR.mul (pwR ratR y n) y) y) (pwR ratR y n)) _
      change ratO.le (ratR.mul (ratR.mul (pwR ratR y n) y) (ratR.mul (pwR ratR y n) y)) _ at s1
      generalize pwR ratR x (n + 1) = a at *
      generalize pwR ratR y n = b at *
      generalize pwR ratR z (n + 1) = c at *
      exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ s1 (ratO.le_trans _ _ _ s3 (R2aAbs.leq ratR ratO _ _ (by lib_ring))))

section
variable (S : Nat) (V W : MP) (hV : Sy S V) (hW : Sy S W) (h : Dom S W V)
include hV hW h

set_option maxHeartbeats 2000000 in
/-- **the change of an insertion, homogeneous form** -/
theorem ins_bd2 (j : Nat) (b : Nat) (hb : b = Mj j + Mj j + 1) :
    ratO.le (TimeDecay.pw (ratR.add (ratR.mul (tr S (cmp S W (kp S V (b + b)))) (tr S (kp S V (b + b + 1)))) (ratR.neg (tr S (cmp S W (kp S V (b + b + 1 + (b + b + 1))))))) (j + 1))
      (ratR.mul (ratR.mul (ratR.mul (tr S (kp S V b)) (tr S (kp S V b))) (ratR.mul (tr S (kp S V (b + b + 1))) (ratR.mul (tr S (kp S V (b + b + 1))) (tr S (kp S V (b + b + 1))))))
        (ratR.mul (pwR ratR (Gk S V b (b + b + 1)) (Mj j)) (pwR ratR (Gk S V b (b + b + 1)) (Mj j)))) := by
  have p := StepPair.ins_pow S V W hV hW h (Mj j + Mj j) b j
  rw [tr_ext S _ _ (ve_tr S _ _ _ (sqk_ext S (j + 1) (cmp S V V) (kp S V 1) (ve_refl S _)) (sqk_kp S V (j + 1) 1)), ix_1 j, ← hb] at p
  rw [show Mj j + Mj j + (Mj j + Mj j) + 1 + 1 = b + b by rw [hb]; lib_nat, show Mj j + Mj j + b + 1 + (b + (Mj j + Mj j) + 1) + 1 + 1 = b + b + 1 + (b + b + 1) by rw [hb]; lib_nat,
    show Mj j + Mj j + b + 1 + (b + (Mj j + Mj j) + 1) + 1 = Mj j + Mj j + (Mj j + Mj j) + 1 + (b + b + 1) + 1 by lib_nat] at p
  have p' : ratO.le _ (ratR.mul (TimeDecay.pw (Gk S V b (Mj j + Mj j + (Mj j + Mj j) + 1)) (j + 1)) (tr S (kp S V (b + b + 1)))) := p
  have c := chain2 (fun i => Gk S V b (Mj j + i + (Mj j + i) + 1)) (fun i => gk_nn S V hV (Mj j + i) b) (fun i => by
    have q := gk_conv S V hV (Mj j + i) (Mj j + (i + 2)) b
    rw [show Mj j + i + (Mj j + (i + 2)) + 1 = Mj j + (i + 1) + (Mj j + (i + 1)) + 1 by lib_nat] at q
    exact q) (Mj j)
  have eN : Mj j + (Mj j + 1) + (Mj j + (Mj j + 1)) + 1 = b + b + 1 := by rw [hb]; rfl
  change ratO.le (pwR ratR (Gk S V b (Mj j + Mj j + (Mj j + Mj j) + 1)) (Mj j + 1))
    (ratR.mul (Gk S V b (Mj j + Mj j + 1)) (pwR ratR (Gk S V b (Mj j + (Mj j + 1) + (Mj j + (Mj j + 1)) + 1)) (Mj j))) at c
  rw [eN, ← pw_R, ← hb] at c
  have z0 : ∀ n, ratO.le ratR.zero (tr S (kp S V (n + n + 1))) := fun n => GramCorr.tr_nn S _ (GramCorr.gr_kp S V hV n)
  have g1 := gk_nn S V hV (Mj j + Mj j) b
  have g2 := gk_nn S V hV b b
  have g0 := gk_nn S V hV (Mj j) b
  rw [← hb] at g0
  have k0 : ratO.le (Gk S V b b) (ratR.mul (tr S (kp S V b)) (tr S (kp S V (b + b + 1)))) := by
    have n0 := z0 (Mj j + b + 1)
    rw [show Mj j + b + 1 + (Mj j + b + 1) + 1 = b + (b + b + 1) + 1 by
      rw [show b + (b + b + 1) + 1 = (Mj j + Mj j + 1) + (b + b + 1) + 1 from congrArg (fun t => t + (b + b + 1) + 1) hb]
      lib_nat] at n0
    unfold Gk
    generalize ratR.mul (tr S (kp S V b)) (tr S (kp S V (b + b + 1))) = m
    generalize tr S (kp S V (b + (b + b + 1) + 1)) = n at *
    apply UVRec.of_sub ratR ratO
    exact ratO.le_trans _ _ _ n0 (R2aAbs.leq ratR ratO _ _ (by lib_ring))
  have zT := z0 b
  have a1 := TimeDecay.pw_nn _ g1 j
  have a2 := p_nn _ g2 (Mj j)
  have sq2 : ∀ x y : Q, ratO.le ratR.zero x → ratO.le x y → ratO.le (ratR.mul x x) (ratR.mul y y) := fun x y hx hxy => OpPow.pw_le x y hx hxy 1
  have c2 := sq2 _ _ a1 c
  have k2 := sq2 _ _ g0 k0
  have pj : ∀ x : Q, TimeDecay.pw x (j + 1) = ratR.mul (TimeDecay.pw x j) (TimeDecay.pw x j) := fun _ => rfl
  rw [pj (Gk S V b (Mj j + Mj j + (Mj j + Mj j) + 1))] at p'
  refine ratO.le_trans _ _ _ p' ?_
  generalize TimeDecay.pw (Gk S V b (Mj j + Mj j + (Mj j + Mj j) + 1)) j = q1 at *
  generalize pwR ratR (Gk S V b (b + b + 1)) (Mj j) = q2 at *
  generalize Gk S V b b = e at *
  generalize tr S (kp S V b) = y at *
  generalize tr S (kp S V (b + b + 1)) = z at *
  have r1 := GramCorr.mr _ _ _ c2 zT
  have r2 := GramCorr.mr _ _ _ (GramCorr.mr _ _ _ k2 (ratO.mul_nonneg _ _ a2 a2)) zT
  exact ratO.le_trans _ _ _ r1 (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ r2 (R2aAbs.leq ratR ratO _ _ (by lib_ring))))

end

end InsPow

#print axioms InsPow.chain2
#print axioms InsPow.ins_bd2
