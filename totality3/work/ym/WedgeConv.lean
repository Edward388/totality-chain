/-
  ym/WedgeConv — T45, CL1-b3 step 4b and CL3, route (1), step 16: log-convexity of the wedge traces and the bound of the change of an insertion.
  z_n is the trace of n steps of the symmetric kernel V, W a symmetric kernel with |W| ≤ V pointwise, I_n = tr (W K_(n−1)).
    ip_two     ∬ Φ_k Φ_k' = 2 (tr (k∘k') tr (h∘h) − tr (k∘h∘h∘k')) for the wedges of k and k' with the same h
    gk_conv    **G(s) = z_s z_t − z_(s+t), t even, is log-convex on the even s**, with no constant
    chain      a nonnegative sequence with g_(i+1)² ≤ g_i g_(i+2) has g_n^(n+1) g_(n+1) ≤ g_0 g_(n+1)^(n+1)
    ins_bd     **for T = 2^(j+2), D = I_T z_T − I_(2T), δ = z_T² − z_(2T) and z_(T/2)² ≤ u z_T:
               D^(T/2) δ² ≤ u z_T^4 δ^(T/2)**
  In words, the change D / z_T² of the insertion is at most u^(2/T) (δ / z_T²)^(1 − 4/T): small when the loss is close to 1, with no
  constant depending on the slice.  Kernel level, at a fixed truncation.  Lean 4 core only, no axioms.
-/
import ym.StepPair
import ym.FluxSpec

namespace WedgeConv

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)
open GramCorr (int_l)
open WedgeLoss (ap3 lnap ip4 Fi fi_val fi_int hf hf_id)
open OpPow (evm ip Dom sqk pw_mul)
open WedgeForm (rot rot_val Ph pv ph_val two)
open StepPair (hf_nn)
open LinkIntegral (pwR)

/-! ## the product of two wedges -/

section
variable (S : Nat) (k k' h : MP) (hk' : Sy S k') (hh : Sy S h)
include hk' hh

theorem inner2 (P : MP) (x : Cf) (hx : x.length = S) (ux : UC x)
    (hP : ∀ p q y : Cf, p.length = S → q.length = S → y.length = S → evC SU2.N P ((p ++ (q ++ y)) ++ x) = ratR.mul (pv k h x p q y) (pv k' h x p q y)) :
    evC SU2.N (iL (S + S + S) P) x = ratR.mul two (ratR.add (ratR.mul (evC SU2.N (cmp S k k') (cat [x, x])) (tr S (cmp S h h)))
      (ratR.neg (evC SU2.N (cmp S (cmp S k h) (cmp S h k')) (cat [x, x])))) := by
  rw [iL_add S (S + S) P, iL_fz]
  refine (int_eq S _ (lin (ratR.mul two (evC SU2.N (cmp S k k') (cat [x, x]))) (ratR.neg two) (pk S 1 0 0 (cmp S h h)) (Fi S (cmp S k h) (cmp S h k') x x)) (fun y hy uy => ?_)).trans ?_
  · rw [fz_val S x y _ hy, iL_fz, ev_lin, pk1 S _ y hy, fi_val S _ _ x x y hx hx hy]
    refine (ip4 S (fz (S + S) (y ++ x) P) (Fi S k k' x x) (Fi S k h x y) (Fi S h k' y x) (Fi S h h y y) (Fi S h h y y) (Fi S h k' y x) (Fi S k h x y) (Fi S k k' x x)
      ratR.one (ratR.neg ratR.one) (ratR.neg ratR.one) ratR.one (fun p q hp hq up uq => ?_)).trans ?_
    · have as : (p ++ q) ++ (y ++ x) = (p ++ (q ++ y)) ++ x := by rw [ap3 p q, ap3 p (q ++ y), ap3 q y]
      rw [fz_val (S + S) (y ++ x) (p ++ q) P (by rw [lnap, hp, hq]), as, hP p q y hp hq hy,
        fi_val S k k' x x p hx hx hp, fi_val S k h x y p hx hy hp, fi_val S h k' y x p hy hx hp, fi_val S h h y y p hy hy hp,
        fi_val S h h y y q hy hy hq, fi_val S h k' y x q hy hx hq, fi_val S k h x y q hx hy hq, fi_val S k k' x x q hx hx hq]
      unfold WedgeLoss.ev pv
      rw [hk' p x hp hx up ux, hk' q x hq hx uq ux, hh p y hp hy up uy, hh q y hq hy uq uy]
      generalize evC SU2.N k (cat [x, p]) = a1
      generalize evC SU2.N k (cat [x, q]) = a2
      generalize evC SU2.N k' (cat [x, p]) = a3
      generalize evC SU2.N k' (cat [x, q]) = a4
      generalize evC SU2.N h (cat [y, p]) = b1
      generalize evC SU2.N h (cat [y, q]) = b2
      lib_ring
    · rw [fi_int, fi_int, fi_int, fi_int]
      unfold WedgeLoss.ev two
      generalize evC SU2.N (cmp S k k') (cat [x, x]) = a1
      generalize evC SU2.N (cmp S h h) (cat [y, y]) = a2
      generalize evC SU2.N (cmp S k h) (cat [x, y]) = a3
      generalize evC SU2.N (cmp S h k') (cat [y, x]) = a4
      lib_ring
  · rw [int_l, fi_int]
    show ratR.add (ratR.mul _ (tr S (cmp S h h))) (ratR.mul _ (evC SU2.N (cmp S (cmp S k h) (cmp S h k')) (cat [x, x]))) = _
    generalize evC SU2.N (cmp S k k') (cat [x, x]) = a1
    generalize evC SU2.N (cmp S (cmp S k h) (cmp S h k')) (cat [x, x]) = a2
    generalize tr S (cmp S h h) = a3
    generalize two = t
    lib_ring

/-- **∬ Φ_k Φ_k'** -/
theorem ip_two : ip S (S + S + S) (Ph S k h) (Ph S k' h) = ratR.mul two (ratR.add (ratR.mul (tr S (cmp S k k')) (tr S (cmp S h h))) (ratR.neg (tr S (cmp S (cmp S k h) (cmp S h k'))))) := by
  unfold ip
  rw [rot S (S + S + S)]
  refine (int_eq S _ (lin (ratR.mul two (tr S (cmp S h h))) (ratR.neg two) (pk S 1 0 0 (cmp S k k')) (pk S 1 0 0 (cmp S (cmp S k h) (cmp S h k')))) (fun x hx ux => ?_)).trans ?_
  · rw [inner2 S k k' h hk' hh _ x hx ux (fun p q y hp hq hy => by
      rw [rot_val S (S + S + S) _ x (p ++ (q ++ y)) hx (by rw [lnap, lnap, hp, hq, hy, Nat.add_assoc]), evm, ph_val S k h x p q y hx hp hq hy, ph_val S k' h x p q y hx hp hq hy]),
      ev_lin, pk1 S _ x hx, pk1 S _ x hx]
    generalize evC SU2.N (cmp S k k') (cat [x, x]) = a1
    generalize evC SU2.N (cmp S (cmp S k h) (cmp S h k')) (cat [x, x]) = a2
    generalize tr S (cmp S h h) = a3
    generalize two = t
    lib_ring
  · rw [int_l]
    show ratR.add (ratR.mul _ (tr S (cmp S k k'))) (ratR.mul _ (tr S (cmp S (cmp S k h) (cmp S h k')))) = _
    generalize tr S (cmp S k k') = a1
    generalize tr S (cmp S (cmp S k h) (cmp S h k')) = a2
    generalize tr S (cmp S h h) = a3
    generalize two = t
    lib_ring

end

/-! ## log-convexity -/

theorem half2 (t : Q) : ratR.mul hf (ratR.mul two t) = t := by
  refine Eq.trans ?_ (hf_id t)
  unfold two
  generalize hf = f
  lib_ring

section
variable (S : Nat) (V : MP)

/-- z_(s+1) z_(2b+2) − z_(s+2b+3) -/
def Gk (b s : Nat) : Q := ratR.add (ratR.mul (tr S (kp S V s)) (tr S (kp S V (b + b + 1)))) (ratR.neg (tr S (kp S V (s + (b + b + 1) + 1))))

variable (hV : Sy S V)
include hV

theorem gk_ip (a c b : Nat) : ip S (S + S + S) (Ph S (kp S V a) (kp S V b)) (Ph S (kp S V c) (kp S V b)) = ratR.mul two (Gk S V b (a + c + 1)) := by
  rw [ip_two S _ _ _ (kp_sym S V hV c) (kp_sym S V hV b)]
  unfold Gk
  have e : VE S (cmp S (cmp S (kp S V a) (kp S V b)) (cmp S (kp S V b) (kp S V c))) (kp S V (a + b + 1 + (b + c + 1) + 1)) := fun x y hx hy ux uy =>
    (cmp_ext S _ _ _ _ (fun x y hx hy ux uy => (kp_add S V b a x y hx hy ux uy).symm) (fun x y hx hy ux uy => (kp_add S V c b x y hx hy ux uy).symm) x y hx hy ux uy).trans
      (kp_add S V (b + c + 1) (a + b + 1) x y hx hy ux uy).symm
  rw [tr_ext S _ _ e, ← tr_ext S _ _ (kp_add S V c a), ← tr_ext S _ _ (kp_add S V b b), show a + b + 1 + (b + c + 1) + 1 = a + c + 1 + (b + b + 1) + 1 by lib_nat]

theorem gk_nn (a b : Nat) : ratO.le ratR.zero (Gk S V b (a + a + 1)) := by
  have q := ratO.mul_nonneg _ _ hf_nn (IntCS.int_sq (S + (S + S + S)) (Ph S (kp S V a) (kp S V b)))
  have e : integN SU2 haarSU2 (S + (S + S + S)) (mpMul (Ph S (kp S V a) (kp S V b)) (Ph S (kp S V a) (kp S V b))) = ratR.mul two (Gk S V b (a + a + 1)) := gk_ip S V hV a a b
  rw [e, half2] at q
  exact q

/-- **log-convexity of the wedge traces** -/
theorem gk_conv (a c b : Nat) : ratO.le (ratR.mul (Gk S V b (a + c + 1)) (Gk S V b (a + c + 1))) (ratR.mul (Gk S V b (a + a + 1)) (Gk S V b (c + c + 1))) := by
  have q : ratO.le (ratR.mul (ip S (S + S + S) (Ph S (kp S V a) (kp S V b)) (Ph S (kp S V c) (kp S V b))) (ip S (S + S + S) (Ph S (kp S V a) (kp S V b)) (Ph S (kp S V c) (kp S V b))))
      (ratR.mul (ip S (S + S + S) (Ph S (kp S V a) (kp S V b)) (Ph S (kp S V a) (kp S V b))) (ip S (S + S + S) (Ph S (kp S V c) (kp S V b)) (Ph S (kp S V c) (kp S V b)))) :=
    IntCS.int_cs (S + (S + S + S)) _ _
  rw [gk_ip S V hV, gk_ip S V hV, gk_ip S V hV] at q
  have r := LimLe.le_mulr _ _ _ (SphPos.sq0 hf) q
  have e : ∀ u v : Q, ratR.mul (ratR.mul hf hf) (ratR.mul (ratR.mul two u) (ratR.mul two v)) = ratR.mul u v := fun u v => by
    refine Eq.trans ?_ ((congrArg (fun t => ratR.mul t (ratR.mul hf (ratR.mul two v))) (half2 u)).trans (congrArg (ratR.mul u) (half2 v)))
    generalize hf = f
    generalize two = t
    lib_ring
  rw [e, e] at r
  exact r

end

/-! ## interpolation -/

theorem p_nn (x : Q) (h : ratO.le ratR.zero x) (n : Nat) : ratO.le ratR.zero (pwR ratR x n) := FluxSpec.pw0 x h n

theorem p_mul (x y : Q) : ∀ n, pwR ratR (ratR.mul x y) n = ratR.mul (pwR ratR x n) (pwR ratR y n)
  | 0 => (ratR.one_mul _).symm
  | n + 1 => by
    show ratR.mul (pwR ratR (ratR.mul x y) n) (ratR.mul x y) = ratR.mul (ratR.mul (pwR ratR x n) x) (ratR.mul (pwR ratR y n) y)
    rw [p_mul x y n]
    generalize pwR ratR x n = a
    generalize pwR ratR y n = b
    lib_ring

theorem p_mono (x y : Q) (hx : ratO.le ratR.zero x) (h : ratO.le x y) : ∀ n, ratO.le (pwR ratR x n) (pwR ratR y n)
  | 0 => ratO.le_refl _
  | n + 1 => ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (p_nn x hx n) h) (GramCorr.mr _ _ _ (p_mono x y hx h n) (ratO.le_trans _ _ _ hx h))

theorem p_canc (y : Q) (hy : ratO.le ratR.zero y) (hn : y ≠ ratR.zero) (A B : Q) : ∀ n, ratO.le (ratR.mul A (pwR ratR y n)) (ratR.mul B (pwR ratR y n)) → ratO.le A B
  | 0, h => by
    have e : ∀ t : Q, ratR.mul t (pwR ratR y 0) = t := fun t => by
      show ratR.mul t ratR.one = t
      lib_ring
    rw [e, e] at h
    exact h
  | n + 1, h => p_canc y hy hn A B n (ratO.pos_cancel _ _ y hy hn (by
      have e : ∀ t : Q, ratR.mul t (pwR ratR y (n + 1)) = ratR.mul (ratR.mul t (pwR ratR y n)) y := fun t => (ratR.mul_assoc t _ y).symm
      rw [e, e] at h
      exact h))

/-- **the interpolation** -/
theorem chain (g : Nat → Q) (h0 : ∀ i, ratO.le ratR.zero (g i)) (hc : ∀ i, ratO.le (ratR.mul (g (i + 1)) (g (i + 1))) (ratR.mul (g i) (g (i + 2)))) :
    ∀ n, ratO.le (ratR.mul (pwR ratR (g n) (n + 1)) (g (n + 1))) (ratR.mul (g 0) (pwR ratR (g (n + 1)) (n + 1)))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul (ratR.mul ratR.one (g 0)) (g 1) = ratR.mul (g 0) (ratR.mul ratR.one (g 1))
      lib_ring)
  | n + 1 => by
    have ih := chain g h0 hc n
    have cv := hc n
    have hx := h0 n
    have hy := h0 (n + 1)
    have hz := h0 (n + 2)
    have hg := h0 0
    show ratO.le (ratR.mul (pwR ratR (g (n + 1)) (n + 2)) (g (n + 2))) (ratR.mul (g 0) (ratR.mul (pwR ratR (g (n + 2)) (n + 1)) (g (n + 2))))
    generalize g n = x at *
    generalize g (n + 1) = y at *
    generalize g (n + 2) = z at *
    generalize g 0 = w at *
    cases HaarGenS.q_dec y with
    | inl e =>
      refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.mul_nonneg _ _ hg (ratO.mul_nonneg _ _ (p_nn z hz (n + 1)) hz))
      rw [e]
      show ratR.mul (ratR.mul (pwR ratR ratR.zero (n + 1)) ratR.zero) z = ratR.zero
      generalize pwR ratR ratR.zero (n + 1) = a
      lib_ring
    | inr hn =>
      have s1 := p_mono _ _ (ratO.mul_nonneg _ _ hy hy) cv (n + 1)
      rw [p_mul, p_mul] at s1
      have s2 := GramCorr.mr _ _ _ s1 hy
      have s3 := GramCorr.mr _ _ _ ih (p_nn z hz (n + 1))
      have s : ratO.le (ratR.mul (pwR ratR y (n + 2)) (pwR ratR y (n + 1))) (ratR.mul (ratR.mul w (pwR ratR z (n + 1))) (pwR ratR y (n + 1))) := by
        show ratO.le (ratR.mul (ratR.mul (pwR ratR y (n + 1)) y) (pwR ratR y (n + 1))) _
        generalize pwR ratR x (n + 1) = a at *
        generalize pwR ratR y (n + 1) = b at *
        generalize pwR ratR z (n + 1) = c at *
        refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ s2 (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ (ratR.mul (ratR.mul a y) c) (by lib_ring)) (ratO.le_trans _ _ _ s3 (R2aAbs.leq ratR ratO _ _ (by lib_ring)))))
      have r := GramCorr.mr _ _ _ (p_canc y hy hn _ _ (n + 1) s) hz
      exact ratO.le_trans _ _ _ r (R2aAbs.leq ratR ratO _ _ (ratR.mul_assoc _ _ _))

/-! ## the numbers of steps -/

/-- 2^j − 1 -/
def Mj : Nat → Nat
  | 0 => 0
  | j + 1 => Mj j + Mj j + 1

theorem pw_R (x : Q) : ∀ j, TimeDecay.pw x j = pwR ratR x (Mj j + 1)
  | 0 => (ratR.one_mul x).symm
  | j + 1 => by
    show ratR.mul (TimeDecay.pw x j) (TimeDecay.pw x j) = pwR ratR x (Mj j + Mj j + 1 + 1)
    rw [pw_R x j, show Mj j + Mj j + 1 + 1 = (Mj j + 1) + (Mj j + 1) by lib_nat]
    exact (FluxSpec.pw_dbl x (Mj j + 1) (Mj j + 1)).symm

/-- the index of the power 2^j -/
def ix : Nat → Nat → Nat
  | n, 0 => n
  | n, j + 1 => ix (n + n + 1) j

theorem ix_s : ∀ (j n : Nat), ix n (j + 1) = ix n j + ix n j + 1
  | 0, _ => rfl
  | j + 1, n => ix_s j (n + n + 1)

theorem ix_1 : ∀ j, ix 1 (j + 1) = (Mj j + Mj j + 1) + (Mj j + Mj j + 1) + 1
  | 0 => rfl
  | j + 1 => by
    rw [ix_s (j + 1) 1, ix_1 j]
    rfl

section
variable (S : Nat) (V : MP)

theorem sqk_ext : ∀ (j : Nat) (A B : MP), VE S A B → VE S (sqk S A j) (sqk S B j)
  | 0, _, _, h => h
  | j + 1, _, _, h => sqk_ext j _ _ (cmp_ext S _ _ _ _ h h)

theorem ve_tr (A B C : MP) (h : VE S A B) (h' : VE S B C) : VE S A C := fun x y hx hy ux uy => (h x y hx hy ux uy).trans (h' x y hx hy ux uy)

theorem sqk_kp : ∀ (j n : Nat), VE S (sqk S (kp S V n) j) (kp S V (ix n j))
  | 0, _ => ve_refl S _
  | j + 1, n => ve_tr S _ _ _ (sqk_ext S j _ _ (fun x y hx hy ux uy => (kp_add S V n n x y hx hy ux uy).symm)) (sqk_kp j (n + n + 1))

variable (W : MP) (hV : Sy S V) (hW : Sy S W) (h : Dom S W V)
include hV hW h

set_option maxHeartbeats 2000000 in
/-- **the change of an insertion under the doubling of the time** -/
theorem ins_bd (j : Nat) (u : Q) (b : Nat) (hb : b = Mj j + Mj j + 1)
    (hu : ratO.le (ratR.mul (tr S (kp S V (Mj j + Mj j + 1))) (tr S (kp S V (Mj j + Mj j + 1)))) (ratR.mul u (tr S (kp S V (b + b + 1))))) :
    ratO.le (ratR.mul (TimeDecay.pw (ratR.add (ratR.mul (tr S (cmp S W (kp S V (b + b)))) (tr S (kp S V (b + b + 1)))) (ratR.neg (tr S (cmp S W (kp S V (b + b + 1 + (b + b + 1))))))) (j + 1))
        (ratR.mul (Gk S V b (b + b + 1)) (Gk S V b (b + b + 1))))
      (ratR.mul (ratR.mul u (ratR.mul (ratR.mul (tr S (kp S V (b + b + 1))) (tr S (kp S V (b + b + 1)))) (ratR.mul (tr S (kp S V (b + b + 1))) (tr S (kp S V (b + b + 1))))))
        (TimeDecay.pw (Gk S V b (b + b + 1)) (j + 1))) := by
  have p := StepPair.ins_pow S V W hV hW h (Mj j + Mj j) b j
  rw [tr_ext S _ _ (ve_tr S _ _ _ (sqk_ext S (j + 1) (cmp S V V) (kp S V 1) (ve_refl S _)) (sqk_kp S V (j + 1) 1)), ix_1 j, ← hb] at p
  rw [show Mj j + Mj j + (Mj j + Mj j) + 1 + 1 = b + b by rw [hb]; lib_nat, show Mj j + Mj j + b + 1 + (b + (Mj j + Mj j) + 1) + 1 + 1 = b + b + 1 + (b + b + 1) by rw [hb]; lib_nat,
    show Mj j + Mj j + b + 1 + (b + (Mj j + Mj j) + 1) + 1 = Mj j + Mj j + (Mj j + Mj j) + 1 + (b + b + 1) + 1 by lib_nat] at p
  have p' : ratO.le _ (ratR.mul (TimeDecay.pw (Gk S V b (Mj j + Mj j + (Mj j + Mj j) + 1)) (j + 1)) (tr S (kp S V (b + b + 1)))) := p
  have c := chain (fun i => Gk S V b (Mj j + i + (Mj j + i) + 1)) (fun i => gk_nn S V hV (Mj j + i) b) (fun i => by
    have q := gk_conv S V hV (Mj j + i) (Mj j + (i + 2)) b
    rw [show Mj j + i + (Mj j + (i + 2)) + 1 = Mj j + (i + 1) + (Mj j + (i + 1)) + 1 by lib_nat] at q
    exact q) (Mj j)
  have eN : Mj j + (Mj j + 1) + (Mj j + (Mj j + 1)) + 1 = b + b + 1 := by rw [hb]; rfl
  change ratO.le (ratR.mul (pwR ratR (Gk S V b (Mj j + Mj j + (Mj j + Mj j) + 1)) (Mj j + 1)) (Gk S V b (Mj j + (Mj j + 1) + (Mj j + (Mj j + 1)) + 1)))
    (ratR.mul (Gk S V b (Mj j + Mj j + 1)) (pwR ratR (Gk S V b (Mj j + (Mj j + 1) + (Mj j + (Mj j + 1)) + 1)) (Mj j + 1))) at c
  rw [eN] at c
  have c' : ratO.le (ratR.mul (TimeDecay.pw (Gk S V b (Mj j + Mj j + (Mj j + Mj j) + 1)) j) (Gk S V b (b + b + 1))) (ratR.mul (Gk S V b (Mj j + Mj j + 1)) (TimeDecay.pw (Gk S V b (b + b + 1)) j)) := by
    rw [pw_R, pw_R]
    exact c
  have z0 : ∀ n, ratO.le ratR.zero (tr S (kp S V (n + n + 1))) := fun n => GramCorr.tr_nn S _ (GramCorr.gr_kp S V hV n)
  have g1 := gk_nn S V hV (Mj j + Mj j) b
  have g2 := gk_nn S V hV b b
  have g0 := gk_nn S V hV (Mj j) b
  have k0 : ratO.le (Gk S V b (Mj j + Mj j + 1)) (ratR.mul (tr S (kp S V (Mj j + Mj j + 1))) (tr S (kp S V (b + b + 1)))) := by
    have n0 := z0 (Mj j + b + 1)
    rw [show Mj j + b + 1 + (Mj j + b + 1) + 1 = Mj j + Mj j + 1 + (b + b + 1) + 1 by lib_nat] at n0
    unfold Gk
    generalize ratR.mul (tr S (kp S V (Mj j + Mj j + 1))) (tr S (kp S V (b + b + 1))) = m
    generalize tr S (kp S V (Mj j + Mj j + 1 + (b + b + 1) + 1)) = n at *
    apply UVRec.of_sub ratR ratO
    exact ratO.le_trans _ _ _ n0 (R2aAbs.leq ratR ratO _ _ (by lib_ring))
  have zT := z0 b
  have a1 := TimeDecay.pw_nn _ g1 j
  have a2 := TimeDecay.pw_nn _ g2 j
  have sq2 : ∀ x y : Q, ratO.le ratR.zero x → ratO.le x y → ratO.le (ratR.mul x x) (ratR.mul y y) := fun x y hx hxy => OpPow.pw_le x y hx hxy 1
  have c2 := sq2 _ _ (ratO.mul_nonneg _ _ a1 g2) c'
  have k2 := sq2 _ _ g0 k0
  have pj : ∀ x : Q, TimeDecay.pw x (j + 1) = ratR.mul (TimeDecay.pw x j) (TimeDecay.pw x j) := fun _ => rfl
  have d1 := GramCorr.mr _ _ _ p' (ratO.mul_nonneg _ _ g2 g2)
  rw [pj (Gk S V b (Mj j + Mj j + (Mj j + Mj j) + 1))] at d1
  rw [pj (Gk S V b (b + b + 1))]
  refine ratO.le_trans _ _ _ d1 ?_
  generalize TimeDecay.pw (Gk S V b (Mj j + Mj j + (Mj j + Mj j) + 1)) j = q1 at *
  generalize TimeDecay.pw (Gk S V b (b + b + 1)) j = q2 at *
  generalize Gk S V b (b + b + 1) = d at *
  generalize Gk S V b (Mj j + Mj j + 1) = e at *
  generalize tr S (kp S V (Mj j + Mj j + 1)) = y at *
  generalize tr S (kp S V (b + b + 1)) = z at *
  have r1 := GramCorr.mr _ _ _ c2 zT
  have r2 := GramCorr.mr _ _ _ (GramCorr.mr _ _ _ k2 (ratO.mul_nonneg _ _ a2 a2)) zT
  have r3 := GramCorr.mr _ _ _ (GramCorr.mr _ _ _ hu (ratO.mul_nonneg _ _ zT (ratO.mul_nonneg _ _ zT zT))) (ratO.mul_nonneg _ _ a2 a2)
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ r1 (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ r2
    (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring)) (ratO.le_trans _ _ _ r3 (R2aAbs.leq ratR ratO _ _ (by lib_ring)))))))

end

end WedgeConv

#print axioms WedgeConv.ip_two
#print axioms WedgeConv.gk_conv
#print axioms WedgeConv.chain
#print axioms WedgeConv.sqk_kp
#print axioms WedgeConv.ins_bd
