/-
  ym/LinkRat — T45, CL1-b3 (Band0, region of BandP, step 47m-15ej): **the ratio of the one-link sums**.
  With k = K², h = 1/(K s), s = r + 2, W = w s and 3 W points on every axis:
    find     the point of the grid next to the peak
    lowS     **the sum of one variable from below by L = 2 H(W) − 2**, when the peak is in the middle third of the grid
    one      so (w r) 2 H₁ ≤ ((w (1 + ε) + 48) s) L
    link     **the sum of any link is at most a fixed number times the sum of a link near 1**
  The numbers are not chosen here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.OneRat
import ym.LinkNear

namespace LinkRat

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 qn)
open WedgeLoss (hf)
open BmpMean (hf0)
open LinkIntegral (pwR)
open SU2Char (cN)
open PeakSum (pt Su H H_mo)
open LinkSum (P P_0 P_e P_f Sm M3 m3_0)
open LinkNear (mn an sb n6 n30)
open CellSum (cg c_un c_d)
open GridIt (mm)

theorem pt_h (h x : Q) (n : Nat) : ratR.add (pt h x n) h = pt h x (n + 1) := by
  show ratR.add (ratR.add x (ratR.mul (cN ratR n) h)) h = ratR.add x (ratR.mul (ratR.add ratR.one (cN ratR n)) h)
  generalize cN ratR n = c
  lib_ring

/-- **the point next to the peak** -/
theorem find (h x : Q) (a : Nat) (k : ratO.le (pt h x a) ratR.zero) : ∀ b : Nat, ratO.le ratR.zero (pt h x (a + b + 1)) → ∃ n, a ≤ n ∧ n ≤ a + b ∧ ratO.le (pt h x n) ratR.zero ∧ ratO.le ratR.zero (ratR.add (pt h x n) h)
  | 0, l => ⟨a, Nat.le_refl a, Nat.le_refl a, k, by
      rw [pt_h]
      exact l⟩
  | b + 1, l => by
    cases ratO.le_total (pt h x (a + b + 1)) ratR.zero with
    | inl q => exact ⟨a + b + 1, Nat.le_succ_of_le (Nat.le_add_right a b), Nat.le_refl _, q, by
        rw [pt_h]
        exact l⟩
    | inr q =>
      obtain ⟨n, n1, n2, n3, n4⟩ := find h x a k b q
      exact ⟨n, n1, Nat.le_succ_of_le n2, n3, n4⟩

/-- the function is at most 1 -/
theorem p1 (κ : Q) (κ0 : ratO.le ratR.zero κ) (k : Nat) (t : Q) : ratO.le (P κ k t) ratR.one := by
  have q := PeakTwo.small κ t κ0 k
  have m := mn (P_0 κ k κ0 t) (mn (PeakSum.cn k) (mn κ0 (SphPos.sq0 t)))
  generalize P κ k t = p at q m ⊢
  refine of_cert ratR ratO _ _ _ (an (sb q) m) ?_
  generalize cN ratR k = c
  lib_ring

/-- the number L -/
def Lw (κ : Q) (k : Nat) (h : Q) (W : Nat) : Q := ratR.add (ratR.add (H (P κ k) h W) (H (P κ k) h W)) (ratR.neg (ratR.add ratR.one ratR.one))

theorem h_mo (κ : Q) (κ0 : ratO.le ratR.zero κ) (k : Nat) (h : Q) (a b : Nat) (q : a ≤ b) : ratO.le (H (P κ k) h a) (H (P κ k) h b) := by
  obtain ⟨d, e⟩ := BasePlain.le_ex a b q
  rw [e]
  exact H_mo (P κ k) h (P_0 κ k κ0) a d

/-- **the sum of one variable from below** -/
theorem lowS (κ : Q) (κ0 : ratO.le ratR.zero κ) (k : Nat) (h : Q) (h0 : ratO.le ratR.zero h) (x : Q) : ∀ (W : Nat), 1 ≤ W → ratO.le (pt h x W) ratR.zero → ratO.le ratR.zero (pt h x (W + W)) → ratO.le (Lw κ k h W) (Su (P κ k) h x (W + W + W))
  | 0, q, _, _ => absurd q (Nat.not_succ_le_zero 0)
  | V + 1, _, a, b => by
    obtain ⟨n, n1, n2, n3, n4⟩ := find h x (V + 1) a V b
    obtain ⟨d, hd⟩ := BasePlain.le_ex (n + 1) (V + 1 + (V + 1)) (Nat.succ_le_succ n2)
    have t := PeakSum.lower (P κ k) h h0 (P_e κ k) (P_f κ k κ0) x n (d + (V + 1)) n3 n4
    have e : V + 1 + (V + 1) + (V + 1) = n + 1 + (d + (V + 1)) := by
      rw [hd]
      exact Nat.add_assoc _ _ _
    rw [e]
    have a1 := h_mo κ κ0 k h (V + 1) (n + 1 + 1) (Nat.le_succ_of_le (Nat.le_succ_of_le n1))
    have a2 := h_mo κ κ0 k h (V + 1) (d + (V + 1) + 1) (Nat.le_succ_of_le (Nat.le_add_left _ _))
    have q := sb (p1 κ κ0 k (ratR.mul ratR.zero h))
    unfold Lw
    generalize H (P κ k) h (V + 1) = y0 at a1 a2 ⊢
    generalize H (P κ k) h (n + 1 + 1) = y1 at a1 t
    generalize H (P κ k) h (d + (V + 1) + 1) = y2 at a2 t
    generalize Su (P κ k) h x (n + 1 + (d + (V + 1))) = y3 at t ⊢
    generalize P κ k (ratR.mul ratR.zero h) = y4 at t q
    refine of_cert ratR ratO _ _ _ (an (an (sb t) (an (sb a1) (sb a2))) (an q q)) ?_
    lib_ring

section
variable (K r : Nat) (h : Q) (h0 : ratO.le ratR.zero h) (hh : ratR.mul (ratR.mul (cN ratR K) (cN ratR (r + 2))) h = ratR.one)

/-- the two factors -/
def Af (w r : Nat) : Q := ratR.mul (cN ratR w) (cN ratR r)
def Bf (w r : Nat) (ε : Q) : Q := ratR.mul (ratR.add (ratR.mul (cN ratR w) (ratR.add ratR.one ε)) (cN ratR 48)) (cN ratR (r + 2))

theorem af_0 (w r : Nat) : ratO.le ratR.zero (Af w r) := mn (PeakSum.cn w) (PeakSum.cn r)
theorem bg_0 (w : Nat) (ε : Q) (ε0 : ratO.le ratR.zero ε) : ratO.le ratR.zero (ratR.add (ratR.mul (cN ratR w) (ratR.add ratR.one ε)) (cN ratR 48)) := an (mn (PeakSum.cn w) (an RootLow.o1 ε0)) (PeakSum.cn 48)
theorem bf_0 (w r : Nat) (ε : Q) (ε0 : ratO.le ratR.zero ε) : ratO.le ratR.zero (Bf w r ε) := mn (bg_0 w ε ε0) (PeakSum.cn (r + 2))

theorem c4 : cN ratR 4 = ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one) := by
  show ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) = _
  lib_ring
theorem c2 (r : Nat) : cN ratR (r + 2) = ratR.add (ratR.add ratR.one ratR.one) (cN ratR r) := by
  show ratR.add ratR.one (ratR.add ratR.one (cN ratR r)) = _
  generalize cN ratR r = x
  lib_ring

set_option maxRecDepth 100000 in
include h0 hh in
/-- L is not negative -/
theorem lw_0 (κ : Q) (κ0 : ratO.le ratR.zero κ) (κ1 : ratO.le (ratR.add κ κ) ratR.one) (K1 : 1 ≤ K) (w : Nat) (w1 : 1 ≤ w) : ratO.le ratR.zero (Lw κ (K * K) h (w * (r + 2))) := by
  have l := OneRat.low K (r + 2) h h0 hh κ κ0 κ1 K1 w w1
  rw [c4, c2 r] at l
  have q0 := mn hf0 hf0
  have c0 := PeakSum.cn r
  unfold Lw
  generalize H (P κ (K * K)) h (w * (r + 2)) = y at l ⊢
  generalize cN ratR r = c at l c0
  refine ratO.le_trans _ _ _ (mn q0 (an (an (sb l) (sb l)) (an (an c0 c0) (an c0 c0)))) (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul hf hf)) (ratR.add (ratR.add y y) (ratR.neg (ratR.add ratR.one ratR.one)))) ?_ ?_
  · generalize hf = z
    lib_ring
  · have e := LinkPeak.q4 ratR.one
    have e' : ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul hf hf) = ratR.one := Eq.trans (by
      generalize hf = z
      lib_ring) e
    rw [e', ratR.one_mul]

include h0 hh in
/-- **one variable** -/
theorem one (κ1 κ2 ε T : Q) (κ0 : ratO.le ratR.zero κ1) (κ8 : ratO.le ratR.one (ratR.mul (cN ratR 8) κ1)) (κ12 : ratO.le κ1 κ2) (κ21 : ratO.le (ratR.add κ2 κ2) ratR.one) (K1 : 1 ≤ K) (w : Nat) (w1 : 1 ≤ w) (ε0 : ratO.le ratR.zero ε)
    (hT : ∀ a, a < w * (r + 2) → ratO.le (ratR.mul (ratR.mul (cN ratR a) h) (ratR.mul (cN ratR a) h)) T) (hε : ratO.le (pwR ratR (ratR.add ratR.one (ratR.mul (ratR.add κ2 (ratR.neg κ1)) T)) (K * K)) (ratR.add ratR.one ε)) :
    ratO.le (ratR.mul (Af w r) (ratR.add (H (P κ1 (K * K)) h (w * (r + 2) + w * (r + 2) + w * (r + 2))) (H (P κ1 (K * K)) h (w * (r + 2) + w * (r + 2) + w * (r + 2))))) (ratR.mul (Bf w r ε) (Lw κ2 (K * K) h (w * (r + 2)))) := by
  have k0 := ratO.le_trans _ _ _ κ0 κ12
  have a := OneRat.ratio K (r + 2) h h0 hh κ1 κ2 ε T κ0 κ8 κ12 κ21 K1 w (w * (r + 2) + w * (r + 2)) w1 (Nat.le_trans (Nat.le_add_right _ (w * (r + 2))) (Nat.le_of_eq (by
    generalize w * (r + 2) = W
    lib_nat))) hT hε
  rw [← Nat.add_assoc] at a
  have l := OneRat.low K (r + 2) h h0 hh κ2 k0 κ21 K1 w w1
  have b0 := bg_0 w ε ε0
  have c0 := PeakSum.cn r
  unfold Af Bf Lw
  rw [c4] at l
  rw [c2 r] at l ⊢
  generalize H (P κ1 (K * K)) h (w * (r + 2) + w * (r + 2) + w * (r + 2)) = y1 at a ⊢
  generalize H (P κ2 (K * K)) h (w * (r + 2)) = y2 at a l ⊢
  generalize ratR.add (ratR.mul (cN ratR w) (ratR.add ratR.one ε)) (cN ratR 48) = b at a b0 ⊢
  generalize cN ratR w = x at a ⊢
  generalize cN ratR r = c at l c0 ⊢
  refine of_cert ratR ratO _ _ _ (an (mn (an c0 c0) (sb a)) (mn b0 (sb l))) ?_
  lib_ring
end

/-- the product of the three variables -/
theorem chain (A B M N U L S S' : Q) (A0 : ratO.le ratR.zero A) (B0 : ratO.le ratR.zero B) (M0 : ratO.le ratR.zero M) (U0 : ratO.le ratR.zero U) (L0 : ratO.le ratR.zero L)
    (hS : ratO.le S (ratR.mul M (ratR.mul (ratR.mul U U) U))) (hU : ratO.le (ratR.mul A U) (ratR.mul B L)) (hL : ratO.le (ratR.mul (ratR.mul L L) L) (ratR.mul N S')) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul A A) A) S) (ratR.mul (ratR.mul (ratR.mul M (ratR.mul (ratR.mul B B) B)) N) S') := by
  have a0 := mn A0 U0
  have b0 := mn B0 L0
  have q := mm _ _ _ _ (mn a0 a0) b0 (mm _ _ _ _ a0 b0 hU hU) hU
  have t := an (an (mn (mn (mn A0 A0) A0) (sb hS)) (mn M0 (sb q))) (mn (mn M0 (mn (mn B0 B0) B0)) (sb hL))
  refine of_cert ratR ratO _ _ _ t ?_
  lib_ring

set_option maxRecDepth 100000 in
/-- the numbers κ₁ = 1/(4 (1 + θ)) and κ₂ = (1 + θ)/4 -/
theorem kap (κ θ : Q) (θ0 : ratO.le ratR.zero θ) (θ1 : ratO.le θ ratR.one) (κ0 : ratO.le ratR.zero κ) (hκ : ratR.mul κ (ratR.add ratR.one θ) = ratR.mul hf hf) :
    ratO.le ratR.one (ratR.mul (cN ratR 8) κ) ∧ ratO.le κ (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) ∧ ratO.le (ratR.add (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf))) ratR.one := by
  have q0 := mn hf0 hf0
  have e4 := LinkPeak.q4 ratR.one
  have q4 : ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul hf hf) = ratR.one := Eq.trans (by
    generalize hf = z
    lib_ring) e4
  have c8 : cN ratR 8 = ratR.add (cN ratR 4) (cN ratR 4) := SU2Char.cN_add ratR 4 4
  have d := sb θ1
  refine ⟨?_, ?_, ?_⟩
  · rw [c8, c4]
    refine of_cert ratR ratO _ _ _ (mn (an (an (mn κ0 d) (mn κ0 d)) (an (mn κ0 d) (mn κ0 d))) RootLow.o1) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one))) κ) (ratR.neg (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul κ (ratR.add ratR.one θ))))) (by rw [hκ, q4]) ?_
    lib_ring
  · rw [← hκ]
    refine of_cert ratR ratO _ _ _ (mn κ0 (an (an θ0 θ0) (mn θ0 θ0))) ?_
    lib_ring
  · generalize ratR.mul hf hf = q at q0 q4 ⊢
    refine of_cert ratR ratO _ _ _ (an (mn q0 d) (mn q0 d)) ?_
    refine Eq.trans (b := ratR.add (ratR.mul (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) q) (ratR.neg (ratR.add (ratR.mul (ratR.add ratR.one θ) q) (ratR.mul (ratR.add ratR.one θ) q)))) (by rw [q4]) ?_
    lib_ring

/-- the peak of the coordinate x is in the middle third of the grid -/
def Mid (h e x : Q) (W : Nat) : Prop := ratO.le (pt h (ratR.add e (ratR.neg x)) W) ratR.zero ∧ ratO.le ratR.zero (pt h (ratR.add e (ratR.neg x)) (W + W))

/-- the factor of the ratio -/
def Rf (w r k : Nat) (ε i τ : Q) : Q :=
  ratR.mul (ratR.mul (pwR ratR (M3 i (ratR.mul τ (ratR.mul τ τ))) k) (ratR.mul (ratR.mul (Bf w r ε) (Bf w r ε)) (Bf w r ε))) (pwR ratR (ratR.mul (M3 i (ratR.mul τ (ratR.mul τ τ))) (ratR.add ratR.one (ratR.mul n30 (ratR.mul τ τ)))) k)

/-- **the ratio of the sums of two links** -/
theorem link (K r w : Nat) (h e θ i κ ε T τ : Q) (h0 : ratO.le ratR.zero h) (hh : ratR.mul (ratR.mul (cN ratR K) (cN ratR (r + 2))) h = ratR.one) (K1 : 1 ≤ K) (w1 : 1 ≤ w)
    (θ0 : ratO.le ratR.zero θ) (θ1 : ratO.le θ ratR.one) (i0 : ratO.le ratR.zero i) (hi : ratR.mul θ i = ratR.one) (κ0 : ratO.le ratR.zero κ) (hκ : ratR.mul κ (ratR.add ratR.one θ) = ratR.mul hf hf) (ε0 : ratO.le ratR.zero ε)
    (hT : ∀ a, a < w * (r + 2) → ratO.le (ratR.mul (ratR.mul (cN ratR a) h) (ratR.mul (cN ratR a) h)) T)
    (hε : ratO.le (pwR ratR (ratR.add ratR.one (ratR.mul (ratR.add (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.neg κ)) T)) (K * K)) (ratR.add ratR.one ε))
    (hτ : ∀ x, x < w * (r + 2) + w * (r + 2) + w * (r + 2) → ratO.le (ratR.mul (pt h e x) (pt h e x)) τ) (h6 : ratO.le (ratR.mul n6 τ) ratR.one)
    (u v : H4 Q) (hu : qn ratR u = ratR.one) (hv : qn ratR v = ratR.one) (v0 : ratO.le ratR.zero v.w)
    (v1 : ratO.le (ratR.mul v.v.x v.v.x) τ) (v2 : ratO.le (ratR.mul v.v.y v.v.y) τ) (v3 : ratO.le (ratR.mul v.v.z v.v.z) τ)
    (m1 : Mid h e v.v.x (w * (r + 2))) (m2 : Mid h e v.v.y (w * (r + 2))) (m3 : Mid h e v.v.z (w * (r + 2))) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul (Af w r) (Af w r)) (Af w r)) (Sm (cg h e) (w * (r + 2) + w * (r + 2) + w * (r + 2)) u (K * K)))
      (ratR.mul (Rf w r (K * K) ε i τ) (Sm (cg h e) (w * (r + 2) + w * (r + 2) + w * (r + 2)) v (K * K))) := by
  have t0 := ratO.le_trans _ _ _ (SphPos.sq0 _) v1
  have d0 := mn t0 (mn t0 t0)
  obtain ⟨κ8, κ12, κ21⟩ := kap κ θ θ0 θ1 κ0 hκ
  have k0 := ratO.le_trans _ _ _ κ0 κ12
  have W1 : 1 ≤ w * (r + 2) := Nat.mul_le_mul w1 (Nat.succ_le_succ (Nat.zero_le (r + 1)))
  have L0 := lw_0 K r h h0 hh _ k0 κ21 K1 w w1
  have hd := fun x y z (hx : x < w * (r + 2) + w * (r + 2) + w * (r + 2)) (hy : y < w * (r + 2) + w * (r + 2) + w * (r + 2)) (hz : z < w * (r + 2) + w * (r + 2) + w * (r + 2)) => c_d h e τ x y z (hτ x hx) (hτ y hy) (hτ z hz)
  have up := LinkSum.upper (cg h e) (w * (r + 2) + w * (r + 2) + w * (r + 2)) h e _ θ i u h0 θ0 i0 hi hu (c_un h e) hd d0 κ κ0 hκ (K * K)
  have lo := LinkSum.lower (cg h e) (w * (r + 2) + w * (r + 2) + w * (r + 2)) h e _ θ i v θ0 i0 hi hv (c_un h e) hd (K * K) (ratR.mul n30 (ratR.mul τ τ)) _ L0
    (LinkNear.hz h e τ _ hτ h6 v hv v0 v1 v2 v3) (lowS _ k0 (K * K) h h0 _ _ W1 m1.1 m1.2) (lowS _ k0 (K * K) h h0 _ _ W1 m2.1 m2.2) (lowS _ k0 (K * K) h h0 _ _ W1 m3.1 m3.2)
  have o := one K r h h0 hh κ _ ε T κ0 κ8 κ12 κ21 K1 w w1 ε0 hT hε
  have H0 : ratO.le ratR.zero (H (P κ (K * K)) h (w * (r + 2) + w * (r + 2) + w * (r + 2))) := LinkSum.sN_0 _ (fun _ => P_0 κ (K * K) κ0 _) _
  exact chain _ _ _ _ _ _ _ _ (af_0 w r) (bf_0 w r ε ε0) (GapIterR.pw_nn _ (m3_0 i _ i0 d0) (K * K)) (an H0 H0) L0 up o lo

end LinkRat
#print axioms LinkRat.pt_h
#print axioms LinkRat.find
#print axioms LinkRat.p1
#print axioms LinkRat.h_mo
#print axioms LinkRat.lowS
#print axioms LinkRat.af_0
#print axioms LinkRat.bg_0
#print axioms LinkRat.bf_0
#print axioms LinkRat.c4
#print axioms LinkRat.c2
#print axioms LinkRat.lw_0
#print axioms LinkRat.one
#print axioms LinkRat.chain
#print axioms LinkRat.kap
#print axioms LinkRat.link
