/-
  ym/LinkTwo — T45, CL1-b3 (Band0, region of BandP, step 47m-15ev): **the ratio of the sums of a link over two grids of one step**.
  The doubled box needs a grid which covers its Gaussian weights, and the first box a grid which only covers a cell (tools/band_exact.py).  Both have the step h.
    one    ym/LinkRat.one, with any number of points in the sum on the left
    link   **the sum over the long grid at any link is at most the factor of ym/LinkRat times the sum over the short grid at a link near 1**
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkRat
import ym.TailSum

namespace LinkTwo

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

open LinkRat (Af Bf Lw Rf Mid af_0 bf_0 bg_0 lw_0 lowS c4 c2 chain kap)

section
variable (K r : Nat) (h : Q) (h0 : ratO.le ratR.zero h) (hh : ratR.mul (ratR.mul (cN ratR K) (cN ratR (r + 2))) h = ratR.one)

include h0 hh in
/-- **one variable** -/
theorem one (κ1 κ2 ε T : Q) (κ0 : ratO.le ratR.zero κ1) (κ8 : ratO.le ratR.one (ratR.mul (cN ratR 8) κ1)) (κ12 : ratO.le κ1 κ2) (κ21 : ratO.le (ratR.add κ2 κ2) ratR.one) (K1 : 1 ≤ K) (w j : Nat) (w1 : 1 ≤ w) (ε0 : ratO.le ratR.zero ε)
    (hT : ∀ a, a < w * (r + 2) → ratO.le (ratR.mul (ratR.mul (cN ratR a) h) (ratR.mul (cN ratR a) h)) T) (hε : ratO.le (pwR ratR (ratR.add ratR.one (ratR.mul (ratR.add κ2 (ratR.neg κ1)) T)) (K * K)) (ratR.add ratR.one ε)) :
    ratO.le (ratR.mul (Af w r) (ratR.add (H (P κ1 (K * K)) h (w * (r + 2) + j)) (H (P κ1 (K * K)) h (w * (r + 2) + j)))) (ratR.mul (Bf w r ε) (Lw κ2 (K * K) h (w * (r + 2)))) := by
  have k0 := ratO.le_trans _ _ _ κ0 κ12
  have a := TailSum.ratio K (r + 2) h h0 hh κ1 κ2 ε T κ0 κ8 κ12 κ21 K1 w j w1 (Nat.succ_le_succ (Nat.zero_le _)) hT hε
  have l := OneRat.low K (r + 2) h h0 hh κ2 k0 κ21 K1 w w1
  have b0 := bg_0 w ε ε0
  have c0 := PeakSum.cn r
  unfold Af Bf Lw
  rw [c4] at l
  rw [c2 r] at l ⊢
  generalize H (P κ1 (K * K)) h (w * (r + 2) + j) = y1 at a ⊢
  generalize H (P κ2 (K * K)) h (w * (r + 2)) = y2 at a l ⊢
  generalize ratR.add (ratR.mul (cN ratR w) (ratR.add ratR.one ε)) (cN ratR 48) = b at a b0 ⊢
  generalize cN ratR w = x at a ⊢
  generalize cN ratR r = c at l c0 ⊢
  refine of_cert ratR ratO _ _ _ (an (mn (an c0 c0) (sb a)) (mn b0 (sb l))) ?_
  lib_ring
end

/-- **the ratio of the sums of two links, over two grids** -/
theorem link (K r w j : Nat) (h e e2 θ i κ ε T τ : Q) (h0 : ratO.le ratR.zero h) (hh : ratR.mul (ratR.mul (cN ratR K) (cN ratR (r + 2))) h = ratR.one) (K1 : 1 ≤ K) (w1 : 1 ≤ w)
    (θ0 : ratO.le ratR.zero θ) (θ1 : ratO.le θ ratR.one) (i0 : ratO.le ratR.zero i) (hi : ratR.mul θ i = ratR.one) (κ0 : ratO.le ratR.zero κ) (hκ : ratR.mul κ (ratR.add ratR.one θ) = ratR.mul hf hf) (ε0 : ratO.le ratR.zero ε)
    (hT : ∀ a, a < w * (r + 2) → ratO.le (ratR.mul (ratR.mul (cN ratR a) h) (ratR.mul (cN ratR a) h)) T)
    (hε : ratO.le (pwR ratR (ratR.add ratR.one (ratR.mul (ratR.add (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) (ratR.neg κ)) T)) (K * K)) (ratR.add ratR.one ε))
    (hτ2 : ∀ x, x < w * (r + 2) + j → ratO.le (ratR.mul (pt h e2 x) (pt h e2 x)) τ)
    (hτ : ∀ x, x < w * (r + 2) + w * (r + 2) + w * (r + 2) → ratO.le (ratR.mul (pt h e x) (pt h e x)) τ) (h6 : ratO.le (ratR.mul n6 τ) ratR.one)
    (u v : H4 Q) (hu : qn ratR u = ratR.one) (hv : qn ratR v = ratR.one) (v0 : ratO.le ratR.zero v.w)
    (v1 : ratO.le (ratR.mul v.v.x v.v.x) τ) (v2 : ratO.le (ratR.mul v.v.y v.v.y) τ) (v3 : ratO.le (ratR.mul v.v.z v.v.z) τ)
    (m1 : Mid h e v.v.x (w * (r + 2))) (m2 : Mid h e v.v.y (w * (r + 2))) (m3 : Mid h e v.v.z (w * (r + 2))) :
    ratO.le (ratR.mul (ratR.mul (ratR.mul (Af w r) (Af w r)) (Af w r)) (Sm (cg h e2) (w * (r + 2) + j) u (K * K)))
      (ratR.mul (Rf w r (K * K) ε i τ) (Sm (cg h e) (w * (r + 2) + w * (r + 2) + w * (r + 2)) v (K * K))) := by
  have t0 := ratO.le_trans _ _ _ (SphPos.sq0 _) v1
  have d0 := mn t0 (mn t0 t0)
  obtain ⟨κ8, κ12, κ21⟩ := kap κ θ θ0 θ1 κ0 hκ
  have k0 := ratO.le_trans _ _ _ κ0 κ12
  have W1 : 1 ≤ w * (r + 2) := Nat.mul_le_mul w1 (Nat.succ_le_succ (Nat.zero_le (r + 1)))
  have L0 := lw_0 K r h h0 hh _ k0 κ21 K1 w w1
  have hd := fun x y z (hx : x < w * (r + 2) + w * (r + 2) + w * (r + 2)) (hy : y < w * (r + 2) + w * (r + 2) + w * (r + 2)) (hz : z < w * (r + 2) + w * (r + 2) + w * (r + 2)) => c_d h e τ x y z (hτ x hx) (hτ y hy) (hτ z hz)
  have hd2 := fun x y z (hx : x < w * (r + 2) + j) (hy : y < w * (r + 2) + j) (hz : z < w * (r + 2) + j) => c_d h e2 τ x y z (hτ2 x hx) (hτ2 y hy) (hτ2 z hz)
  have up := LinkSum.upper (cg h e2) (w * (r + 2) + j) h e2 _ θ i u h0 θ0 i0 hi hu (c_un h e2) hd2 d0 κ κ0 hκ (K * K)
  have lo := LinkSum.lower (cg h e) (w * (r + 2) + w * (r + 2) + w * (r + 2)) h e _ θ i v θ0 i0 hi hv (c_un h e) hd (K * K) (ratR.mul n30 (ratR.mul τ τ)) _ L0
    (LinkNear.hz h e τ _ hτ h6 v hv v0 v1 v2 v3) (lowS _ k0 (K * K) h h0 _ _ W1 m1.1 m1.2) (lowS _ k0 (K * K) h h0 _ _ W1 m2.1 m2.2) (lowS _ k0 (K * K) h h0 _ _ W1 m3.1 m3.2)
  have o := one K r h h0 hh κ _ ε T κ0 κ8 κ12 κ21 K1 w j w1 ε0 hT hε
  have H0 : ratO.le ratR.zero (H (P κ (K * K)) h (w * (r + 2) + j)) := LinkSum.sN_0 _ (fun _ => P_0 κ (K * K) κ0 _) _
  exact chain _ _ _ _ _ _ _ _ (af_0 w r) (bf_0 w r ε ε0) (GapIterR.pw_nn _ (m3_0 i _ i0 d0) (K * K)) (an H0 H0) L0 up o lo

end LinkTwo
#print axioms LinkTwo.one
#print axioms LinkTwo.link
