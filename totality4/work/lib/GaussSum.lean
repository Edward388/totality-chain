/-
  lib/GaussSum.lean — T46 shared library, cycle 55: square of the quadratic Gauss sum g² = (−1/p)·p.

  p = 2m + 3 prime. If K : CRing R and ζ ∈ R satisfy ζ^p = 1 and Σ_{a∈𝔽_p} ζ^a = 0 (properties of a primitive p-th root of unity), then
      g = Σ_a (a/p) ζ^a  (exponent is a.val)
    zpow_add         ζ^{x} ζ^{y} = ζ^{x+y}     (exponents added in 𝔽_p)
    gauss_sum_sq     g² = (−1/p) · p
  (Transfers the group-ring identity LibGaussSq.gauss_sq to K via castZ (LibCastZ). First step of the Gauss-sum proof of quadratic reciprocity.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaussSq
import lib.CastZ

namespace LibGaussSum
open DetChain LibRing LibSum LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibChar LibGaussSq LibCastZ

variable (m : Nat) (hp : Prime1 (k m))
variable {R : Type} (K : CRing R) (ζ : R) (hζ : pw K ζ (k m + 1) = K.one)

/-- ζ^a, exponent is the value of a. -/
def zp (a : ZN (k m)) : R := pw K ζ a.val

include hζ in
theorem zpow_add (x y : ZN (k m)) : K.mul (zp m K ζ x) (zp m K ζ y) = zp m K ζ ((znR (k m)).add x y) := by
  show K.mul (pw K ζ x.val) (pw K ζ y.val) = pw K ζ (md (k m + 1) (x.val + y.val))
  rw [← LibEuler.pw_add_r]
  conv => lhs; rw [spec (k m + 1) (x.val + y.val)]
  rw [LibEuler.pw_add_r, LibEuler.pw_mul_r, hζ, LibFermat.pw_one]
  lib_ring

/-- Gauss sum. -/
def gsum : R := sum (toSemi K) (fun a => K.mul (castZ K (leg m a)) (zp m K ζ a)) (allZN m)

theorem castZ_ind (b : Bool) : castZ K (indK ZK b) = indK (toSemi K) b := by
  cases b
  · rfl
  · show K.add K.one K.zero = K.one; lib_ring

include hp hζ in
/-- **g² = (−1/p) p.** -/
theorem gauss_sum_sq (hs : sum (toSemi K) (zp m K ζ) (allZN m) = K.zero) :
    K.mul (gsum m K ζ) (gsum m K ζ) = K.mul (castZ K (leg m ((znR (k m)).neg (znR (k m)).one))) (castZ K (Int.ofNat (k m + 1))) := by
  let F := znR (k m)
  let χ : ZN (k m) → R := fun a => castZ K (leg m a)
  -- g² = Σ_a Σ_b χ(a)χ(b) ζ^(a+b)
  have e1 : K.mul (gsum m K ζ) (gsum m K ζ)
      = sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (K.mul (χ a) (χ b)) (zp m K ζ (F.add a b))) (allZN m)) (allZN m) := by
    unfold gsum
    rw [show K.mul (sum (toSemi K) (fun a => K.mul (χ a) (zp m K ζ a)) (allZN m)) (sum (toSemi K) (fun a => K.mul (χ a) (zp m K ζ a)) (allZN m))
        = sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (K.mul (χ a) (zp m K ζ a)) (K.mul (χ b) (zp m K ζ b))) (allZN m)) (allZN m)
        from sum_mul_sum (toSemi K) _ _ _ _]
    apply sum_ext (toSemi K); intro a; apply sum_ext (toSemi K); intro b
    rw [← zpow_add m K ζ hζ]; lib_ring
  -- reindex with c = b + a
  have e2 : ∀ a, sum (toSemi K) (fun b => K.mul (K.mul (χ a) (χ b)) (zp m K ζ (F.add a b))) (allZN m)
      = sum (toSemi K) (fun c => K.mul (K.mul (χ a) (χ (sub F c a))) (zp m K ζ c)) (allZN m) := by
    intro a
    rw [← char_sum_shift m K a (fun c => K.mul (K.mul (χ a) (χ (sub F c a))) (zp m K ζ c))]
    apply sum_ext (toSemi K); intro b
    show K.mul (K.mul (χ a) (χ b)) (zp m K ζ (F.add a b))
      = K.mul (K.mul (χ a) (χ (sub F (F.add b a) a))) (zp m K ζ (F.add b a))
    rw [show sub F (F.add b a) a = b by lib_ring, F.add_comm a b]
  -- swap sums; the inner one is the image of the group-ring convolution
  have e3 : sum (toSemi K) (fun a => sum (toSemi K) (fun c => K.mul (K.mul (χ a) (χ (sub F c a))) (zp m K ζ c)) (allZN m)) (allZN m)
      = sum (toSemi K) (fun c => K.mul (castZ K (conv m (leg m) (leg m) c)) (zp m K ζ c)) (allZN m) := by
    rw [sum_swap (toSemi K)]
    apply sum_ext (toSemi K); intro c
    rw [show sum (toSemi K) (fun a => K.mul (K.mul (χ a) (χ (sub F c a))) (zp m K ζ c)) (allZN m)
        = K.mul (sum (toSemi K) (fun a => K.mul (χ a) (χ (sub F c a))) (allZN m)) (zp m K ζ c)
        from (sum_mul (toSemi K) (zp m K ζ c) _ _).symm]
    unfold conv
    rw [castZ_sum]
    apply congrArg (fun t => K.mul t (zp m K ζ c))
    apply sum_ext (toSemi K); intro a
    exact (castZ_mul K _ _).symm
  -- insert the Gauss identity and simplify
  let L := castZ K (leg m (F.neg F.one))
  let Pp := castZ K (Int.ofNat (k m + 1))
  have e4 : ∀ c, K.mul (castZ K (conv m (leg m) (leg m) c)) (zp m K ζ c)
      = K.add (K.mul (K.mul L Pp) (K.mul (indK (toSemi K) (decide (c = F.zero))) (zp m K ζ c))) (K.neg (K.mul L (zp m K ζ c))) := by
    intro c
    rw [gauss_sq m hp c]
    show K.mul (castZ K (leg m (F.neg F.one) * (Int.ofNat (k m + 1) * indK ZK (decide (c = F.zero)) + -1))) (zp m K ζ c) = _
    rw [castZ_mul, castZ_add, castZ_mul, castZ_ind]
    show K.mul (K.mul L (K.add (K.mul Pp (indK (toSemi K) (decide (c = F.zero)))) (castZ K (-1)))) (zp m K ζ c) = _
    rw [show castZ K (-1) = K.neg K.one by
      show K.neg (K.add K.one K.zero) = K.neg K.one; rw [add_zero']]
    lib_ring
  rw [e1, sum_ext (toSemi K) _ _ e2, e3, sum_ext (toSemi K) _ _ e4]
  rw [show sum (toSemi K) (fun c => K.add (K.mul (K.mul L Pp) (K.mul (indK (toSemi K) (decide (c = F.zero))) (zp m K ζ c))) (K.neg (K.mul L (zp m K ζ c)))) (allZN m)
      = K.add (sum (toSemi K) (fun c => K.mul (K.mul L Pp) (K.mul (indK (toSemi K) (decide (c = F.zero))) (zp m K ζ c))) (allZN m))
          (sum (toSemi K) (fun c => K.neg (K.mul L (zp m K ζ c))) (allZN m)) from sum_add (toSemi K) _ _ _]
  rw [show sum (toSemi K) (fun c => K.mul (K.mul L Pp) (K.mul (indK (toSemi K) (decide (c = F.zero))) (zp m K ζ c))) (allZN m)
      = K.mul (K.mul L Pp) (sum (toSemi K) (fun c => K.mul (indK (toSemi K) (decide (c = F.zero))) (zp m K ζ c)) (allZN m))
      from (mul_sum (toSemi K) _ _ _).symm]
  rw [show sum (toSemi K) (fun c => K.mul (indK (toSemi K) (decide (c = F.zero))) (zp m K ζ c)) (allZN m) = zp m K ζ F.zero
      from pickK (toSemi K) (allZN m) F.zero (onehot_allZN m _ _) (zp m K ζ)]
  rw [sum_neg K (fun c => K.mul L (zp m K ζ c)) (allZN m)]
  rw [show sum (toSemi K) (fun c => K.mul L (zp m K ζ c)) (allZN m) = K.mul L (sum (toSemi K) (zp m K ζ) (allZN m))
      from (mul_sum (toSemi K) _ _ _).symm, hs]
  show K.add (K.mul (K.mul L Pp) (pw K ζ 0)) (K.neg (K.mul L K.zero)) = K.mul L Pp
  show K.add (K.mul (K.mul L Pp) K.one) (K.neg (K.mul L K.zero)) = K.mul L Pp
  lib_ring

end LibGaussSum

#print axioms LibGaussSum.zpow_add
#print axioms LibGaussSum.gauss_sum_sq

#print axioms LibGaussSum.castZ_ind
