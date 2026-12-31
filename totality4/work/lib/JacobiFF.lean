/-
  lib/JacobiFF.lean — T46 shared library, cycle 324 (G9-2): Σ_t χ(t) χ(t + c) = −1 (c ≠ 0, integer-valued).

  finite field data, q − 1 = n + 1 = 2h, iv x = x^n (inverse, iv 0 = 0):
    sigma t = 1 + c·iv t   (bijection, inverse τ u = c·iv(u − 1))
    jac_sum                c ≠ 0 ⇒ Σ_t χ(t) χ(t + c) = −1
  Proof: for t ≠ 0, t(t + c) = t²·σ(t), so χ(t)χ(t+c) = χ(σ t); σ(0) = 1. Σ_t χ(σ t) = Σ_u χ(u) = 0.
  Lean 4 core only, no axioms.
-/
import lib.QuadCharMul
import lib.IntRing

namespace LibJacobiFF
open DetChain LibRing LibSum LibSemi LibFFSum LibDist LibPoly LibLegSum LibEulerFF LibQuadCharFF LibQuadCharMul

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)
  (h : Nat) (hn : n + 1 = 2 * h)

def iv (x : R) : R := pw K x n

include hfer in
theorem iv_mul (x : R) (hx : x ≠ K.zero) : K.mul x (iv K n x) = K.one := by
  unfold iv; rw [K.mul_comm]; exact hfer x hx

include hn in
theorem iv_zero : iv K n K.zero = K.zero := by
  cases n with
  | zero =>
    exfalso
    cases h with
    | zero => exact Nat.noConfusion hn
    | succ h' => exact absurd (Nat.succ.inj ((show 0 + 1 = 2 * (h' + 1) from hn).trans (by lib_nat : 2 * (h' + 1) = 2 * h' + 1 + 1))) (fun e => Nat.noConfusion e)
  | succ m => show K.mul (pw K K.zero m) K.zero = K.zero; lib_ring

include hfer in
theorem iv_ne (h10 : K.one ≠ K.zero) (x : R) (hx : x ≠ K.zero) : iv K n x ≠ K.zero := fun e =>
  h10 (by rw [← iv_mul K n hfer x hx, e]; lib_ring)

include hK hfer in
theorem iv_iv (h10 : K.one ≠ K.zero) (x : R) (hx : x ≠ K.zero) : iv K n (iv K n x) = x := by
  apply LibNoZD.mul_cancel K hK (iv K n x) _ _ (iv_ne K n hfer h10 x hx)
  rw [iv_mul K n hfer _ (iv_ne K n hfer h10 x hx), K.mul_comm, iv_mul K n hfer x hx]

theorem iv_hom (a b : R) : iv K n (K.mul a b) = K.mul (iv K n a) (iv K n b) := LibCentralBinom2.pw_mul K a b n

def sigma (c t : R) : R := K.add K.one (K.mul c (iv K n t))
def tau (c u : R) : R := K.mul c (iv K n (K.add u (K.neg K.one)))

include hK hfer hn in
theorem sigma_tau (h10 : K.one ≠ K.zero) (c : R) (hc : c ≠ K.zero) (u : R) : sigma K n c (tau K n c u) = u := by
  unfold sigma tau
  by_cases hu : K.add u (K.neg K.one) = K.zero
  · rw [hu, iv_zero K n h hn]
    have : u = K.add (K.add u (K.neg K.one)) K.one := by lib_ring
    rw [this, hu, show K.mul c K.zero = K.zero by lib_ring, iv_zero K n h hn]; lib_ring
  · rw [iv_hom, iv_iv K hK n hfer h10 _ hu]
    have := iv_mul K n hfer c hc
    have t : K.add K.one (K.mul c (K.mul (iv K n c) (K.add u (K.neg K.one))))
        = K.add K.one (K.mul (K.mul c (iv K n c)) (K.add u (K.neg K.one))) := by lib_ring
    rw [t, this]; lib_ring

include hK hfer hn in
theorem tau_sigma (h10 : K.one ≠ K.zero) (c : R) (hc : c ≠ K.zero) (t : R) : tau K n c (sigma K n c t) = t := by
  unfold sigma tau
  rw [show K.add (K.add K.one (K.mul c (iv K n t))) (K.neg K.one) = K.mul c (iv K n t) by lib_ring]
  by_cases ht : t = K.zero
  · rw [ht, iv_zero K n h hn, show K.mul c K.zero = K.zero by lib_ring, iv_zero K n h hn]; lib_ring
  · rw [iv_hom, iv_iv K hK n hfer h10 t ht, ← K.mul_assoc, iv_mul K n hfer c hc]; lib_ring

include hK h10 hd hall hlen hfer hn in
/-- **Σ_t χ(t) χ(t + c) = −1** (c ≠ 0). -/
theorem jac_sum (c : R) (hc : c ≠ K.zero) :
    sum (toSemi LibInt.intR) (fun t => chi K h t * chi K h (K.add t c)) els = -1 := by
  have chi0 : ∀ y, chi K h K.zero * y = 0 := fun y => by
    unfold chi; rw [decide_eq_true rfl]; exact DetChain.zero_mul' LibInt.intR y
  have chi1 : chi K h K.one = 1 := by
    unfold chi; rw [decide_eq_false h10, decide_eq_true (LibFermat.pw_one K h)]; rfl
  have pt : ∀ t, chi K h t * chi K h (K.add t c)
      = Int.add (chi K h (sigma K n c t)) (Int.neg (indI (decide (t = K.zero)))) := by
    intro t
    by_cases ht : t = K.zero
    · rw [ht, chi0, decide_eq_true rfl]
      unfold sigma; rw [iv_zero K n h hn, show K.add K.one (K.mul c K.zero) = K.one by lib_ring, chi1]; rfl
    · rw [decide_eq_false ht, ← chi_mul K hK h10 els hd hall n hlen hfer h hn]
      have e : K.mul t (K.add t c) = K.mul (K.mul t t) (sigma K n c t) := by
        unfold sigma
        have := iv_mul K n hfer t ht
        have t1 : K.mul (K.mul t t) (K.add K.one (K.mul c (iv K n t)))
            = K.add (K.mul t t) (K.mul (K.mul c t) (K.mul t (iv K n t))) := by lib_ring
        rw [t1, this]; lib_ring
      rw [e, chi_mul K hK h10 els hd hall n hlen hfer h hn, chi_sq K n hfer h hn t ht hK]
      generalize chi K h (sigma K n c t) = v
      show (1 : Int) * v = v + -(0 : Int)
      lib_int
  have sadd : ∀ (f g : R → Int), sum (toSemi LibInt.intR) (fun x => Int.add (f x) (g x)) els
      = Int.add (sum (toSemi LibInt.intR) f els) (sum (toSemi LibInt.intR) g els) := fun f g => sum_add (toSemi LibInt.intR) f g els
  have sneg : ∀ (f : R → Int), sum (toSemi LibInt.intR) (fun x => Int.neg (f x)) els = Int.neg (sum (toSemi LibInt.intR) f els) :=
    fun f => sum_neg LibInt.intR f els
  rw [sum_ext (toSemi LibInt.intR) _ _ pt, sadd, sneg]
  rw [reindex_bij (toSemi LibInt.intR) els (fun z => LibCharOrth.onehot_of_dist LibInt.intR z els hd (hall z)) (sigma K n c) (tau K n c)
    (sigma_tau K hK n hfer h hn h10 c hc) (tau_sigma K hK n hfer h hn h10 c hc) (fun u => chi K h u)]
  have hone : (filt (fun t => decide (t = K.zero)) els).length = 1 := by
    rw [← LibCubicCrit.sum_ind_len]; exact LibCubicCrit.dist_cnt K.zero els hd (hall _)
  rw [chi_sum K hK h10 els hd hall n hlen hfer h hn, sum_indI, hone]
  rfl

end LibJacobiFF
#print axioms LibJacobiFF.iv_iv
#print axioms LibJacobiFF.sigma_tau
#print axioms LibJacobiFF.tau_sigma
#print axioms LibJacobiFF.jac_sum

#print axioms LibJacobiFF.iv_mul
#print axioms LibJacobiFF.iv_zero
#print axioms LibJacobiFF.iv_ne
#print axioms LibJacobiFF.iv_hom
