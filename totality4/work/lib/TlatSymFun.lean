/-
  lib/TlatSymFun.lean — T46 shared library: the Satake (root) picture of t and v. For roots α, β of x² − a x + d
  (α + β = a, α β = d), t_{k+1} is the complete homogeneous symmetric polynomial h_k and v_k is the power sum
  α^k + β^k (t, v as in lib/TlatUpClosed, lib/TlatVseq).
    hsum          h_0 = 1, h_{k+1} = β h_k + α^{k+1}, that is h_k = Σ_{j ≤ k} α^j β^{k−j}
    hsum_step     h satisfies x_{k+2} = (α+β) x_{k+1} − αβ x_k
    tseq_h        t_{k+1}(α+β, αβ) = h_k        (eigenvalue from the Satake parameters)
    vseq_pow      v_k(α+β, αβ) = α^k + β^k      (power sum)
    hsum_comm     h_k(α, β) = h_k(β, α)
    pw_norm       α^k β^k = (αβ)^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatVseq
import lib.TlatUpPowMix

namespace LibTlatSymFun
open DetChain LibRing LibTlatUpClosed LibTlatVseq

section
variable {V : Type} (K : CRing V)

/-- Σ_{j ≤ k} α^j β^{k−j}, by its recursion. -/
def hsum (al be : V) : Nat → V
  | 0 => K.one
  | k + 1 => K.add (K.mul be (hsum al be k)) (LibTlatUpPow.pw K al (k + 1))

/-- **h satisfies the quadratic recursion of α, β.** -/
theorem hsum_step (al be : V) (k : Nat) :
    hsum K al be (k + 2) = K.add (K.mul (K.add al be) (hsum K al be (k + 1)))
      (K.neg (K.mul (K.mul al be) (hsum K al be k))) := by
  show K.add (K.mul be (K.add (K.mul be (hsum K al be k)) (LibTlatUpPow.pw K al (k + 1))))
      (K.mul (LibTlatUpPow.pw K al (k + 1)) al)
    = K.add (K.mul (K.add al be) (K.add (K.mul be (hsum K al be k)) (LibTlatUpPow.pw K al (k + 1))))
      (K.neg (K.mul (K.mul al be) (hsum K al be k)))
  lib_ring

/-- **t through the Satake parameters:** t_{k+1}(α+β, αβ) = h_k. -/
theorem tseq_h (al be : V) (k : Nat) : tseq K (K.add al be) (K.mul al be) (k + 1) = hsum K al be k := by
  refine rec_eq K (K.add al be) (K.mul al be) (fun k => tseq K (K.add al be) (K.mul al be) (k + 1))
    (hsum K al be) (fun k => rfl) (fun k => hsum_step K al be k) ?_ ?_ k
  · show K.one = K.one
    rfl
  · show tseq K (K.add al be) (K.mul al be) 2 = K.add (K.mul be K.one) (K.mul K.one al)
    show K.add (K.mul (K.add al be) K.one) (K.neg (K.mul (K.mul al be) K.zero)) = _
    lib_ring

/-- **v is the power sum:** v_k(α+β, αβ) = α^k + β^k. -/
theorem vseq_pow (al be : V) (k : Nat) :
    vseq K (K.add al be) (K.mul al be) k = K.add (LibTlatUpPow.pw K al k) (LibTlatUpPow.pw K be k) := by
  refine rec_eq K (K.add al be) (K.mul al be) (vseq K (K.add al be) (K.mul al be))
    (fun k => K.add (LibTlatUpPow.pw K al k) (LibTlatUpPow.pw K be k)) (fun k => rfl) (fun k => ?_) ?_ ?_ k
  · show K.add (K.mul (K.mul (LibTlatUpPow.pw K al k) al) al) (K.mul (K.mul (LibTlatUpPow.pw K be k) be) be)
      = K.add (K.mul (K.add al be) (K.add (K.mul (LibTlatUpPow.pw K al k) al) (K.mul (LibTlatUpPow.pw K be k) be)))
        (K.neg (K.mul (K.mul al be) (K.add (LibTlatUpPow.pw K al k) (LibTlatUpPow.pw K be k))))
    lib_ring
  · show K.add K.one K.one = K.add K.one K.one
    rfl
  · show K.add al be = K.add (K.mul K.one al) (K.mul K.one be)
    lib_ring

/-- **Symmetry of h.** -/
theorem hsum_comm (al be : V) (k : Nat) : hsum K al be k = hsum K be al k := by
  have h1 := tseq_h K al be k
  have h2 := tseq_h K be al k
  have e : K.add be al = K.add al be := by lib_ring
  have e2 : K.mul be al = K.mul al be := by lib_ring
  rw [e, e2] at h2
  exact h1.symm.trans h2

/-- **α^k β^k = (αβ)^k.** -/
theorem pw_norm (al be : V) (k : Nat) :
    K.mul (LibTlatUpPow.pw K al k) (LibTlatUpPow.pw K be k) = LibTlatUpPow.pw K (K.mul al be) k :=
  (LibTlatUpPowMix.pw_mul K al be k).symm
end

end LibTlatSymFun

#print axioms LibTlatSymFun.hsum_step
#print axioms LibTlatSymFun.tseq_h
#print axioms LibTlatSymFun.vseq_pow
#print axioms LibTlatSymFun.hsum_comm
#print axioms LibTlatSymFun.pw_norm
