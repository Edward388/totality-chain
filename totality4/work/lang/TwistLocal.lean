/-
  lang/TwistLocal — T43, cycle 9 (functoriality, local unramified): twisting GL_n by a character of GL_1.

  The L-homomorphism GL_n × GL_1 → GL_n, (g, c) ↦ c g, multiplies the Satake data by c = χ(p).
    conv_scale     conv (d^• c) (d^• h) k = d^k · conv c h k
    twist_lift     h_k(c α) = c^k · h_k(α): the twisted eigen-system at p is a_twist(p^k) = χ(p)^k a(p^k)
  (from SymNLocal.cf_scale and GLnLocal.conv_unique). Checked numerically before the proof.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.SymNLocal

namespace TwistLocal

open GLnLocal SymNLocal

variable {R : Type} (K : DetChain.CRing R)

def scl (d : R) (c : Nat → R) (k : Nat) : R := K.mul (SymNLocal.pw K d k) (c k)

theorem conv_scale (d : R) : ∀ (c h : Nat → R) (k : Nat),
    conv K (scl K d c) (scl K d h) k = K.mul (SymNLocal.pw K d k) (conv K c h k)
  | c, h, 0 => by
    show K.mul (K.mul K.one (c 0)) (K.mul K.one (h 0)) = K.mul K.one (K.mul (c 0) (h 0))
    rw [K.one_mul, K.one_mul, K.one_mul]
  | c, h, k + 1 => by
    show K.add (K.mul (K.mul K.one (c 0)) (scl K d h (k + 1))) (conv K (fun i => scl K d c (i + 1)) (scl K d h) k)
      = K.mul (SymNLocal.pw K d (k + 1)) (K.add (K.mul (c 0) (h (k + 1))) (conv K (fun i => c (i + 1)) h k))
    -- scl d c (i+1) = d · scl d (c ∘ succ) i
    have e : ∀ i, scl K d c (i + 1) = K.mul d (scl K d (fun j => c (j + 1)) i) := fun i => by
      show K.mul (K.mul (SymNLocal.pw K d i) d) (c (i + 1)) = K.mul d (K.mul (SymNLocal.pw K d i) (c (i + 1)))
      rw [K.mul_comm (SymNLocal.pw K d i) d, K.mul_assoc]
    rw [conv_ext_left K _ _ _ e k, conv_smul_left, conv_scale d (fun j => c (j + 1)) h k, K.one_mul, K.distrib]
    show K.add (K.mul (c 0) (K.mul (SymNLocal.pw K d (k + 1)) (h (k + 1))))
        (K.mul d (K.mul (SymNLocal.pw K d k) (conv K (fun i => c (i + 1)) h k)))
      = K.add (K.mul (K.mul (SymNLocal.pw K d k) d) (K.mul (c 0) (h (k + 1))))
          (K.mul (K.mul (SymNLocal.pw K d k) d) (conv K (fun i => c (i + 1)) h k))
    rw [← K.mul_assoc d, K.mul_comm d (SymNLocal.pw K d k)]
    congr 1
    show K.mul (c 0) (K.mul (K.mul (SymNLocal.pw K d k) d) (h (k + 1))) = K.mul (K.mul (SymNLocal.pw K d k) d) (K.mul (c 0) (h (k + 1)))
    rw [← K.mul_assoc, K.mul_comm (c 0), K.mul_assoc]

/-- **Twisting.** `h_k(c α) = c^k h_k(α)`. -/
theorem twist_lift (c : R) (α : List R) (k : Nat) :
    hk K (α.map (K.mul c)) k = K.mul (SymNLocal.pw K c k) (hk K α k) := by
  have hc : ∀ j, conv K (cf K (α.map (K.mul c))) (scl K c (hk K α)) j = delta K j := fun j => by
    rw [conv_ext_left K _ (scl K c (cf K α)) _ (fun i => cf_scale K c α i) j, conv_scale, conv_cf_hk]
    cases j with
    | zero => exact K.one_mul K.one
    | succ j => exact DetChain.mul_zero K _
  exact conv_unique K (cf K (α.map (K.mul c))) _ _ (cf_zero K _) (conv_cf_hk K _) hc k k (Nat.le_refl k)

end TwistLocal

#print axioms TwistLocal.conv_scale
#print axioms TwistLocal.twist_lift
