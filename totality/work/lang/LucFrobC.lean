/-
  lang/LucFrobC — T43, cycle 519: C_r(x) = x^r in every commutative ring of odd prime characteristic r
  (z + 1/z = x in K[√(x² − 4)], C_r(x) = z^r + w^r = (z + w)^r by the Frobenius).

    cr_char     C_r(x) = x^r
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LucChar2

namespace Cheb

open FTAChain Frobenius

variable {R : Type} (K : DetChain.CRing R)

theorem cr_char (j d : Nat) (hpr : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (hjd : j + 1 + 1 = 2 * d + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (x : R) :
    C K x (j + 1 + 1) = Frobenius.pw K x (j + 1 + 1) := by
  have h2 : K.add (nsm K (d + 1) K.one) (nsm K (d + 1) K.one) = K.one := by
    rw [← nsm_add, show d + 1 + (d + 1) = (j + 1 + 1) + 1 by rw [hjd]; lib_nat, nsm_add, hp, nsm_one]; lib_ring
  generalize nsm K (d + 1) K.one = h at h2
  generalize hDD : K.add (K.mul x x) (K.neg (K.mul (K.add K.one K.one) (K.add K.one K.one))) = DD
  have hzw : (Quad.quad K DD).mul (K.mul h x, h) (K.mul h x, K.neg h) = (Quad.quad K DD).one := by
    apply Prod.ext
    · show K.add (K.mul (K.mul h x) (K.mul h x)) (K.mul DD (K.mul h (K.neg h))) = K.one
      rw [← hDD]
      calc _ = K.mul (K.add h h) (K.add h h) := by lib_ring
        _ = K.one := by rw [h2]; lib_ring
    · show K.add (K.mul (K.mul h x) (K.neg h)) (K.mul h (K.mul h x)) = K.zero; lib_ring
  have hsum : (Quad.quad K DD).add (K.mul h x, h) (K.mul h x, K.neg h) = (x, K.zero) := by
    apply Prod.ext
    · show K.add (K.mul h x) (K.mul h x) = x
      calc _ = K.mul x (K.add h h) := by lib_ring
        _ = x := by rw [h2]; lib_ring
    · show K.add h (K.neg h) = K.zero; lib_ring
  have hpQ : nsm (Quad.quad K DD) (j + 1 + 1) (Quad.quad K DD).one = (Quad.quad K DD).zero := by
    show nsm (Quad.quad K DD) (j + 1 + 1) (K.one, K.zero) = _
    rw [nsm_e, hp]; rfl
  have hc := cheb (Quad.quad K DD) _ _ hzw (j + 1 + 1)
  rw [← frob_add (Quad.quad K DD) j hpr hpQ, hsum, pw_e] at hc
  have hCe := (C_e K DD x (j + 1)).2
  rw [hCe] at hc
  exact (congrArg Prod.fst hc).symm

end Cheb

#print axioms Cheb.cr_char
