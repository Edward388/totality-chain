/-
  lang/LucChar2 — T43, cycle 511: **f_d(x) = (x − 2)^d in every commutative ring of prime characteristic ℓ = 2d + 1**
  (f_d = 1 + C_1 + … + C_d, the minimal polynomial of 2cos(2π/ℓ): ψ_ℓ ≡ (x − 2)^((ℓ−1)/2) (mod ℓ)).

  In Q = K[s]/(s² − (x² − 4)) take h = (d + 1)·1 (2h = ℓ + 1 = 1), z = (hx, h), w = (hx, −h): zw = 1, z + w = x. Cheb.phi_fd gives
  z^d f_d(x) = geo(z, ℓ) = (z − 1)^(ℓ−1) (LucChar.geo_char) = ((z − 1)²)^d = (z(x − 2))^d; cancel z^d with w^d.
    qe_mul, nsm_e, pw_e, C_e, fd_e      the embedding a ↦ (a, 0) into Q
    fd_char                            f_d(x) = (x − 2)^d
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LucChar
import lang.Quad
import lang.TwoPower

namespace Cheb

open FTAChain Frobenius

variable {R : Type} (K : DetChain.CRing R) (D : R)

theorem qe_mul (a b : R) : (Quad.quad K D).mul (a, K.zero) (b, K.zero) = (K.mul a b, K.zero) := by
  apply Prod.ext
  · show K.add (K.mul a b) (K.mul D (K.mul K.zero K.zero)) = K.mul a b; lib_ring
  · show K.add (K.mul a K.zero) (K.mul K.zero b) = K.zero; lib_ring

theorem qe_add (a b : R) : (Quad.quad K D).add (a, K.zero) (b, K.zero) = (K.add a b, K.zero) :=
  Prod.ext rfl (by show K.add K.zero K.zero = K.zero; lib_ring)

theorem qe_neg (a : R) : (Quad.quad K D).neg (a, K.zero) = (K.neg a, K.zero) :=
  Prod.ext rfl (by show K.neg K.zero = K.zero; lib_ring)

theorem nsm_e (a : R) : ∀ n, nsm (Quad.quad K D) n (a, K.zero) = (nsm K n a, K.zero)
  | 0 => rfl
  | n + 1 => by
    show (Quad.quad K D).add (nsm (Quad.quad K D) n (a, K.zero)) (a, K.zero) = _
    rw [nsm_e a n, qe_add]; rfl

theorem pw_e (a : R) : ∀ n, Frobenius.pw (Quad.quad K D) (a, K.zero) n = (Frobenius.pw K a n, K.zero)
  | 0 => rfl
  | n + 1 => by
    show (Quad.quad K D).mul (Frobenius.pw (Quad.quad K D) (a, K.zero) n) (a, K.zero) = _
    rw [pw_e a n, qe_mul]; rfl

theorem C_e (a : R) : ∀ k, C (Quad.quad K D) (a, K.zero) k = (C K a k, K.zero) ∧
    C (Quad.quad K D) (a, K.zero) (k + 1) = (C K a (k + 1), K.zero)
  | 0 => ⟨by show (Quad.quad K D).add (Quad.quad K D).one (Quad.quad K D).one = _; exact qe_add K D _ _, rfl⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := C_e a k
    refine ⟨h1, ?_⟩
    show (Quad.quad K D).add ((Quad.quad K D).mul (a, K.zero) (C (Quad.quad K D) (a, K.zero) (k + 1)))
      ((Quad.quad K D).neg (C (Quad.quad K D) (a, K.zero) k)) = _
    rw [h0, h1, qe_mul, qe_neg, qe_add]; rfl

theorem fd_e (a : R) : ∀ d, fd (Quad.quad K D) (a, K.zero) d = (fd K a d, K.zero)
  | 0 => rfl
  | d + 1 => by
    show (Quad.quad K D).add (fd (Quad.quad K D) (a, K.zero) d) (C (Quad.quad K D) (a, K.zero) (d + 1)) = _
    rw [fd_e a d, (C_e K D a d).2, qe_add]; rfl

theorem fd_char (j d : Nat) (hpr : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (hjd : j + 1 + 1 = 2 * d + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (x : R) :
    fd K x d = Frobenius.pw K (K.add x (K.neg (K.add K.one K.one))) d := by
  -- h = (d + 1)·1, 2h = 1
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
  have hphi := phi_fd (Quad.quad K DD) _ _ hzw d
  rw [hsum, fd_e, ← hjd] at hphi
  generalize ((K.mul h x, h) : R × R) = z at hzw hsum hphi
  generalize ((K.mul h x, K.neg h) : R × R) = w at hzw hsum
  have hz1 : z = (Quad.quad K DD).add (Quad.quad K DD).one ((Quad.quad K DD).add z ((Quad.quad K DD).neg (Quad.quad K DD).one)) := by
    lib_ring
  rw [hz1, geo_char (Quad.quad K DD) _ j hpr hpQ, ← hz1] at hphi
  have hj1 : j + 1 = 2 * d := Nat.succ.inj hjd
  rw [hj1, ← TwoPower.pwpow] at hphi
  have hvv : Frobenius.pw (Quad.quad K DD) ((Quad.quad K DD).add z ((Quad.quad K DD).neg (Quad.quad K DD).one)) 2 =
      (Quad.quad K DD).mul z ((Quad.quad K DD).add (x, K.zero) ((Quad.quad K DD).neg ((Quad.quad K DD).add (Quad.quad K DD).one (Quad.quad K DD).one))) := by
    rw [← hsum]
    show (Quad.quad K DD).mul ((Quad.quad K DD).mul (Quad.quad K DD).one _) _ = _
    calc _ = (Quad.quad K DD).add ((Quad.quad K DD).mul z ((Quad.quad K DD).add ((Quad.quad K DD).add z w)
          ((Quad.quad K DD).neg ((Quad.quad K DD).add (Quad.quad K DD).one (Quad.quad K DD).one))))
          ((Quad.quad K DD).add (Quad.quad K DD).one ((Quad.quad K DD).neg ((Quad.quad K DD).mul z w))) := by lib_ring
      _ = _ := by rw [hzw]; lib_ring
  have hx2 : (Quad.quad K DD).add (x, K.zero) ((Quad.quad K DD).neg ((Quad.quad K DD).add (Quad.quad K DD).one (Quad.quad K DD).one)) =
      (K.add x (K.neg (K.add K.one K.one)), K.zero) := by
    show (Quad.quad K DD).add (x, K.zero) ((Quad.quad K DD).neg ((Quad.quad K DD).add (K.one, K.zero) (K.one, K.zero))) = _
    rw [qe_add, qe_neg, qe_add]
  rw [hvv, hx2, Frobenius.pw_mul, pw_e] at hphi
  have hzwd : (Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) w d) (Frobenius.pw (Quad.quad K DD) z d) = (Quad.quad K DD).one := by
    rw [← Frobenius.pw_mul, (Quad.quad K DD).mul_comm w z, hzw]; exact TwoPower.pwone _ d
  have hfin : (fd K x d, K.zero) = (Frobenius.pw K (K.add x (K.neg (K.add K.one K.one))) d, K.zero) := by
    calc (fd K x d, K.zero) = (Quad.quad K DD).mul ((Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) w d) (Frobenius.pw (Quad.quad K DD) z d))
          (fd K x d, K.zero) := by rw [hzwd]; lib_ring
      _ = (Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) w d)
          ((Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) z d) (fd K x d, K.zero)) := by lib_ring
      _ = (Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) w d)
          ((Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) z d) (Frobenius.pw K (K.add x (K.neg (K.add K.one K.one))) d, K.zero)) := by rw [hphi]
      _ = (Quad.quad K DD).mul ((Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) w d) (Frobenius.pw (Quad.quad K DD) z d))
          (Frobenius.pw K (K.add x (K.neg (K.add K.one K.one))) d, K.zero) := by lib_ring
      _ = _ := by rw [hzwd]; lib_ring
  exact congrArg Prod.fst hfin

end Cheb

#print axioms Cheb.qe_mul
#print axioms Cheb.qe_add
#print axioms Cheb.qe_neg
#print axioms Cheb.nsm_e
#print axioms Cheb.pw_e
#print axioms Cheb.C_e
#print axioms Cheb.fd_e
#print axioms Cheb.fd_char
