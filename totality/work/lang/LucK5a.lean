/-
  lang/LucK5a — T43, cycle 520: roots of f_d are fixed by x ↦ x^(r^k) when r^k ≡ ±1 (mod ℓ)   (characteristic r, ℓ = 2d + 1).

    frob_iter    (a + b)^(r^k) = a^(r^k) + b^(r^k) in characteristic r
    root_fix     f_d(x) = 0, r^k = qℓ + 1 or r^k + 1 = qℓ  ⇒  x^(r^k) = x
  In Q = K[√(x² − 4)]: z + w = x, zw = 1, z^ℓ = 1 (phi_fd, ChebKey.ellth), so z^(r^k) + w^(r^k) = z + w.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LucChar2
import lang.ChebKey
import lang.HasseCM

namespace Cheb

open FTAChain Frobenius

variable {R : Type} (K : DetChain.CRing R)

theorem frob_iter (j : Nat) (hpr : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (a b : R) : ∀ k,
    Frobenius.pw K (K.add a b) ((j + 1 + 1) ^ k) = K.add (Frobenius.pw K a ((j + 1 + 1) ^ k)) (Frobenius.pw K b ((j + 1 + 1) ^ k))
  | 0 => by show K.mul K.one (K.add a b) = K.add (K.mul K.one a) (K.mul K.one b); lib_ring
  | k + 1 => by
    show Frobenius.pw K (K.add a b) ((j + 1 + 1) ^ k * (j + 1 + 1)) = K.add (Frobenius.pw K a ((j + 1 + 1) ^ k * (j + 1 + 1)))
      (Frobenius.pw K b ((j + 1 + 1) ^ k * (j + 1 + 1)))
    rw [← TwoPower.pwpow, ← TwoPower.pwpow, ← TwoPower.pwpow, frob_iter j hpr hp a b k, frob_add K j hpr hp]

theorem pw_qe1 (z : R) (l q : Nat) (hz : Frobenius.pw K z l = K.one) : Frobenius.pw K z (q * l) = K.one := by
  rw [Nat.mul_comm, ← TwoPower.pwpow, hz]; exact TwoPower.pwone K q

theorem root_fix (j d jl : Nat) (hpr : ∀ e, Dv e (j + 1 + 1) → e = 1 ∨ e = j + 1 + 1) (hjd : j + 1 + 1 = 2 * jl + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) (x : R) (hf : fd K x d = K.zero) (k : Nat)
    (hk : (∃ q, (j + 1 + 1) ^ k = q * (2 * d + 1) + 1) ∨ (∃ q, (j + 1 + 1) ^ k + 1 = q * (2 * d + 1))) :
    Frobenius.pw K x ((j + 1 + 1) ^ k) = x := by
  have h2 : K.add (nsm K (jl + 1) K.one) (nsm K (jl + 1) K.one) = K.one := by
    rw [← nsm_add, show jl + 1 + (jl + 1) = (j + 1 + 1) + 1 by rw [hjd]; lib_nat, nsm_add, hp, nsm_one]; lib_ring
  generalize nsm K (jl + 1) K.one = h at h2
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
  rw [hsum, fd_e, hf] at hphi
  have hgeo : geo (Quad.quad K DD) (K.mul h x, h) (2 * d + 1) = (Quad.quad K DD).zero := by
    rw [← hphi]; show (Quad.quad K DD).mul _ (Quad.quad K DD).zero = (Quad.quad K DD).zero; lib_ring
  have hzl := ellth (Quad.quad K DD) _ _ hgeo
  have hpe := frob_iter (Quad.quad K DD) j hpr hpQ (K.mul h x, h) (K.mul h x, K.neg h) k
  rw [hsum, pw_e] at hpe
  generalize ((K.mul h x, h) : R × R) = z at hzw hsum hzl hpe
  generalize ((K.mul h x, K.neg h) : R × R) = w at hzw hsum hpe
  have hwl : Frobenius.pw (Quad.quad K DD) w (2 * d + 1) = (Quad.quad K DD).one := by
    calc _ = (Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) w (2 * d + 1)) (Frobenius.pw (Quad.quad K DD) z (2 * d + 1)) := by
          rw [hzl]; lib_ring
      _ = Frobenius.pw (Quad.quad K DD) ((Quad.quad K DD).mul w z) (2 * d + 1) := (Frobenius.pw_mul _ w z _).symm
      _ = _ := by rw [(Quad.quad K DD).mul_comm, hzw]; exact TwoPower.pwone _ _
  have hfin : (Frobenius.pw K x ((j + 1 + 1) ^ k), K.zero) = (x, K.zero) := by
    rw [hpe, ← hsum]
    rcases hk with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [hq, HasseCM.pw_add', HasseCM.pw_add', pw_qe1 _ z _ q hzl, pw_qe1 _ w _ q hwl]
      show (Quad.quad K DD).add ((Quad.quad K DD).mul _ ((Quad.quad K DD).mul (Quad.quad K DD).one z))
        ((Quad.quad K DD).mul _ ((Quad.quad K DD).mul (Quad.quad K DD).one w)) = _
      lib_ring
    · have ez : Frobenius.pw (Quad.quad K DD) z ((j + 1 + 1) ^ k) = w := by
        calc _ = (Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) z ((j + 1 + 1) ^ k)) ((Quad.quad K DD).mul z w) := by rw [hzw]; lib_ring
          _ = (Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) z ((j + 1 + 1) ^ k + 1)) w := by
              rw [HasseCM.pw_add']; show _ = (Quad.quad K DD).mul ((Quad.quad K DD).mul _ ((Quad.quad K DD).mul (Quad.quad K DD).one z)) w; lib_ring
          _ = w := by rw [hq, pw_qe1 _ z _ q hzl]; lib_ring
      have ew : Frobenius.pw (Quad.quad K DD) w ((j + 1 + 1) ^ k) = z := by
        calc _ = (Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) w ((j + 1 + 1) ^ k)) ((Quad.quad K DD).mul z w) := by rw [hzw]; lib_ring
          _ = (Quad.quad K DD).mul (Frobenius.pw (Quad.quad K DD) w ((j + 1 + 1) ^ k + 1)) z := by
              rw [HasseCM.pw_add']; show _ = (Quad.quad K DD).mul ((Quad.quad K DD).mul _ ((Quad.quad K DD).mul (Quad.quad K DD).one w)) z; lib_ring
          _ = z := by rw [hq, pw_qe1 _ w _ q hwl]; lib_ring
      rw [ez, ew]; lib_ring
  exact congrArg Prod.fst hfin

end Cheb

#print axioms Cheb.frob_iter
#print axioms Cheb.pw_qe1
#print axioms Cheb.root_fix
