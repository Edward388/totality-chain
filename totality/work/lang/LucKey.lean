/-
  lang/LucKey — T43, cycle 494: the Lucas key — r | U_q(s) forces q | (r ∓ 1)/2.

  In a commutative ring with zw = 1, z + w = s and z − w invertible:
    luc_geo     z^k·U_k(s) = z·geo(z², k)            (from (z − w)U_k = z^k − w^k and (z² − 1)geo(z², k) = z^(2k) − 1)
    luc_key     U_q(s) = 0, q prime, (z²)^N = 1  ⟹  q | N  or  q·1 = 0    (ChebKey.key at u = z²)
  With LucRoot (z^(r−1) = 1 or z^(r+1) = 1, N = (r ∓ 1)/2) this is Lucas's law of apparition for primes.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LucU
import lang.ChebKey
import lang.OrdQ

namespace Cheb

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

theorem luc_geo (t : Nat) (z w : R) (hzw : K.mul z w = K.one)
    (hs : K.add z w = K.add (emb K t) (K.add K.one K.one)) (e : R) (he : K.mul (K.add z (K.neg w)) e = K.one) (k : Nat) :
    K.mul (Frobenius.pw K z k) (emb K (lu t k).1) = K.mul z (geo K (K.mul z z) k) := by
  have h1 := (lu_emb K t z w hzw hs k).1
  have h2 := geo_mul K (K.mul z z) k
  have h3 : Frobenius.pw K (K.mul z z) k = K.mul (Frobenius.pw K z k) (Frobenius.pw K z k) := Frobenius.pw_mul K z z k
  have h4 : K.mul (Frobenius.pw K z k) (Frobenius.pw K w k) = K.one := by
    rw [← Frobenius.pw_mul K z w k, hzw]; exact OrdQ.pw_one1 K k
  calc K.mul (Frobenius.pw K z k) (emb K (lu t k).1)
      = K.mul (K.mul (K.add z (K.neg w)) e) (K.mul (Frobenius.pw K z k) (emb K (lu t k).1)) := by rw [he]; lib_ring
    _ = K.mul e (K.mul (Frobenius.pw K z k) (K.mul (K.add z (K.neg w)) (emb K (lu t k).1))) := by lib_ring
    _ = K.mul e (K.mul (Frobenius.pw K z k) (K.add (Frobenius.pw K z k) (K.neg (Frobenius.pw K w k)))) := by rw [h1]
    _ = K.mul e (K.add (K.mul (Frobenius.pw K z k) (Frobenius.pw K z k))
          (K.neg (K.mul (Frobenius.pw K z k) (Frobenius.pw K w k)))) := by lib_ring
    _ = K.mul e (K.add (Frobenius.pw K (K.mul z z) k) (K.neg K.one)) := by rw [h4, h3]
    _ = K.mul e (K.mul (K.add (K.mul z z) (K.neg K.one)) (geo K (K.mul z z) k)) := by rw [h2]
    _ = K.mul e (K.mul (K.add (K.mul z z) (K.neg (K.mul z w))) (geo K (K.mul z z) k)) := by rw [hzw]
    _ = K.mul (K.mul (K.add z (K.neg w)) e) (K.mul z (geo K (K.mul z z) k)) := by lib_ring
    _ = K.mul z (geo K (K.mul z z) k) := by rw [he]; lib_ring

theorem luc_key (t : Nat) (z w : R) (hzw : K.mul z w = K.one)
    (hs : K.add z w = K.add (emb K t) (K.add K.one K.one)) (e : R) (he : K.mul (K.add z (K.neg w)) e = K.one)
    (j : Nat) (hl : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hU : emb K (lu t (j + 1 + 1)).1 = K.zero)
    (N : Nat) (hN : Frobenius.pw K (K.mul z z) N = K.one) :
    Dv (j + 1 + 1) N ∨ geo K K.one (j + 1 + 1) = K.zero := by
  have hg := luc_geo K t z w hzw hs e he (j + 1 + 1)
  rw [hU] at hg
  have hg0 : geo K (K.mul z z) (j + 1 + 1) = K.zero := by
    calc geo K (K.mul z z) (j + 1 + 1) = K.mul (K.mul z w) (geo K (K.mul z z) (j + 1 + 1)) := by rw [hzw]; lib_ring
      _ = K.mul w (K.mul z (geo K (K.mul z z) (j + 1 + 1))) := by lib_ring
      _ = K.mul w (K.mul (Frobenius.pw K z (j + 1 + 1)) K.zero) := by rw [hg]
      _ = K.zero := by lib_ring
  exact key K j hl _ hg0 N hN

end Cheb

#print axioms Cheb.luc_geo
#print axioms Cheb.luc_key
