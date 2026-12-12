/-
  lang/Two2 — T43, cycle 413: the ring identities for p ≡ −1 (mod 2^e) (Euclid with x ↦ x² − 2).

    it s k        v₀ = s, v_{k+1} = v_k² − 2                     (2cos 2θ = (2cos θ)² − 2)
    it_pw         z·w = 1  ⟹  v_k(z + w) = z^(2^k) + w^(2^k)  and  z^(2^k) w^(2^k) = 1
    ord2          1 + 1 ≠ 0, z^(2^j) = −1, z^N = 1  ⟹  2^(j+1) | N
    root2         z·w = 1, v_k(z + w) = 0  ⟹  z^(2^(k+1)) = −1
  in any commutative ring. Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.ChebNat
import lang.EveryPrime
import lib.Semi

namespace Two2

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

def it (s : R) : Nat → R
  | 0 => s
  | k + 1 => K.add (K.mul (it s k) (it s k)) (K.neg (K.add K.one K.one))

theorem it_pw (z w : R) (h : K.mul z w = K.one) : ∀ k,
    it K (K.add z w) k = K.add (Frobenius.pw K z (2 ^ k)) (Frobenius.pw K w (2 ^ k)) ∧
    K.mul (Frobenius.pw K z (2 ^ k)) (Frobenius.pw K w (2 ^ k)) = K.one
  | 0 => ⟨by show K.add z w = K.add (K.mul K.one z) (K.mul K.one w); lib_ring,
      by show K.mul (K.mul K.one z) (K.mul K.one w) = K.one; exact (show K.mul (K.mul K.one z) (K.mul K.one w) = K.mul z w by lib_ring).trans h⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := it_pw z w h k
    have ez : Frobenius.pw K z (2 ^ (k + 1)) = K.mul (K.mul K.one (Frobenius.pw K z (2 ^ k))) (Frobenius.pw K z (2 ^ k)) := by
      show Frobenius.pw K z (2 ^ k * 2) = _
      rw [← TwoPower.pwpow]; rfl
    have ew : Frobenius.pw K w (2 ^ (k + 1)) = K.mul (K.mul K.one (Frobenius.pw K w (2 ^ k))) (Frobenius.pw K w (2 ^ k)) := by
      show Frobenius.pw K w (2 ^ k * 2) = _
      rw [← TwoPower.pwpow]; rfl
    rw [ez, ew]
    show K.add (K.mul (it K (K.add z w) k) (it K (K.add z w) k)) (K.neg (K.add K.one K.one)) = _ ∧ _
    rw [h1]
    generalize Frobenius.pw K z (2 ^ k) = a at h2
    generalize Frobenius.pw K w (2 ^ k) = b at h2
    constructor
    · calc _ = K.add (K.add (K.mul (K.mul K.one a) a) (K.mul (K.mul K.one b) b))
            (K.mul (K.add K.one K.one) (K.add (K.mul a b) (K.neg K.one))) := by lib_ring
        _ = _ := by rw [h2]; lib_ring
    · calc _ = K.mul (K.mul a b) (K.mul a b) := by lib_ring
        _ = K.one := by rw [h2]; lib_ring

theorem ord2 (h2 : K.add K.one K.one ≠ K.zero) : ∀ j (z : R) (N : Nat),
    Frobenius.pw K z (2 ^ j) = K.neg K.one → Frobenius.pw K z N = K.one → Dv (2 ^ (j + 1)) N
  | j, z, N, hz, hN => by
    rcases EveryPrime.nat_even_odd N with ⟨a, ha⟩ | ⟨a, ha⟩
    · match j, hz with
      | 0, _ => exact ⟨a, by rw [ha]; show 2 * a = a * (1 * 2); rw [Nat.one_mul, Nat.mul_comm]⟩
      | j + 1, hz =>
        have hz' : Frobenius.pw K (Frobenius.pw K z 2) (2 ^ j) = K.neg K.one := by
          rw [TwoPower.pwpow]; show Frobenius.pw K z (2 * 2 ^ j) = _; rw [Nat.mul_comm]; exact hz
        have hN' : Frobenius.pw K (Frobenius.pw K z 2) a = K.one := by rw [TwoPower.pwpow, ← ha]; exact hN
        obtain ⟨r, hr⟩ := ord2 h2 j _ a hz' hN'
        exact ⟨r, by rw [ha, hr]; show 2 * (r * 2 ^ (j + 1)) = r * (2 ^ (j + 1) * 2); generalize 2 ^ (j + 1) = X; lib_nat⟩
    · exfalso
      have e1 : Frobenius.pw K (Frobenius.pw K z N) (2 ^ j) = K.one := by rw [hN, TwoPower.pwone]
      rw [TwoPower.pwpow, Nat.mul_comm, ← TwoPower.pwpow, hz, ha, Cheb.pw_m1] at e1
      exact h2 (by calc K.add K.one K.one = K.add K.one (K.neg (K.neg K.one)) := by lib_ring
                      _ = K.zero := by rw [e1]; lib_ring)

theorem root2 (z w : R) (h : K.mul z w = K.one) (k : Nat) (hv : it K (K.add z w) k = K.zero) :
    Frobenius.pw K z (2 ^ (k + 1)) = K.neg K.one := by
  obtain ⟨h1, h2⟩ := it_pw K z w h k
  rw [hv] at h1
  show Frobenius.pw K z (2 ^ k * 2) = _
  rw [← TwoPower.pwpow]
  show K.mul (K.mul K.one (Frobenius.pw K z (2 ^ k))) (Frobenius.pw K z (2 ^ k)) = _
  generalize Frobenius.pw K z (2 ^ k) = a at h1 h2
  generalize Frobenius.pw K w (2 ^ k) = b at h1 h2
  calc _ = K.add (K.neg (K.mul a b)) (K.mul a (K.add a b)) := by lib_ring
    _ = _ := by rw [h2, ← h1]; lib_ring

end Two2

#print axioms Two2.it_pw
#print axioms Two2.ord2
#print axioms Two2.root2
