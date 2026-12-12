/-
  lang/LucModQ — T43, cycle 529: F(2 + mt) ≡ ℓ² (mod q) for every q | t, and F as a natural number.

    C_two, fd_two    C_k(2) = 2, f_d(2) = 2d + 1 = ℓ
    modq             q | t ⇒ emb N = emb (ℓ²) in ℤ/q        (x = 2 + t(m + i) ≡ 2)
    natF             A² + B² = Int.ofNat N for N = |A|² + |B|²
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.LucModL
import lang.GaussEuclid

namespace Cheb

open FTAChain ZMod LibRing LibInt

section G
variable {R : Type} (K : DetChain.CRing R)

theorem C_two : ∀ k, C K (K.add K.one K.one) k = K.add K.one K.one ∧ C K (K.add K.one K.one) (k + 1) = K.add K.one K.one
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := C_two k
    refine ⟨h1, ?_⟩
    show K.add (K.mul (K.add K.one K.one) (C K (K.add K.one K.one) (k + 1))) (K.neg (C K (K.add K.one K.one) k)) = _
    rw [h0, h1]; lib_ring

theorem fd_two : ∀ d, fd K (K.add K.one K.one) d = emb K (2 * d + 1)
  | 0 => by show K.one = K.add K.zero K.one; lib_ring
  | d + 1 => by
    show K.add (fd K (K.add K.one K.one) d) (C K (K.add K.one K.one) (d + 1)) = K.add (K.add (emb K (2 * d + 1)) K.one) K.one
    rw [fd_two d, (C_two K d).2]; lib_ring

theorem c_fd_e (a : R) (d : Nat) : fd (Cyclo4.cyc4 K) (a, K.zero) d = (fd K a d, K.zero) :=
  (fd_map K (Cyclo4.cyc4 K) (fun x => (x, K.zero)) (fun x y => (Prod.ext rfl (show K.zero = K.add K.zero K.zero by lib_ring)))
    (fun x y => (c_mul_e K x y).symm) (fun x => Prod.ext rfl (show K.zero = K.neg K.zero by lib_ring)) rfl a d).symm
end G

theorem modq (q' m t d N : Nat) (hqt : Dv (q' + 1) t)
    (hN : (fd (Cyclo4.cyc4 intR) (Int.ofNat (2 + m * t), Int.ofNat t) d).1 * (fd (Cyclo4.cyc4 intR) (Int.ofNat (2 + m * t), Int.ofNat t) d).1 +
      (fd (Cyclo4.cyc4 intR) (Int.ofNat (2 + m * t), Int.ofNat t) d).2 * (fd (Cyclo4.cyc4 intR) (Int.ofNat (2 + m * t), Int.ofNat t) d).2 = Int.ofNat N) :
    emb (ring q') N = emb (ring q') ((2 * d + 1) * (2 * d + 1)) := by
  rw [val_sum q' (2 + m * t) t d N hN]
  have h0 : emb (ring q') t = (ring q').zero := emb_dv q' t hqt
  have h2 : emb (ring q') (2 + m * t) = (ring q').add (ring q').one (ring q').one := by
    rw [emb_add, emb_mul, h0]
    show (ring q').add ((ring q').add ((ring q').add (ring q').zero (ring q').one) (ring q').one) ((ring q').mul _ (ring q').zero) = _
    lib_ring
  rw [h0, h2, c_fd_e, fd_two, emb_mul]
  show (ring q').add ((ring q').mul (emb (ring q') (2 * d + 1)) (emb (ring q') (2 * d + 1))) ((ring q').mul (ring q').zero (ring q').zero) = _
  lib_ring

theorem natF (A B : Int) : ∃ N : Nat, A * A + B * B = Int.ofNat N :=
  ⟨Int.natAbs A * Int.natAbs A + Int.natAbs B * Int.natAbs B, by
    show A * A + B * B = Int.ofNat (Int.natAbs A * Int.natAbs A) + Int.ofNat (Int.natAbs B * Int.natAbs B)
    rw [GaussEuclid.nas, GaussEuclid.nas]⟩

end Cheb

#print axioms Cheb.C_two
#print axioms Cheb.fd_two
#print axioms Cheb.c_fd_e
#print axioms Cheb.modq
#print axioms Cheb.natF
