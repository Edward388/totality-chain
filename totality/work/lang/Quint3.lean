/-
  lang/Quint3 — T49, cycle 750 (ℓ = 5 symbol project, step 3): ζ^q by q mod 5 and the explicit Frobenius on 𝔽_q[ζ₅].
    zp1 … zp4, z5       ζ^r as explicit tuples, ζ⁵ = 1
    zz_*                ζ^a ζ^b = ζ^(a+b mod 5) for the needed pairs
    scz1 … scz4         a·ζ^k as explicit tuples
    pw_add5, zt_mod     ζ^(5m + r) = ζ^r
    lin_1 … lin_4       a₀ + a₁ζ^r + a₂ζ^(2r) + a₃ζ^(3r) as an explicit tuple
    frob5_1 … frob5_4   q = 5m + r prime: (a₀, a₁, a₂, a₃)^q is the identity (r = 1) or the Galois action ζ ↦ ζ^r
  Small component identities (generated, scratchpad c5gen.py), closed by lib_ring (split from a 25 GB single version).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Quint2

namespace Quint3

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius Quint2

section Gen
variable {R : Type} (K : DetChain.CRing R)

def Zk : Nat → R × R × R × R
  | 0 => (K.one, K.zero, K.zero, K.zero)
  | 1 => (K.zero, K.one, K.zero, K.zero)
  | 2 => (K.zero, K.zero, K.one, K.zero)
  | 3 => (K.zero, K.zero, K.zero, K.one)
  | _ => (K.neg K.one, K.neg K.one, K.neg K.one, K.neg K.one)

theorem zp1 : pw (Cyclo5.cyc5 K) (zt K) 1 = (K.zero, K.one, K.zero, K.zero) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul K.one K.zero) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) (K.mul K.zero K.zero)) = K.one
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.one K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) = K.zero
    lib_ring

theorem zp2 : pw (Cyclo5.cyc5 K) (zt K) 2 = (K.zero, K.zero, K.one, K.zero) := by
  show (Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 1) (zt K) = _
  rw [zp1]
  apply Prod.ext
  · show (K.add (K.add (K.mul K.zero K.zero) (K.neg (K.add (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) (K.neg (K.add (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) (K.mul K.zero K.zero)) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.one)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) = K.one
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul K.zero K.one)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) = K.zero
    lib_ring

theorem zp3 : pw (Cyclo5.cyc5 K) (zt K) 3 = (K.zero, K.zero, K.zero, K.one) := by
  show (Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 2) (zt K) = _
  rw [zp2]
  apply Prod.ext
  · show (K.add (K.add (K.mul K.zero K.zero) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul K.zero K.one)))) (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul K.zero K.one)))) (K.mul K.zero K.zero)) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.one K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul K.zero K.one)))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.one K.one)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul K.zero K.one)))) = K.one
    lib_ring

theorem zp4 : pw (Cyclo5.cyc5 K) (zt K) 4 = ((K.neg K.one), (K.neg K.one), (K.neg K.one), (K.neg K.one)) := by
  show (Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 3) (zt K) = _
  rw [zp3]
  apply Prod.ext
  · show (K.add (K.add (K.mul K.zero K.zero) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.one K.one)))) (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero))) = (K.neg K.one)
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.one K.one)))) (K.mul K.one K.zero)) = (K.neg K.one)
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.one K.one)))) = (K.neg K.one)
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)) (K.mul K.one K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.one K.one)))) = (K.neg K.one)
    lib_ring

theorem z5 : pw (Cyclo5.cyc5 K) (zt K) 5 = (K.one, K.zero, K.zero, K.zero) := by
  show (Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 4) (zt K) = _
  rw [zp4]
  apply Prod.ext
  · show (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.neg (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.zero)) (K.mul (K.neg K.one) K.one)))) (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.zero))) = K.one
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul (K.neg K.one) K.one) (K.mul (K.neg K.one) K.zero)) (K.neg (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.zero)) (K.mul (K.neg K.one) K.one)))) (K.mul (K.neg K.one) K.zero)) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.one)) (K.mul (K.neg K.one) K.zero)) (K.neg (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.zero)) (K.mul (K.neg K.one) K.one)))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.zero)) (K.mul (K.neg K.one) K.one)) (K.mul (K.neg K.one) K.zero)) (K.neg (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.zero)) (K.mul (K.neg K.one) K.one)))) = K.zero
    lib_ring

theorem zz11 : (Cyclo5.cyc5 K).mul (K.zero, K.one, K.zero, K.zero) (K.zero, K.one, K.zero, K.zero) = (K.zero, K.zero, K.one, K.zero) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul K.zero K.zero) (K.neg (K.add (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) (K.neg (K.add (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) (K.mul K.zero K.zero)) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.one)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) = K.one
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul K.zero K.one)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) = K.zero
    lib_ring

theorem zz13 : (Cyclo5.cyc5 K).mul (K.zero, K.one, K.zero, K.zero) (K.zero, K.zero, K.zero, K.one) = ((K.neg K.one), (K.neg K.one), (K.neg K.one), (K.neg K.one)) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul K.zero K.zero) (K.neg (K.add (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)))) (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero))) = (K.neg K.one)
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.neg (K.add (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)))) (K.mul K.zero K.one)) = (K.neg K.one)
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)))) = (K.neg K.one)
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)))) = (K.neg K.one)
    lib_ring

theorem zz21 : (Cyclo5.cyc5 K).mul (K.zero, K.zero, K.one, K.zero) (K.zero, K.one, K.zero, K.zero) = (K.zero, K.zero, K.zero, K.one) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul K.zero K.zero) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul K.zero K.one)))) (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul K.zero K.one)))) (K.mul K.zero K.zero)) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.one K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul K.zero K.one)))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.one K.one)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) (K.mul K.zero K.one)))) = K.one
    lib_ring

theorem zz22 : (Cyclo5.cyc5 K).mul (K.zero, K.zero, K.one, K.zero) (K.zero, K.zero, K.one, K.zero) = ((K.neg K.one), (K.neg K.one), (K.neg K.one), (K.neg K.one)) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul K.zero K.zero) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.one)) (K.mul K.zero K.zero)))) (K.add (K.mul K.one K.zero) (K.mul K.zero K.one))) = (K.neg K.one)
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.one)) (K.mul K.zero K.zero)))) (K.mul K.zero K.zero)) = (K.neg K.one)
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.one K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.one)) (K.mul K.zero K.zero)))) = (K.neg K.one)
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.one K.zero)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.one K.one)) (K.mul K.zero K.zero)))) = (K.neg K.one)
    lib_ring

theorem zz33 : (Cyclo5.cyc5 K).mul (K.zero, K.zero, K.zero, K.one) (K.zero, K.zero, K.zero, K.one) = (K.zero, K.one, K.zero, K.zero) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul K.zero K.zero) (K.neg (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.one K.zero)))) (K.add (K.mul K.zero K.one) (K.mul K.one K.zero))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.one K.zero)))) (K.mul K.one K.one)) = K.one
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.one K.zero)))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)) (K.mul K.one K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.one K.zero)))) = K.zero
    lib_ring

theorem zz34 : (Cyclo5.cyc5 K).mul (K.zero, K.zero, K.zero, K.one) ((K.neg K.one), (K.neg K.one), (K.neg K.one), (K.neg K.one)) = (K.zero, K.zero, K.one, K.zero) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.neg (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.one (K.neg K.one))))) (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.one (K.neg K.one)))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.neg (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.one (K.neg K.one))))) (K.mul K.one (K.neg K.one))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.zero (K.neg K.one))) (K.neg (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.one (K.neg K.one))))) = K.one
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.zero (K.neg K.one))) (K.mul K.one (K.neg K.one))) (K.neg (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.one (K.neg K.one))))) = K.zero
    lib_ring

theorem zz42 : (Cyclo5.cyc5 K).mul ((K.neg K.one), (K.neg K.one), (K.neg K.one), (K.neg K.one)) (K.zero, K.zero, K.one, K.zero) = (K.zero, K.one, K.zero, K.zero) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.neg (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.one)) (K.mul (K.neg K.one) K.zero)))) (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.one))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.zero)) (K.neg (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.one)) (K.mul (K.neg K.one) K.zero)))) (K.mul (K.neg K.one) K.zero)) = K.one
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul (K.neg K.one) K.one) (K.mul (K.neg K.one) K.zero)) (K.mul (K.neg K.one) K.zero)) (K.neg (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.one)) (K.mul (K.neg K.one) K.zero)))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.one)) (K.mul (K.neg K.one) K.zero)) (K.mul (K.neg K.one) K.zero)) (K.neg (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul (K.neg K.one) K.one)) (K.mul (K.neg K.one) K.zero)))) = K.zero
    lib_ring

theorem zz44 : (Cyclo5.cyc5 K).mul ((K.neg K.one), (K.neg K.one), (K.neg K.one), (K.neg K.one)) ((K.neg K.one), (K.neg K.one), (K.neg K.one), (K.neg K.one)) = (K.zero, K.zero, K.zero, K.one) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.neg (K.add (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.mul (K.neg K.one) (K.neg K.one))) (K.mul (K.neg K.one) (K.neg K.one))))) (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.mul (K.neg K.one) (K.neg K.one)))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.mul (K.neg K.one) (K.neg K.one))) (K.neg (K.add (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.mul (K.neg K.one) (K.neg K.one))) (K.mul (K.neg K.one) (K.neg K.one))))) (K.mul (K.neg K.one) (K.neg K.one))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.mul (K.neg K.one) (K.neg K.one))) (K.mul (K.neg K.one) (K.neg K.one))) (K.neg (K.add (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.mul (K.neg K.one) (K.neg K.one))) (K.mul (K.neg K.one) (K.neg K.one))))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.mul (K.neg K.one) (K.neg K.one))) (K.mul (K.neg K.one) (K.neg K.one))) (K.mul (K.neg K.one) (K.neg K.one))) (K.neg (K.add (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.mul (K.neg K.one) (K.neg K.one))) (K.mul (K.neg K.one) (K.neg K.one))))) = K.one
    lib_ring

theorem scz1 (a : R) : (Cyclo5.cyc5 K).mul (sc5 K a) (K.zero, K.one, K.zero, K.zero) = (K.zero, a, K.zero, K.zero) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul a K.zero) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul a K.one) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) (K.mul K.zero K.zero)) = a
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul a K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul a K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.one)))) = K.zero
    lib_ring

theorem scz2 (a : R) : (Cyclo5.cyc5 K).mul (sc5 K a) (K.zero, K.zero, K.one, K.zero) = (K.zero, K.zero, a, K.zero) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul a K.zero) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)))) (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul a K.zero) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)))) (K.mul K.zero K.zero)) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul a K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)))) = a
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul a K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) (K.mul K.zero K.zero)))) = K.zero
    lib_ring

theorem scz3 (a : R) : (Cyclo5.cyc5 K).mul (sc5 K a) (K.zero, K.zero, K.zero, K.one) = (K.zero, K.zero, K.zero, a) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul a K.zero) (K.neg (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)))) (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul a K.zero) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)))) (K.mul K.zero K.one)) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul a K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul a K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)) (K.neg (K.add (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)))) = a
    lib_ring

theorem scz4 (a : R) : (Cyclo5.cyc5 K).mul (sc5 K a) ((K.neg K.one), (K.neg K.one), (K.neg K.one), (K.neg K.one)) = ((K.neg a), (K.neg a), (K.neg a), (K.neg a)) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul a (K.neg K.one)) (K.neg (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.zero (K.neg K.one))))) (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one)))) = (K.neg a)
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul a (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.neg (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.zero (K.neg K.one))))) (K.mul K.zero (K.neg K.one))) = (K.neg a)
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul a (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.zero (K.neg K.one))) (K.neg (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.zero (K.neg K.one))))) = (K.neg a)
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul a (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.zero (K.neg K.one))) (K.mul K.zero (K.neg K.one))) (K.neg (K.add (K.add (K.mul K.zero (K.neg K.one)) (K.mul K.zero (K.neg K.one))) (K.mul K.zero (K.neg K.one))))) = (K.neg a)
    lib_ring

theorem pw_add5 {S : Type} (G : DetChain.CRing S) (x : S) (a : Nat) : ∀ b, pw G x (a + b) = G.mul (pw G x a) (pw G x b)
  | 0 => by show pw G x a = G.mul (pw G x a) G.one; rw [G.mul_comm, G.one_mul]
  | b + 1 => by
    show G.mul (pw G x (a + b)) x = G.mul (pw G x a) (G.mul (pw G x b) x)
    rw [pw_add5 G x a b, G.mul_assoc]

theorem zt_mod (m r : Nat) : pw (Cyclo5.cyc5 K) (zt K) (5 * m + r) = pw (Cyclo5.cyc5 K) (zt K) r := by
  rw [pw_add5, CubicRecip.pw_mul_split, z5]
  exact (congrArg (fun t => (Cyclo5.cyc5 K).mul t (pw (Cyclo5.cyc5 K) (zt K) r))
    (CubicChar.pw_one'' (Cyclo5.cyc5 K) m)).trans ((Cyclo5.cyc5 K).one_mul _)

theorem lin_1 (a0 a1 a2 a3 : R) :
    (Cyclo5.cyc5 K).add ((Cyclo5.cyc5 K).add ((Cyclo5.cyc5 K).add (sc5 K a0) ((Cyclo5.cyc5 K).mul (sc5 K a1) (pw (Cyclo5.cyc5 K) (zt K) 1))) ((Cyclo5.cyc5 K).mul (sc5 K a2) ((Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 1) (pw (Cyclo5.cyc5 K) (zt K) 1))))
      ((Cyclo5.cyc5 K).mul (sc5 K a3) ((Cyclo5.cyc5 K).mul ((Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 1) (pw (Cyclo5.cyc5 K) (zt K) 1)) (pw (Cyclo5.cyc5 K) (zt K) 1))) = (a0, a1, a2, a3) := by
  rw [zp1, zz11, zz21, scz1, scz2, scz3]
  apply Prod.ext
  · show (K.add (K.add (K.add a0 K.zero) K.zero) K.zero) = a0
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add K.zero a1) K.zero) K.zero) = a1
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add K.zero K.zero) a2) K.zero) = a2
    lib_ring
  · show (K.add (K.add (K.add K.zero K.zero) K.zero) a3) = a3
    lib_ring

theorem lin_2 (a0 a1 a2 a3 : R) :
    (Cyclo5.cyc5 K).add ((Cyclo5.cyc5 K).add ((Cyclo5.cyc5 K).add (sc5 K a0) ((Cyclo5.cyc5 K).mul (sc5 K a1) (pw (Cyclo5.cyc5 K) (zt K) 2))) ((Cyclo5.cyc5 K).mul (sc5 K a2) ((Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 2) (pw (Cyclo5.cyc5 K) (zt K) 2))))
      ((Cyclo5.cyc5 K).mul (sc5 K a3) ((Cyclo5.cyc5 K).mul ((Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 2) (pw (Cyclo5.cyc5 K) (zt K) 2)) (pw (Cyclo5.cyc5 K) (zt K) 2))) = ((K.add a0 (K.neg a2)), (K.add (K.neg a2) a3), (K.add a1 (K.neg a2)), (K.neg a2)) := by
  rw [zp2, zz22, zz42, scz2, scz4, scz1]
  apply Prod.ext
  · show (K.add (K.add (K.add a0 K.zero) (K.neg a2)) K.zero) = (K.add a0 (K.neg a2))
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add K.zero K.zero) (K.neg a2)) a3) = (K.add (K.neg a2) a3)
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add K.zero a1) (K.neg a2)) K.zero) = (K.add a1 (K.neg a2))
    lib_ring
  · show (K.add (K.add (K.add K.zero K.zero) (K.neg a2)) K.zero) = (K.neg a2)
    lib_ring

theorem lin_3 (a0 a1 a2 a3 : R) :
    (Cyclo5.cyc5 K).add ((Cyclo5.cyc5 K).add ((Cyclo5.cyc5 K).add (sc5 K a0) ((Cyclo5.cyc5 K).mul (sc5 K a1) (pw (Cyclo5.cyc5 K) (zt K) 3))) ((Cyclo5.cyc5 K).mul (sc5 K a2) ((Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 3) (pw (Cyclo5.cyc5 K) (zt K) 3))))
      ((Cyclo5.cyc5 K).mul (sc5 K a3) ((Cyclo5.cyc5 K).mul ((Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 3) (pw (Cyclo5.cyc5 K) (zt K) 3)) (pw (Cyclo5.cyc5 K) (zt K) 3))) = ((K.add a0 (K.neg a3)), (K.add a2 (K.neg a3)), (K.neg a3), (K.add a1 (K.neg a3))) := by
  rw [zp3, zz33, zz13, scz3, scz1, scz4]
  apply Prod.ext
  · show (K.add (K.add (K.add a0 K.zero) K.zero) (K.neg a3)) = (K.add a0 (K.neg a3))
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add K.zero K.zero) a2) (K.neg a3)) = (K.add a2 (K.neg a3))
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add K.zero K.zero) K.zero) (K.neg a3)) = (K.neg a3)
    lib_ring
  · show (K.add (K.add (K.add K.zero a1) K.zero) (K.neg a3)) = (K.add a1 (K.neg a3))
    lib_ring

theorem lin_4 (a0 a1 a2 a3 : R) :
    (Cyclo5.cyc5 K).add ((Cyclo5.cyc5 K).add ((Cyclo5.cyc5 K).add (sc5 K a0) ((Cyclo5.cyc5 K).mul (sc5 K a1) (pw (Cyclo5.cyc5 K) (zt K) 4))) ((Cyclo5.cyc5 K).mul (sc5 K a2) ((Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 4) (pw (Cyclo5.cyc5 K) (zt K) 4))))
      ((Cyclo5.cyc5 K).mul (sc5 K a3) ((Cyclo5.cyc5 K).mul ((Cyclo5.cyc5 K).mul (pw (Cyclo5.cyc5 K) (zt K) 4) (pw (Cyclo5.cyc5 K) (zt K) 4)) (pw (Cyclo5.cyc5 K) (zt K) 4))) = ((K.add a0 (K.neg a1)), (K.neg a1), (K.add (K.neg a1) a3), (K.add (K.neg a1) a2)) := by
  rw [zp4, zz44, zz34, scz4, scz3, scz2]
  apply Prod.ext
  · show (K.add (K.add (K.add a0 (K.neg a1)) K.zero) K.zero) = (K.add a0 (K.neg a1))
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add K.zero (K.neg a1)) K.zero) K.zero) = (K.neg a1)
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add K.zero (K.neg a1)) K.zero) a3) = (K.add (K.neg a1) a3)
    lib_ring
  · show (K.add (K.add (K.add K.zero (K.neg a1)) a2) K.zero) = (K.add (K.neg a1) a2)
    lib_ring

end Gen

section Fq
variable (j : Nat)

theorem frob5_1 (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (m : Nat) (hm : j + 1 + 1 = 5 * m + 1) (a0 a1 a2 a3 : Zp (j + 1)) :
    pw (Cyclo5.cyc5 (ring (j + 1))) ((a0, a1, a2, a3) : Zp (j + 1) × Zp (j + 1) × Zp (j + 1) × Zp (j + 1)) (j + 1 + 1) = (a0, a1, a2, a3) := by
  rw [frob5 j hq, Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) (zt (ring (j + 1))) (zt (ring (j + 1))), Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) ((Cyclo5.cyc5 (ring (j + 1))).mul (zt (ring (j + 1))) (zt (ring (j + 1)))) (zt (ring (j + 1))), Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) (zt (ring (j + 1))) (zt (ring (j + 1))), hm, zt_mod]
  exact lin_1 (ring (j + 1)) a0 a1 a2 a3

theorem frob5_2 (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (m : Nat) (hm : j + 1 + 1 = 5 * m + 2) (a0 a1 a2 a3 : Zp (j + 1)) :
    pw (Cyclo5.cyc5 (ring (j + 1))) ((a0, a1, a2, a3) : Zp (j + 1) × Zp (j + 1) × Zp (j + 1) × Zp (j + 1)) (j + 1 + 1) = (((ring (j + 1)).add a0 ((ring (j + 1)).neg a2)), ((ring (j + 1)).add ((ring (j + 1)).neg a2) a3), ((ring (j + 1)).add a1 ((ring (j + 1)).neg a2)), ((ring (j + 1)).neg a2)) := by
  rw [frob5 j hq, Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) (zt (ring (j + 1))) (zt (ring (j + 1))), Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) ((Cyclo5.cyc5 (ring (j + 1))).mul (zt (ring (j + 1))) (zt (ring (j + 1)))) (zt (ring (j + 1))), Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) (zt (ring (j + 1))) (zt (ring (j + 1))), hm, zt_mod]
  exact lin_2 (ring (j + 1)) a0 a1 a2 a3

theorem frob5_3 (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (m : Nat) (hm : j + 1 + 1 = 5 * m + 3) (a0 a1 a2 a3 : Zp (j + 1)) :
    pw (Cyclo5.cyc5 (ring (j + 1))) ((a0, a1, a2, a3) : Zp (j + 1) × Zp (j + 1) × Zp (j + 1) × Zp (j + 1)) (j + 1 + 1) = (((ring (j + 1)).add a0 ((ring (j + 1)).neg a3)), ((ring (j + 1)).add a2 ((ring (j + 1)).neg a3)), ((ring (j + 1)).neg a3), ((ring (j + 1)).add a1 ((ring (j + 1)).neg a3))) := by
  rw [frob5 j hq, Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) (zt (ring (j + 1))) (zt (ring (j + 1))), Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) ((Cyclo5.cyc5 (ring (j + 1))).mul (zt (ring (j + 1))) (zt (ring (j + 1)))) (zt (ring (j + 1))), Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) (zt (ring (j + 1))) (zt (ring (j + 1))), hm, zt_mod]
  exact lin_3 (ring (j + 1)) a0 a1 a2 a3

theorem frob5_4 (hq : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (m : Nat) (hm : j + 1 + 1 = 5 * m + 4) (a0 a1 a2 a3 : Zp (j + 1)) :
    pw (Cyclo5.cyc5 (ring (j + 1))) ((a0, a1, a2, a3) : Zp (j + 1) × Zp (j + 1) × Zp (j + 1) × Zp (j + 1)) (j + 1 + 1) = (((ring (j + 1)).add a0 ((ring (j + 1)).neg a1)), ((ring (j + 1)).neg a1), ((ring (j + 1)).add ((ring (j + 1)).neg a1) a3), ((ring (j + 1)).add ((ring (j + 1)).neg a1) a2)) := by
  rw [frob5 j hq, Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) (zt (ring (j + 1))) (zt (ring (j + 1))), Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) ((Cyclo5.cyc5 (ring (j + 1))).mul (zt (ring (j + 1))) (zt (ring (j + 1)))) (zt (ring (j + 1))), Frobenius.pw_mul (Cyclo5.cyc5 (ring (j + 1))) (zt (ring (j + 1))) (zt (ring (j + 1))), hm, zt_mod]
  exact lin_4 (ring (j + 1)) a0 a1 a2 a3

end Fq

end Quint3

#print axioms Quint3.Zk
#print axioms Quint3.zp1
#print axioms Quint3.zp2
#print axioms Quint3.zp3
#print axioms Quint3.zp4
#print axioms Quint3.z5
#print axioms Quint3.zz11
#print axioms Quint3.zz13
#print axioms Quint3.zz21
#print axioms Quint3.zz22
#print axioms Quint3.zz33
#print axioms Quint3.zz34
#print axioms Quint3.zz42
#print axioms Quint3.zz44
#print axioms Quint3.scz1
#print axioms Quint3.scz2
#print axioms Quint3.scz3
#print axioms Quint3.scz4
#print axioms Quint3.pw_add5
#print axioms Quint3.zt_mod
#print axioms Quint3.lin_1
#print axioms Quint3.lin_2
#print axioms Quint3.lin_3
#print axioms Quint3.lin_4
#print axioms Quint3.frob5_1
#print axioms Quint3.frob5_2
#print axioms Quint3.frob5_3
#print axioms Quint3.frob5_4
