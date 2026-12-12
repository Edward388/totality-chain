/-
  lang/Iso11b — T51 / G4 (b2), step (E1b-i): **for every prime p = 2m + 3 with −11 ≠ 0 in 𝔽_p there are u, v with
  p | u² + v² + v + 3**, i.e. the quaternion x = u + (v + θ)j of Λ = O + Oj (Quat11M) has p | N x and x ∉ pΛ.
    io_add, io_mul   n ↦ n · 1 is additive and multiplicative into ℤ/p
    io3              3 · 1 = 1 + 1 + 1
    zero_div         ∃ u v, p | u·u + (v·v + v + 3)    (Iso11.conic_exists at (a, b, c) = (−1, −1, −3), then values)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Iso11
import lang.Teich

namespace Iso11b

open FTAChain ZMod YMChain FiniteRecChain

variable (m : Nat)

theorem io_add (s t : Nat) : (Frobenius.nsm (ring (2 * m + 1 + 1)) (s + t) (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).add (Frobenius.nsm (ring (2 * m + 1 + 1)) (s) (ring (2 * m + 1 + 1)).one) (Frobenius.nsm (ring (2 * m + 1 + 1)) (t) (ring (2 * m + 1 + 1)).one) :=
  Frobenius.nsm_add (ring (2 * m + 1 + 1)) s t (ring (2 * m + 1 + 1)).one

theorem io_mul (s t : Nat) : (Frobenius.nsm (ring (2 * m + 1 + 1)) (s * t) (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).mul (Frobenius.nsm (ring (2 * m + 1 + 1)) (s) (ring (2 * m + 1 + 1)).one) (Frobenius.nsm (ring (2 * m + 1 + 1)) (t) (ring (2 * m + 1 + 1)).one) :=
  (Frobenius.nsm_mul_nat (ring (2 * m + 1 + 1)) s (ring (2 * m + 1 + 1)).one t).trans
    ((Teich.nsm_one_mul (ring (2 * m + 1 + 1)) t (Frobenius.nsm (ring (2 * m + 1 + 1)) (s) (ring (2 * m + 1 + 1)).one)).trans ((ring (2 * m + 1 + 1)).mul_comm _ _))

theorem io3 : (Frobenius.nsm (ring (2 * m + 1 + 1)) (3) (ring (2 * m + 1 + 1)).one) = ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) := by
  show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one = ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one)
  lib_ring

theorem neg_one_ne : (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero := fun e => PowerSum.one_ne_zero' (2 * m + 1) (by
  calc (ring (2 * m + 1 + 1)).one = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).zero := by rw [e]
    _ = (ring (2 * m + 1 + 1)).zero := by lib_ring)

/-- **p | u² + v² + v + 3 for some u, v** (p = 2m + 3 prime, −11 ≠ 0 mod p). -/
theorem zero_div (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one))))) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ u v : Nat, Dv (2 * m + 1 + 1 + 1) (u * u + (v * v + v + 3)) := by
  match Iso11.conic_exists m hpr ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one)) (neg_one_ne m) hD with
  | ⟨x, y, h⟩ =>
    have e : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one))) = (ring (2 * m + 1 + 1)).zero := by
      rw [h]; lib_ring
    have ex := ZMod.every_elem (2 * m + 1 + 1) x
    have ey := ZMod.every_elem (2 * m + 1 + 1) y
    have hN : (Frobenius.nsm (ring (2 * m + 1 + 1)) (y.val * y.val + (x.val * x.val + x.val + 3)) (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero := by
      rw [io_add, io_mul, io_add, io_add, io_mul, io3, ex, ey]
      calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) (ring (2 * m + 1 + 1)).one))) := by lib_ring
        _ = (ring (2 * m + 1 + 1)).zero := e
    exact ⟨y.val, x.val, ZMod.md_zero_dv (2 * m + 1 + 1) _
      ((ZMod.nsm_one_val (2 * m + 1 + 1) _).symm.trans (congrArg Subtype.val hN))⟩

end Iso11b

#print axioms Iso11b.io_add
#print axioms Iso11b.io_mul
#print axioms Iso11b.io3
#print axioms Iso11b.neg_one_ne
#print axioms Iso11b.zero_div
