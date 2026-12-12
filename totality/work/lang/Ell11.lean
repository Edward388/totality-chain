/-
  lang/Ell11 — T43: Dirichlet for p ≡ −1 (mod 11), part 1 (ring-theoretic tools), generated.
    phi        z·w = 1, f = minimal polynomial of 2cos(2π/11)  ⟹  z^5 f(z + w) = Φ_11(z)
    ellth      Φ_11(z) = 0  ⟹  z^11 = 1
    at_one     Φ_11(z) = 0, z = 1  ⟹  11 = 0
    one_of     z^11 = 1, z^r = 1, r·a = 11b + 1  ⟹  z = 1
    key        Φ_11(z) = 0, z^N = 1  ⟹  11 | N or 11 = 0
  f(X) = 1·X^5 + 1·X^4 + -4·X^3 + -3·X^2 + 3·X^1 + 1·X^0.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Order
import lang.TwoPower
import lib.RingTac

namespace Ell11

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

theorem phi (u v : R) (huv : K.mul u v = K.one) :
    K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.add (u) (v)) (K.add (u) (v))) (K.add (u) (v))) (K.add (u) (v))) (K.add (u) (v))) (K.mul (K.mul (K.mul (K.add (u) (v)) (K.add (u) (v))) (K.add (u) (v))) (K.add (u) (v)))) (K.neg (K.mul (K.add (K.add (K.add (K.one) (K.one)) (K.one)) (K.one)) (K.mul (K.mul (K.add (u) (v)) (K.add (u) (v))) (K.add (u) (v)))))) (K.neg (K.mul (K.add (K.add (K.one) (K.one)) (K.one)) (K.mul (K.add (u) (v)) (K.add (u) (v)))))) (K.mul (K.add (K.add (K.one) (K.one)) (K.one)) (K.add (u) (v)))) (K.one)) = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.one) (u)) (K.mul (u) (u))) (K.mul (K.mul (u) (u)) (u))) (K.mul (K.mul (K.mul (u) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u)) := by
  calc _ = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.one) (u)) (K.mul (u) (u))) (K.mul (K.mul (u) (u)) (u))) (K.mul (K.mul (K.mul (u) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.add (K.add (K.add (K.add (K.one) (K.add (u) (K.mul v (u)))) (K.add (K.mul u (u)) (K.add (K.mul v (K.mul u (u))) (K.mul v (K.mul v (K.mul u (u))))))) (K.add (K.add (K.mul u (K.mul u (u))) (K.add (K.mul v (K.mul u (K.mul u (u)))) (K.mul v (K.mul v (K.mul u (K.mul u (u))))))) (K.add (K.mul v (K.mul v (K.mul v (K.mul u (K.mul u (u)))))) (K.add (K.mul u (K.mul u (K.mul u (u)))) (K.mul v (K.mul u (K.mul u (K.mul u (u))))))))) (K.add (K.add (K.add (K.mul v (K.mul v (K.mul u (K.mul u (K.mul u (u)))))) (K.add (K.mul v (K.mul v (K.mul v (K.mul u (K.mul u (K.mul u (u))))))) (K.mul v (K.mul v (K.mul v (K.mul v (K.mul u (K.mul u (K.mul u (u)))))))))) (K.add (K.neg (K.mul (K.add K.one K.one) (K.mul v (K.mul u (K.mul u (K.mul u (K.mul u (u)))))))) (K.add (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul v (K.mul v (K.mul u (K.mul u (K.mul u (K.mul u (u)))))))) (K.mul (K.add K.one (K.mul (K.add K.one K.one) (K.add K.one K.one))) (K.mul v (K.mul v (K.mul v (K.mul u (K.mul u (K.mul u (K.mul u (u)))))))))))) (K.add (K.add (K.neg (K.mul (K.add K.one K.one) (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u (u)))))))) (K.add (K.mul (K.mul (K.add K.one K.one) (K.add K.one (K.add K.one K.one))) (K.mul v (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u (u)))))))) (K.mul (K.mul (K.add K.one K.one) (K.add K.one (K.mul (K.add K.one K.one) (K.add K.one K.one)))) (K.mul v (K.mul v (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u (u))))))))))) (K.add (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u (u)))))))) (K.add (K.mul (K.mul (K.add K.one K.one) (K.add K.one (K.mul (K.add K.one K.one) (K.add K.one K.one)))) (K.mul v (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u (u))))))))) (K.mul (K.add K.one (K.mul (K.add K.one K.one) (K.add K.one K.one))) (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u (u)))))))))))))) (K.add (K.mul u v) (K.neg K.one))) := by lib_ring
    _ = _ := by rw [huv]; lib_ring

theorem ellth (u : R) (h : K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.one) (u)) (K.mul (u) (u))) (K.mul (K.mul (u) (u)) (u))) (K.mul (K.mul (K.mul (u) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u)) = K.zero) : Frobenius.pw K u 11 = K.one := by
  show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.one) u) u) u) u) u) u) u) u) u) u) u = K.one
  calc _ = K.add (K.mul (K.add u (K.neg K.one)) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.one) (u)) (K.mul (u) (u))) (K.mul (K.mul (u) (u)) (u))) (K.mul (K.mul (K.mul (u) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u)))) K.one := by lib_ring
    _ = K.one := by rw [h]; lib_ring

theorem at_one (u : R) (h : K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.one) (u)) (K.mul (u) (u))) (K.mul (K.mul (u) (u)) (u))) (K.mul (K.mul (K.mul (u) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u)) = K.zero) (hu : u = K.one) : K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.zero) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one = K.zero := by
  rw [hu] at h
  calc _ = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.one) (K.one)) (K.mul (K.one) (K.one))) (K.mul (K.mul (K.one) (K.one)) (K.one))) (K.mul (K.mul (K.mul (K.one) (K.one)) (K.one)) (K.one))) (K.mul (K.mul (K.mul (K.mul (K.one) (K.one)) (K.one)) (K.one)) (K.one))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.one) (K.one)) (K.one)) (K.one)) (K.one)) (K.one))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.one) (K.one)) (K.one)) (K.one)) (K.one)) (K.one)) (K.one))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.one) (K.one)) (K.one)) (K.one)) (K.one)) (K.one)) (K.one)) (K.one))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.one) (K.one)) (K.one)) (K.one)) (K.one)) (K.one)) (K.one)) (K.one)) (K.one))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.one) (K.one)) (K.one)) (K.one)) (K.one)) (K.one)) (K.one)) (K.one)) (K.one)) (K.one)) := by lib_ring
    _ = K.zero := h

theorem one_of (u : R) (hL : Frobenius.pw K u 11 = K.one) (r a b : Nat) (hr : Frobenius.pw K u r = K.one) (hab : r * a = 11 * b + 1) :
    u = K.one := by
  calc u = K.mul (Frobenius.pw K (Frobenius.pw K u 11) b) u := by rw [hL, TwoPower.pwone]; lib_ring
    _ = Frobenius.pw K u (11 * b + 1) := by rw [TwoPower.pwpow]; rfl
    _ = Frobenius.pw K (Frobenius.pw K u r) a := by rw [TwoPower.pwpow, hab]
    _ = K.one := by rw [hr, TwoPower.pwone]

theorem key (u : R) (h : K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.one) (u)) (K.mul (u) (u))) (K.mul (K.mul (u) (u)) (u))) (K.mul (K.mul (K.mul (u) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (u) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u)) (u)) = K.zero) (N : Nat) (hN : Frobenius.pw K u N = K.one) :
    Dv 11 N ∨ K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.zero) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one = K.zero := by
  have hL := ellth K u h
  obtain ⟨q, r, hqr, hr⟩ := Order.divmod 10 N
  have hxr : Frobenius.pw K u r = K.one := by
    rw [← Order.pw_qe K u 11 r hL q]; rw [← hqr]; exact hN
  match r, hr, hxr, hqr with
  | 0, _, _, hqr => exact Or.inl ⟨q, by rw [hqr]; rfl⟩
  | 1, _, hxr, _ => exact Or.inr (at_one K u h (one_of K u hL 1 1 0 hxr rfl))
  | 2, _, hxr, _ => exact Or.inr (at_one K u h (one_of K u hL 2 6 1 hxr rfl))
  | 3, _, hxr, _ => exact Or.inr (at_one K u h (one_of K u hL 3 4 1 hxr rfl))
  | 4, _, hxr, _ => exact Or.inr (at_one K u h (one_of K u hL 4 3 1 hxr rfl))
  | 5, _, hxr, _ => exact Or.inr (at_one K u h (one_of K u hL 5 9 4 hxr rfl))
  | 6, _, hxr, _ => exact Or.inr (at_one K u h (one_of K u hL 6 2 1 hxr rfl))
  | 7, _, hxr, _ => exact Or.inr (at_one K u h (one_of K u hL 7 8 5 hxr rfl))
  | 8, _, hxr, _ => exact Or.inr (at_one K u h (one_of K u hL 8 7 5 hxr rfl))
  | 9, _, hxr, _ => exact Or.inr (at_one K u h (one_of K u hL 9 5 4 hxr rfl))
  | 10, _, hxr, _ => exact Or.inr (at_one K u h (one_of K u hL 10 10 9 hxr rfl))
  | r + 11, hr, _, _ => exact absurd hr (fun h => Nat.lt_irrefl 11 (Nat.lt_of_le_of_lt (Nat.le_add_left 11 r) h))

end Ell11

#print axioms Ell11.phi
#print axioms Ell11.ellth
#print axioms Ell11.at_one
#print axioms Ell11.one_of
#print axioms Ell11.key
