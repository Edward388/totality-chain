/-
  lang/Seven7 — T43, cycle 395: Dirichlet for p ≡ 6 (mod 7), part 1 (ring-theoretic tools).

    phi7       z·w = 1, f(X) = X³ + X² − 2X − 1  ⟹  z³ f(z + w) = 1 + z + … + z⁶   (f = minimal polynomial of 2cos(2π/7))
    seventh    1 + z + … + z⁶ = 0  ⟹  z⁷ = 1
    one_of     z⁷ = 1, z^r = 1, r·a = 7b + 1  ⟹  z = 1
    order7     z⁷ = 1, z ≠ 1, z^N = 1  ⟹  7 | N
  in any commutative ring (used in 𝔽_q and in 𝔽_q[√D]). Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Order
import lib.RingTac

namespace Seven

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

theorem phi7 (u v : R) (huv : K.mul u v = K.one) :
    K.mul (K.mul u (K.mul u u)) (K.add (K.add (K.add (K.mul (K.add (u) (v)) (K.mul (K.add (u) (v)) (K.add (u) (v)))) (K.mul (K.add (u) (v)) (K.add (u) (v)))) (K.neg (K.mul (K.add (K.one) (K.one)) (K.add (u) (v))))) (K.neg (K.one))) = K.add (K.add (K.add (K.add (K.add (K.add (K.one) (u)) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))) (K.mul (K.mul (u) (u)) (K.mul (u) (u)))) (K.mul (u) (K.mul (K.mul (u) (u)) (K.mul (u) (u))))) (K.mul (K.mul (u) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))) := by
  calc _ = K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.one) (u)) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))) (K.mul (K.mul (u) (u)) (K.mul (u) (u)))) (K.mul (u) (K.mul (K.mul (u) (u)) (K.mul (u) (u))))) (K.mul (K.mul (u) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u))))) (K.mul (K.add (K.add (K.add (K.one) (u)) (K.add (K.mul v (u)) (K.mul u (u)))) (K.add (K.add (K.mul v (K.mul u (u))) (K.mul v (K.mul v (K.mul u (u))))) (K.add (K.mul (K.add K.one K.one) (K.mul u (K.mul u (u)))) (K.add (K.mul (K.add K.one (K.add K.one K.one)) (K.mul v (K.mul u (K.mul u (u))))) (K.mul (K.add K.one (K.add K.one K.one)) (K.mul u (K.mul u (K.mul u (u))))))))) (K.add (K.mul u v) (K.neg K.one))) := by lib_ring
    _ = _ := by rw [huv]; lib_ring

theorem pw7 (u : R) : Frobenius.pw K u 7 = K.mul (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u (K.mul u u)))))) K.one := by
  show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one u) u) u) u) u) u) u = _
  lib_ring

theorem seventh (u : R) (h : K.add (K.add (K.add (K.add (K.add (K.add (K.one) (u)) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))) (K.mul (K.mul (u) (u)) (K.mul (u) (u)))) (K.mul (u) (K.mul (K.mul (u) (u)) (K.mul (u) (u))))) (K.mul (K.mul (u) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))) = K.zero) : Frobenius.pw K u 7 = K.one := by
  rw [pw7 K u]
  calc _ = K.add (K.mul (K.add u (K.neg K.one)) (K.add (K.add (K.add (K.add (K.add (K.add (K.one) (u)) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))) (K.mul (K.mul (u) (u)) (K.mul (u) (u)))) (K.mul (u) (K.mul (K.mul (u) (u)) (K.mul (u) (u))))) (K.mul (K.mul (u) (K.mul (u) (u))) (K.mul (u) (K.mul (u) (u)))))) K.one := by lib_ring
    _ = K.one := by rw [h]; lib_ring

theorem one_of (u : R) (h7 : Frobenius.pw K u 7 = K.one) (r a b : Nat) (hr : Frobenius.pw K u r = K.one) (hab : r * a = 7 * b + 1) :
    u = K.one := by
  calc u = K.mul (Frobenius.pw K (Frobenius.pw K u 7) b) u := by rw [h7, TwoPower.pwone]; lib_ring
    _ = Frobenius.pw K u (7 * b + 1) := by rw [TwoPower.pwpow]; rfl
    _ = Frobenius.pw K (Frobenius.pw K u r) a := by rw [TwoPower.pwpow, hab]
    _ = K.one := by rw [hr, TwoPower.pwone]

theorem order7 (u : R) (h7 : Frobenius.pw K u 7 = K.one) (hne : u ≠ K.one) (N : Nat) (hN : Frobenius.pw K u N = K.one) :
    Dv 7 N := by
  obtain ⟨q, r, hqr, hr⟩ := Order.divmod 6 N
  have hxr : Frobenius.pw K u r = K.one := by
    rw [← Order.pw_qe K u 7 r h7 q]; rw [← hqr]; exact hN
  match r, hr, hxr, hqr with
  | 0, _, _, hqr => exact ⟨q, by rw [hqr]; rfl⟩
  | 1, _, hxr, _ => exact absurd (one_of K u h7 1 1 0 hxr rfl) hne
  | 2, _, hxr, _ => exact absurd (one_of K u h7 2 4 1 hxr rfl) hne
  | 3, _, hxr, _ => exact absurd (one_of K u h7 3 5 2 hxr rfl) hne
  | 4, _, hxr, _ => exact absurd (one_of K u h7 4 2 1 hxr rfl) hne
  | 5, _, hxr, _ => exact absurd (one_of K u h7 5 3 2 hxr rfl) hne
  | 6, _, hxr, _ => exact absurd (one_of K u h7 6 6 5 hxr rfl) hne
  | r + 7, hr, _, _ => exact absurd hr (fun h => Nat.lt_irrefl 7 (Nat.lt_of_le_of_lt (Nat.le_add_left 7 r) h))

end Seven

#print axioms Seven.phi7
#print axioms Seven.pw7
#print axioms Seven.seventh
#print axioms Seven.one_of
#print axioms Seven.order7
