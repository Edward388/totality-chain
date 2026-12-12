/-
  lang/Eis3s — T49, cycle 745: **Eisenstein reciprocity for ℓ = 3 at a split prime q ≡ 1 (mod 3), symbol form**: with u ∈ 𝔽_q a cube
  root of unity (u² + u + 1 = 0) the evaluation ev_u : 𝔽_q[ω] → 𝔽_q, a + bω ↦ a + bu, is reduction modulo a prime π | q, and
      χ̄_p(q) ≡ (J/π)₃² (J̄/π)₃  (mod π),   (X/π)₃ = X(u)^((q−1)/3),
  i.e. (q/J)₃ = (J/π)(J/π̄) = (J/q)₃ (since (J/π̄) ≡ (J̄/π)² mod π).
    ev_mul, ev_pow   ev_u is multiplicative when u² + u + 1 = 0
    eis3_split       from CubicRecipSplit.cubic_recip_split and p = J J̄
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CubicRecipSplit
import lang.Eis3

namespace Eis3s

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm CubicRecip CubicRecipSplit
open LibRing (castZ castN)

variable (n m : Nat)

def ev (u : Zp (3 * m + 2 + 1)) (z : Zp (3 * m + 2 + 1) × Zp (3 * m + 2 + 1)) : Zp (3 * m + 2 + 1) := (ring (3 * m + 2 + 1)).add z.1 ((ring (3 * m + 2 + 1)).mul z.2 u)

theorem ev_mul (u : Zp (3 * m + 2 + 1)) (hu : (ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).mul u u) u) (ring (3 * m + 2 + 1)).one = (ring (3 * m + 2 + 1)).zero) (x y : Zp (3 * m + 2 + 1) × Zp (3 * m + 2 + 1)) :
    ev m u ((Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul x y) = (ring (3 * m + 2 + 1)).mul (ev m u x) (ev m u y) := by
  show (ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).mul x.1 y.1) ((ring (3 * m + 2 + 1)).neg ((ring (3 * m + 2 + 1)).mul x.2 y.2))) ((ring (3 * m + 2 + 1)).mul ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).mul x.1 y.2) ((ring (3 * m + 2 + 1)).mul x.2 y.1)) ((ring (3 * m + 2 + 1)).neg ((ring (3 * m + 2 + 1)).mul x.2 y.2))) u) = _
  have e : (ring (3 * m + 2 + 1)).mul (ev m u x) (ev m u y) = (ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).mul x.1 y.1) ((ring (3 * m + 2 + 1)).neg ((ring (3 * m + 2 + 1)).mul x.2 y.2))) ((ring (3 * m + 2 + 1)).mul ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).mul x.1 y.2) ((ring (3 * m + 2 + 1)).mul x.2 y.1)) ((ring (3 * m + 2 + 1)).neg ((ring (3 * m + 2 + 1)).mul x.2 y.2))) u))
      ((ring (3 * m + 2 + 1)).mul ((ring (3 * m + 2 + 1)).mul x.2 y.2) ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).mul u u) u) (ring (3 * m + 2 + 1)).one)) := by unfold ev; lib_ring
  rw [e, hu]; lib_ring

theorem ev_one (u : Zp (3 * m + 2 + 1)) : ev m u (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).one = (ring (3 * m + 2 + 1)).one := by
  show (ring (3 * m + 2 + 1)).add (ring (3 * m + 2 + 1)).one ((ring (3 * m + 2 + 1)).mul (ring (3 * m + 2 + 1)).zero u) = (ring (3 * m + 2 + 1)).one; lib_ring

theorem ev_pow (u : Zp (3 * m + 2 + 1)) (hu : (ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).mul u u) u) (ring (3 * m + 2 + 1)).one = (ring (3 * m + 2 + 1)).zero) (x : Zp (3 * m + 2 + 1) × Zp (3 * m + 2 + 1)) : ∀ j, ev m u (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) x j) = pw (ring (3 * m + 2 + 1)) (ev m u x) j
  | 0 => ev_one m u
  | j + 1 => by
    show ev m u ((Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * m + 2 + 1))) x j) x) = (ring (3 * m + 2 + 1)).mul (pw (ring (3 * m + 2 + 1)) (ev m u x) j) (ev m u x)
    rw [ev_mul m u hu, ev_pow u hu x j]

theorem pe_ph' (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : ph (ring (3 * m + 2 + 1)) (Pe n) = (Cyclo3.cyc3 (ring (3 * m + 2 + 1))).mul (ph (ring (3 * m + 2 + 1)) (J n w)) (ph (ring (3 * m + 2 + 1)) (cconj (J n w))) := by
  rw [← ph_mul]
  congr 1
  have e : (J n w) = ((J n w).1, (J n w).2) := rfl
  rw [e, norm_form]
  show (Int.ofNat (6 * n + 5 + 1 + 1), (0 : Int)) = _
  rw [← jacobi_norm n hpr w hw1 hw3]

/-- **Eisenstein reciprocity, ℓ = 3, split q: χ̄_p(q) ≡ (J/π)²(J̄/π) (mod π).** -/
theorem eis3_split (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (hq : ∀ d, Dv d (3 * m + 2 + 1 + 1) → d = 1 ∨ d = 3 * m + 2 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (hQ : nsm (ring (6 * n + 5 + 1)) (3 * m + 2 + 1 + 1) (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero) (u : Zp (3 * m + 2 + 1)) (hu : (ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).add ((ring (3 * m + 2 + 1)).mul u u) u) (ring (3 * m + 2 + 1)).one = (ring (3 * m + 2 + 1)).zero) :
    ev m u (ph (ring (3 * m + 2 + 1)) (cb n w (nsm (ring (6 * n + 5 + 1)) (3 * m + 2 + 1 + 1) (ring (6 * n + 5 + 1)).one)))
      = (ring (3 * m + 2 + 1)).mul (pw (ring (3 * m + 2 + 1)) (ev m u (ph (ring (3 * m + 2 + 1)) (J n w))) (2 * (m + 1))) (pw (ring (3 * m + 2 + 1)) (ev m u (ph (ring (3 * m + 2 + 1)) (cconj (J n w)))) (m + 1)) := by
  rw [cubic_recip_split n m hpr hq w hw1 hw3 hQ, ev_mul m u hu, ev_pow m u hu, ev_pow m u hu, pe_ph' n m hpr w hw1 hw3,
    ev_mul m u hu, Frobenius.pw_mul, show 2 * (m + 1) = (m + 1) + (m + 1) by lib_nat, HasseCM.pw_add' (ring (3 * m + 2 + 1)) (ev m u (ph (ring (3 * m + 2 + 1)) (J n w))) (m + 1) (m + 1)]
  lib_ring

end Eis3s

#print axioms Eis3s.ev
#print axioms Eis3s.ev_mul
#print axioms Eis3s.ev_one
#print axioms Eis3s.ev_pow
#print axioms Eis3s.pe_ph'
#print axioms Eis3s.eis3_split
