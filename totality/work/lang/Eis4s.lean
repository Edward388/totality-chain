/-
  lang/Eis4s — T49, cycle 747: **quartic Eisenstein reciprocity at a split prime q = 4k + 5, symbol form**: with u ∈ 𝔽_q, u² = −1,
  the evaluation ev_u(a + bi) = a + bu is reduction modulo a prime π | q, and
      χ̄(q) ≡ (J/π)₄³ (J̄/π)₄   (mod π),    (X/π)₄ = X(u)^((q−1)/4)
  (from QuartRecip.quart_recip_split: χ̄(q) = J^(2k+2) p^(k+1), p = J J̄).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Eis4

namespace Eis4s

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi QuartRecip
open LibRing (castZ castN)

variable (n k : Nat)

def ev (u : Zp (4 * k + 3 + 1)) (z : Zp (4 * k + 3 + 1) × Zp (4 * k + 3 + 1)) : Zp (4 * k + 3 + 1) := (ring (4 * k + 3 + 1)).add z.1 ((ring (4 * k + 3 + 1)).mul z.2 u)

theorem ev_mul (u : Zp (4 * k + 3 + 1)) (hu : (ring (4 * k + 3 + 1)).add ((ring (4 * k + 3 + 1)).mul u u) (ring (4 * k + 3 + 1)).one = (ring (4 * k + 3 + 1)).zero) (x y : Zp (4 * k + 3 + 1) × Zp (4 * k + 3 + 1)) :
    ev k u ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul x y) = (ring (4 * k + 3 + 1)).mul (ev k u x) (ev k u y) := by
  show (ring (4 * k + 3 + 1)).add ((ring (4 * k + 3 + 1)).add ((ring (4 * k + 3 + 1)).mul x.1 y.1) ((ring (4 * k + 3 + 1)).neg ((ring (4 * k + 3 + 1)).mul x.2 y.2))) ((ring (4 * k + 3 + 1)).mul ((ring (4 * k + 3 + 1)).add ((ring (4 * k + 3 + 1)).mul x.1 y.2) ((ring (4 * k + 3 + 1)).mul x.2 y.1)) u) = _
  have e : (ring (4 * k + 3 + 1)).mul (ev k u x) (ev k u y) = (ring (4 * k + 3 + 1)).add ((ring (4 * k + 3 + 1)).add ((ring (4 * k + 3 + 1)).add ((ring (4 * k + 3 + 1)).mul x.1 y.1) ((ring (4 * k + 3 + 1)).neg ((ring (4 * k + 3 + 1)).mul x.2 y.2))) ((ring (4 * k + 3 + 1)).mul ((ring (4 * k + 3 + 1)).add ((ring (4 * k + 3 + 1)).mul x.1 y.2) ((ring (4 * k + 3 + 1)).mul x.2 y.1)) u))
      ((ring (4 * k + 3 + 1)).mul ((ring (4 * k + 3 + 1)).mul x.2 y.2) ((ring (4 * k + 3 + 1)).add ((ring (4 * k + 3 + 1)).mul u u) (ring (4 * k + 3 + 1)).one)) := by unfold ev; lib_ring
  rw [e, hu]; lib_ring

theorem ev_one (u : Zp (4 * k + 3 + 1)) : ev k u (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).one = (ring (4 * k + 3 + 1)).one := by
  show (ring (4 * k + 3 + 1)).add (ring (4 * k + 3 + 1)).one ((ring (4 * k + 3 + 1)).mul (ring (4 * k + 3 + 1)).zero u) = (ring (4 * k + 3 + 1)).one; lib_ring

theorem ev_pow (u : Zp (4 * k + 3 + 1)) (hu : (ring (4 * k + 3 + 1)).add ((ring (4 * k + 3 + 1)).mul u u) (ring (4 * k + 3 + 1)).one = (ring (4 * k + 3 + 1)).zero) (x : Zp (4 * k + 3 + 1) × Zp (4 * k + 3 + 1)) : ∀ j, ev k u (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) x j) = pw (ring (4 * k + 3 + 1)) (ev k u x) j
  | 0 => ev_one k u
  | j + 1 => by
    show ev k u ((Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 3 + 1))) x j) x) = (ring (4 * k + 3 + 1)).mul (pw (ring (4 * k + 3 + 1)) (ev k u x) j) (ev k u x)
    rw [ev_mul k u hu, ev_pow u hu x j]

theorem pe4' (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : ph4 (ring (4 * k + 3 + 1)) (Ppq n) = (Cyclo4.cyc4 (ring (4 * k + 3 + 1))).mul (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 3 + 1)) (gconj (Jq n (chi4 n ι)))) := by
  rw [← ph4_mul (ring (4 * k + 3 + 1))]
  congr 1
  rw [show Ppq n = (Int.ofNat (4 * n + 3 + 1 + 1), 0) from sum_oneq n _, ← quart_norm n hpr ι hi]
  apply Prod.ext
  · show (Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1 + (Jq n (chi4 n ι)).2 * (Jq n (chi4 n ι)).2 = (Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1 + -((Jq n (chi4 n ι)).2 * -(Jq n (chi4 n ι)).2); lib_int
  · show (0 : Int) = (Jq n (chi4 n ι)).1 * -(Jq n (chi4 n ι)).2 + (Jq n (chi4 n ι)).2 * (Jq n (chi4 n ι)).1; lib_int

/-- **Quartic Eisenstein reciprocity, split q: χ̄(q) ≡ (J/π)³(J̄/π) (mod π).** -/
theorem eis4_split (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (hq : ∀ d, Dv d (4 * k + 3 + 1 + 1) → d = 1 ∨ d = 4 * k + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (hQ : nsm (ring (4 * n + 3 + 1)) (4 * k + 3 + 1 + 1) (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).zero) (u : Zp (4 * k + 3 + 1)) (hu : (ring (4 * k + 3 + 1)).add ((ring (4 * k + 3 + 1)).mul u u) (ring (4 * k + 3 + 1)).one = (ring (4 * k + 3 + 1)).zero) :
    ev k u (ph4 (ring (4 * k + 3 + 1)) (chib n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 3 + 1 + 1) (ring (4 * n + 3 + 1)).one)))
      = (ring (4 * k + 3 + 1)).mul (pw (ring (4 * k + 3 + 1)) (ev k u (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (3 * (k + 1))) (pw (ring (4 * k + 3 + 1)) (ev k u (ph4 (ring (4 * k + 3 + 1)) (gconj (Jq n (chi4 n ι))))) (k + 1)) := by
  rw [quart_recip_split n k hpr hq ι hi hQ, pe4' n k hpr ι hi, ph4_one (ring (4 * k + 3 + 1)), ev_mul k u hu, ev_pow k u hu, ev_pow k u hu, ev_mul k u hu,
    ev_mul k u hu, ev_mul k u hu, ev_one, Frobenius.pw_mul, Frobenius.pw_mul, Frobenius.pw_mul,
    show 3 * (k + 1) = (k + 1) + ((k + 1) + (k + 1)) by lib_nat, HasseCM.pw_add' (ring (4 * k + 3 + 1)) (ev k u (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (k + 1) ((k + 1) + (k + 1)),
    HasseCM.pw_add' (ring (4 * k + 3 + 1)) (ev k u (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (k + 1) (k + 1)]
  generalize Frobenius.pw (ring (4 * k + 3 + 1)) (ev k u (ph4 (ring (4 * k + 3 + 1)) (Jq n (chi4 n ι)))) (k + 1) = A
  generalize Frobenius.pw (ring (4 * k + 3 + 1)) (ev k u (ph4 (ring (4 * k + 3 + 1)) (gconj (Jq n (chi4 n ι))))) (k + 1) = B
  rw [TwoPower.pwone]
  lib_ring

end Eis4s

#print axioms Eis4s.ev
#print axioms Eis4s.ev_mul
#print axioms Eis4s.ev_one
#print axioms Eis4s.ev_pow
#print axioms Eis4s.pe4'
#print axioms Eis4s.eis4_split
