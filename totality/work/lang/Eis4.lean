/-
  lang/Eis4 — T49, cycle 746: **quartic Eisenstein reciprocity at an inert prime, symbol form**: for q = 4k + 3 prime and J the
  Jacobi sum of the quartic character mod p = 4n + 5 (N(J) = p),
      χ(q)·χ̄(−1) ≡ J^((q² − 1)/4)  (mod q)   in 𝔽_q[i]         ((q² − 1)/4 = (4k + 2)(k + 1)),
  from QuartRecip.quart_recip_inert (= J^(2k+2) p^k) with Frobenius of 𝔽_q[i] = conjugation and p = J J̄ (QuartJacobi.quart_norm).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.QuartRecip

namespace Eis4

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius QuartChar QuartJacobi QuartRecip
open LibRing (castZ castN)

variable (n k : Nat)

def sc (a : Zp (4 * k + 1 + 1)) : Zp (4 * k + 1 + 1) × Zp (4 * k + 1 + 1) := (a, (ring (4 * k + 1 + 1)).zero)

theorem sc_mul (a b : Zp (4 * k + 1 + 1)) : (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (sc k a) (sc k b) = sc k ((ring (4 * k + 1 + 1)).mul a b) := by
  apply Prod.ext
  · show (ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul a b) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) = (ring (4 * k + 1 + 1)).mul a b; lib_ring
  · show (ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul a (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero b) = (ring (4 * k + 1 + 1)).zero; lib_ring

theorem sc_pow (a : Zp (4 * k + 1 + 1)) : ∀ m, pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (sc k a) m = sc k (pw (ring (4 * k + 1 + 1)) a m)
  | 0 => rfl
  | m + 1 => by
    show (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (sc k a) m) (sc k a) = sc k ((ring (4 * k + 1 + 1)).mul (pw (ring (4 * k + 1 + 1)) a m) a)
    rw [sc_pow a m, sc_mul]

def ii : Zp (4 * k + 1 + 1) × Zp (4 * k + 1 + 1) := ((ring (4 * k + 1 + 1)).zero, (ring (4 * k + 1 + 1)).one)

theorem ii4 : pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ii k) 4 = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).one := by
  apply Prod.ext
  · show ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).one))) = (ring (4 * k + 1 + 1)).one
    lib_ring
  · show ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).zero)) = (ring (4 * k + 1 + 1)).zero
    lib_ring

theorem ii3 : pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ii k) 3 = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).neg (ii k) := by
  apply Prod.ext
  · show ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).one))) = ((ring (4 * k + 1 + 1)).neg (ring (4 * k + 1 + 1)).zero)
    lib_ring
  · show ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))) (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).one (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).zero)) (ring (4 * k + 1 + 1)).zero)) = ((ring (4 * k + 1 + 1)).neg (ring (4 * k + 1 + 1)).one)
    lib_ring

theorem ii_q : ∀ j, pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ii k) (4 * j + 3) = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).neg (ii k)
  | 0 => ii3 k
  | j + 1 => by
    rw [show 4 * (j + 1) + 3 = (4 * j + 3) + 4 by lib_nat, HasseCM.pw_add', ii_q j, ii4]; lib_ring

theorem decomp (a b : Zp (4 * k + 1 + 1)) : (a, b) = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).add (sc k a) ((Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (sc k b) (ii k)) := by
  apply Prod.ext
  · show a = ((ring (4 * k + 1 + 1)).add a ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul b (ring (4 * k + 1 + 1)).zero) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).one))))
    lib_ring
  · show b = ((ring (4 * k + 1 + 1)).add (ring (4 * k + 1 + 1)).zero ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul b (ring (4 * k + 1 + 1)).one) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero (ring (4 * k + 1 + 1)).zero)))
    lib_ring

theorem frobC4 (hq : ∀ d, Dv d (4 * k + 1 + 1 + 1) → d = 1 ∨ d = 4 * k + 1 + 1 + 1) (a b : Zp (4 * k + 1 + 1)) : pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (a, b) (4 * k + 1 + 1 + 1) = (a, (ring (4 * k + 1 + 1)).neg b) := by
  rw [decomp k a b, Frobenius.frob_add (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (4 * k + 1) hq (QuartRecip.charq4 (ring (4 * k + 1 + 1)) (4 * k + 1 + 1 + 1) (ZMod.char_p (4 * k + 1 + 1))), Frobenius.pw_mul, sc_pow, sc_pow,
    ZMod.fermat (4 * k + 1) hq a, ZMod.fermat (4 * k + 1) hq b, show 4 * k + 1 + 1 + 1 = 4 * k + 3 from rfl, ii_q k k]
  apply Prod.ext
  · show ((ring (4 * k + 1 + 1)).add a ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul b ((ring (4 * k + 1 + 1)).neg (ring (4 * k + 1 + 1)).zero)) ((ring (4 * k + 1 + 1)).neg ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero ((ring (4 * k + 1 + 1)).neg (ring (4 * k + 1 + 1)).one))))) = a
    lib_ring
  · show ((ring (4 * k + 1 + 1)).add (ring (4 * k + 1 + 1)).zero ((ring (4 * k + 1 + 1)).add ((ring (4 * k + 1 + 1)).mul b ((ring (4 * k + 1 + 1)).neg (ring (4 * k + 1 + 1)).one)) ((ring (4 * k + 1 + 1)).mul (ring (4 * k + 1 + 1)).zero ((ring (4 * k + 1 + 1)).neg (ring (4 * k + 1 + 1)).zero)))) = (ring (4 * k + 1 + 1)).neg b
    lib_ring

theorem frob_ph4 (hq : ∀ d, Dv d (4 * k + 1 + 1 + 1) → d = 1 ∨ d = 4 * k + 1 + 1 + 1) (z : Int × Int) : pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ph4 (ring (4 * k + 1 + 1)) z) (4 * k + 1 + 1 + 1) = ph4 (ring (4 * k + 1 + 1)) (gconj z) := by
  show pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (castZ (ring (4 * k + 1 + 1)) z.1, castZ (ring (4 * k + 1 + 1)) z.2) _ = (castZ (ring (4 * k + 1 + 1)) z.1, castZ (ring (4 * k + 1 + 1)) (-z.2))
  rw [frobC4 k hq, HasseDavenport.castZ_neg]

theorem pe4 (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) : ph4 (ring (4 * k + 1 + 1)) (Ppq n) = (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι))) (ph4 (ring (4 * k + 1 + 1)) (gconj (Jq n (chi4 n ι)))) := by
  rw [← ph4_mul (ring (4 * k + 1 + 1))]
  congr 1
  rw [show Ppq n = (Int.ofNat (4 * n + 3 + 1 + 1), 0) from sum_oneq n _, ← quart_norm n hpr ι hi]
  apply Prod.ext
  · show (Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1 + (Jq n (chi4 n ι)).2 * (Jq n (chi4 n ι)).2 = (Jq n (chi4 n ι)).1 * (Jq n (chi4 n ι)).1 + -((Jq n (chi4 n ι)).2 * -(Jq n (chi4 n ι)).2); lib_int
  · show (0 : Int) = (Jq n (chi4 n ι)).1 * -(Jq n (chi4 n ι)).2 + (Jq n (chi4 n ι)).2 * (Jq n (chi4 n ι)).1; lib_int

theorem pow_comb {R : Type} (K : CRing R) (x : R) (k : Nat) :
    K.mul (pw K (K.mul (K.mul x x) K.one) (k + 1)) (pw K (K.mul x (pw K x (4 * k + 1 + 1 + 1))) k) = pw K x ((4 * k + 2) * (k + 1)) := by
  rw [show K.mul (K.mul x x) K.one = pw K x 2 by show _ = K.mul (K.mul K.one x) x; lib_ring, TwoPower.pwpow, Frobenius.pw_mul, TwoPower.pwpow,
    ← HasseCM.pw_add', ← HasseCM.pw_add']
  congr 1
  lib_nat

/-- **Quartic Eisenstein reciprocity, inert q: χ(q)χ̄(−1) ≡ J^((q²−1)/4) (mod q).** -/
theorem eis4_inert (hpr : ∀ d, Dv d (4 * n + 3 + 1 + 1) → d = 1 ∨ d = 4 * n + 3 + 1 + 1) (hq : ∀ d, Dv d (4 * k + 1 + 1 + 1) → d = 1 ∨ d = 4 * k + 1 + 1 + 1) (ι : Zp (4 * n + 3 + 1)) (hi : (ring (4 * n + 3 + 1)).mul ι ι = (ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one) (hQ : nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one ≠ (ring (4 * n + 3 + 1)).zero) :
    (Cyclo4.cyc4 (ring (4 * k + 1 + 1))).mul (ph4 (ring (4 * k + 1 + 1)) (chi4 n ι (nsm (ring (4 * n + 3 + 1)) (4 * k + 1 + 1 + 1) (ring (4 * n + 3 + 1)).one))) (ph4 (ring (4 * k + 1 + 1)) (chib n ι ((ring (4 * n + 3 + 1)).neg (ring (4 * n + 3 + 1)).one)))
      = pw (Cyclo4.cyc4 (ring (4 * k + 1 + 1))) (ph4 (ring (4 * k + 1 + 1)) (Jq n (chi4 n ι))) ((4 * k + 2) * (k + 1)) := by
  rw [quart_recip_inert n k hpr hq ι hi hQ, pe4 n k hpr ι hi, ← frob_ph4 k hq, ph4_one (ring (4 * k + 1 + 1))]
  exact pow_comb _ _ k

end Eis4
#print axioms Eis4.sc
#print axioms Eis4.sc_mul
#print axioms Eis4.sc_pow
#print axioms Eis4.ii
#print axioms Eis4.ii4
#print axioms Eis4.ii3
#print axioms Eis4.ii_q
#print axioms Eis4.decomp
#print axioms Eis4.frobC4
#print axioms Eis4.frob_ph4
#print axioms Eis4.pe4
#print axioms Eis4.pow_comb
#print axioms Eis4.eis4_inert
