/-
  lang/Eis3 — T49, cycle 744: **Eisenstein reciprocity for ℓ = 3 at an inert prime, in symbol form**: for q = 3k + 2 prime and J the
  primary prime of ℤ[ω] above p = 6n + 7,
      χ_p(q) ≡ J^((q² − 1)/3)  (mod q)   in 𝔽_q[ω],
  i.e. (q/J)₃ = (J/q)₃ (the right side is the cubic residue symbol of J modulo the inert prime q, by Euler's criterion in 𝔽_{q²}).
    sc_mul, sc_pow   𝔽_q ⊂ 𝔽_q[ω]
    frobC            (a + bω)^q = a + bω² = conj(a + bω)       (frob_add, Fermat, ω^q = ω²)
    ph_cconj         reduction mod q commutes with conjugation
    eis3_inert       from CubicRecip.cubic_recip_inert: χ_p(q) = J^(k+1) p^k, p = J J̄ (JacobiNorm), J̄ ≡ J^q
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.CubicRecip

namespace Eis3

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm CubicRecip
open LibRing (castZ castN)

variable (n k : Nat)

def sc (a : Zp (3 * k + 1)) : Zp (3 * k + 1) × Zp (3 * k + 1) := (a, (ring (3 * k + 1)).zero)

theorem sc_mul (a b : Zp (3 * k + 1)) : (Cyclo3.cyc3 (ring (3 * k + 1))).mul (sc k a) (sc k b) = sc k ((ring (3 * k + 1)).mul a b) := by
  apply Prod.ext
  · show (ring (3 * k + 1)).add ((ring (3 * k + 1)).mul a b) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero)) = (ring (3 * k + 1)).mul a b; lib_ring
  · show (ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul a (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero b)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero)) = (ring (3 * k + 1)).zero; lib_ring

theorem sc_pow (a : Zp (3 * k + 1)) : ∀ m, pw (Cyclo3.cyc3 (ring (3 * k + 1))) (sc k a) m = sc k (pw (ring (3 * k + 1)) a m)
  | 0 => rfl
  | m + 1 => by
    show (Cyclo3.cyc3 (ring (3 * k + 1))).mul (pw (Cyclo3.cyc3 (ring (3 * k + 1))) (sc k a) m) (sc k a) = sc k ((ring (3 * k + 1)).mul (pw (ring (3 * k + 1)) a m) a)
    rw [sc_pow a m, sc_mul]

def om : Zp (3 * k + 1) × Zp (3 * k + 1) := ((ring (3 * k + 1)).zero, (ring (3 * k + 1)).one)

theorem om3 : pw (Cyclo3.cyc3 (ring (3 * k + 1))) (om k) 3 = (Cyclo3.cyc3 (ring (3 * k + 1))).one := by
  apply Prod.ext
  · show ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).one))) (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).one))) (ring (3 * k + 1)).one))) = (ring (3 * k + 1)).one
    lib_ring
  · show ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).one))) (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).one))) (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))) (ring (3 * k + 1)).one))) (ring (3 * k + 1)).one))) = (ring (3 * k + 1)).zero
    lib_ring

theorem decomp (a b : Zp (3 * k + 1)) : (a, b) = (Cyclo3.cyc3 (ring (3 * k + 1))).add (sc k a) ((Cyclo3.cyc3 (ring (3 * k + 1))).mul (sc k b) (om k)) := by
  apply Prod.ext
  · show a = ((ring (3 * k + 1)).add a ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul b (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))))
    lib_ring
  · show b = ((ring (3 * k + 1)).add (ring (3 * k + 1)).zero ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul b (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one))))
    lib_ring

theorem frobC (hq : ∀ d, Dv d (3 * k + 1 + 1) → d = 1 ∨ d = 3 * k + 1 + 1) (a b : Zp (3 * k + 1)) :
    pw (Cyclo3.cyc3 (ring (3 * k + 1))) (a, b) (3 * k + 1 + 1) = ((ring (3 * k + 1)).add a ((ring (3 * k + 1)).neg b), (ring (3 * k + 1)).neg b) := by
  rw [decomp k a b, Frobenius.frob_add (Cyclo3.cyc3 (ring (3 * k + 1))) (3 * k) hq (CubicRecip.charq k), Frobenius.pw_mul, sc_pow, sc_pow, ZMod.fermat (3 * k) hq a, ZMod.fermat (3 * k) hq b,
    show (3 * k + 1 + 1) = 3 * k + 2 from rfl, CubicRecip.om_pow k (om k) (om3 k) k]
  apply Prod.ext
  · show ((ring (3 * k + 1)).add a ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul b ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one)))) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one))))))) = (ring (3 * k + 1)).add a ((ring (3 * k + 1)).neg b)
    lib_ring
  · show ((ring (3 * k + 1)).add (ring (3 * k + 1)).zero ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul b ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one)))) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).zero) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one))))) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero ((ring (3 * k + 1)).add ((ring (3 * k + 1)).add ((ring (3 * k + 1)).mul (ring (3 * k + 1)).zero (ring (3 * k + 1)).one) ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).zero)) ((ring (3 * k + 1)).neg ((ring (3 * k + 1)).mul (ring (3 * k + 1)).one (ring (3 * k + 1)).one))))))) = (ring (3 * k + 1)).neg b
    lib_ring


theorem ph_cconj (z : Int × Int) : ph (ring (3 * k + 1)) (cconj z) = ((ring (3 * k + 1)).add (ph (ring (3 * k + 1)) z).1 ((ring (3 * k + 1)).neg (ph (ring (3 * k + 1)) z).2), (ring (3 * k + 1)).neg (ph (ring (3 * k + 1)) z).2) := by
  show (castZ (ring (3 * k + 1)) (z.1 + -z.2), castZ (ring (3 * k + 1)) (-z.2)) = _
  rw [IntCast.castZ_add, HasseDavenport.castZ_neg]; rfl

theorem frob_ph (hq : ∀ d, Dv d (3 * k + 1 + 1) → d = 1 ∨ d = 3 * k + 1 + 1) (z : Int × Int) : pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) z) (3 * k + 1 + 1) = ph (ring (3 * k + 1)) (cconj z) := by
  rw [ph_cconj]
  exact frobC k hq (ph (ring (3 * k + 1)) z).1 (ph (ring (3 * k + 1)) z).2

theorem pe_ph (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : ph (ring (3 * k + 1)) (Pe n) = (Cyclo3.cyc3 (ring (3 * k + 1))).mul (ph (ring (3 * k + 1)) (J n w)) (ph (ring (3 * k + 1)) (cconj (J n w))) := by
  rw [← ph_mul]
  congr 1
  have e : (J n w) = ((J n w).1, (J n w).2) := rfl
  rw [e, norm_form]
  show (Int.ofNat (6 * n + 5 + 1 + 1), (0 : Int)) = _
  rw [← jacobi_norm n hpr w hw1 hw3]

/-- **Eisenstein reciprocity, ℓ = 3, inert q: χ_p(q) ≡ J^((q² − 1)/3) (mod q).** -/
theorem eis3_inert (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (hq : ∀ d, Dv d (3 * k + 1 + 1) → d = 1 ∨ d = 3 * k + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (hQ : nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one ≠ (ring (6 * n + 5 + 1)).zero) :
    ph (ring (3 * k + 1)) (chi3 n w (nsm (ring (6 * n + 5 + 1)) (3 * k + 1 + 1) (ring (6 * n + 5 + 1)).one)) = pw (Cyclo3.cyc3 (ring (3 * k + 1))) (ph (ring (3 * k + 1)) (J n w)) ((3 * k + 1) * (k + 1)) := by
  rw [cubic_recip_inert n k hpr hq w hw1 hw3 hQ, pe_ph n k hpr w hw1 hw3, ← frob_ph k hq, Frobenius.pw_mul, TwoPower.pwpow,
    ← HasseCM.pw_add', ← HasseCM.pw_add']
  congr 1
  lib_nat

end Eis3

#print axioms Eis3.sc
#print axioms Eis3.sc_mul
#print axioms Eis3.sc_pow
#print axioms Eis3.om
#print axioms Eis3.om3
#print axioms Eis3.decomp
#print axioms Eis3.frobC
#print axioms Eis3.ph_cconj
#print axioms Eis3.frob_ph
#print axioms Eis3.pe_ph
#print axioms Eis3.eis3_inert
