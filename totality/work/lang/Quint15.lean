/-
  lang/Quint15 — T49, cycle 763 (ℓ = 5 symbol project, step 15): **a root of Φ₅ over any ring with 1/2 and √5**.
  T a commutative ring, h with 2h = 1, s with s² = 5. c = h(1 + s) satisfies c² − c − 1 = 0 (cc_rel), so
  Φ₅(x) = (x² + cx + 1)(x² + (1 − c)x + 1) + (c² − c − 1)x². In K = T[√D], D = c² − 4 (Quad.quad), u = h(−c + √D) is a root of
  x² + cx + 1 (quad_root), hence Φ₅(u) = 0 (phi5_root), and ι : T → K, a ↦ (a, 0) is a ring map. For q ≡ 4 (mod 5) this supplies the
  K, u of Quint14 (K = 𝔽_q[√D] ≅ 𝔽_(q²)) once 5 is a square mod q:
    quint_sym_inert'   ev_u ι ψ(q) = (J(u)² J(u²))^(m+1) (J(u) J(u⁴))^m   with this explicit K and u.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Quint14

namespace Quint15

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

section Gen
variable {R : Type} (T : CRing R) (h s : R)

def cc : R := (T.mul h (T.add T.one s))
def dd : R := (T.add (T.mul (cc T h s) (cc T h s)) (T.neg (T.add (T.add (T.add T.one T.one) T.one) T.one)))
def uu : R × R := ((T.mul h (T.neg (cc T h s))), h)
def iota (a : R) : R × R := (a, T.zero)

theorem cc_rel (e2 : (T.add (T.add h h) (T.neg T.one)) = T.zero) (e5 : (T.add (T.mul s s) (T.neg (T.add (T.add (T.add (T.add T.one T.one) T.one) T.one) T.one))) = T.zero) : T.add (T.add (T.mul (cc T h s) (cc T h s)) (T.neg (cc T h s))) (T.neg T.one) = T.zero := by
  show (T.add (T.add (T.mul (T.mul h (T.add T.one s)) (T.mul h (T.add T.one s))) (T.neg (T.mul h (T.add T.one s)))) (T.neg T.one)) = T.zero
  calc (T.add (T.add (T.mul (T.mul h (T.add T.one s)) (T.mul h (T.add T.one s))) (T.neg (T.mul h (T.add T.one s)))) (T.neg T.one)) = (T.add (T.mul (T.mul h h) (T.add (T.mul s s) (T.neg (T.add (T.add (T.add (T.add T.one T.one) T.one) T.one) T.one)))) (T.mul (T.add (T.add h h) (T.neg T.one)) (T.add (T.mul h (T.add (T.add (T.add T.one T.one) T.one) s)) T.one))) := by lib_ring
    _ = T.zero := by rw [e2, e5]; lib_ring

theorem quad_root (e2 : (T.add (T.add h h) (T.neg T.one)) = T.zero) : ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).mul (uu T h s) (uu T h s)) ((Quad.quad T (dd T h s)).mul (iota T (cc T h s)) (uu T h s))) (Quad.quad T (dd T h s)).one) = (Quad.quad T (dd T h s)).zero := by
  apply Prod.ext
  · show (T.add (T.add (T.add (T.mul (T.mul h (T.neg (cc T h s))) (T.mul h (T.neg (cc T h s)))) (T.mul (T.add (T.mul (cc T h s) (cc T h s)) (T.neg (T.add (T.add (T.add T.one T.one) T.one) T.one))) (T.mul h h))) (T.add (T.mul (cc T h s) (T.mul h (T.neg (cc T h s)))) (T.mul (T.add (T.mul (cc T h s) (cc T h s)) (T.neg (T.add (T.add (T.add T.one T.one) T.one) T.one))) (T.mul T.zero h)))) T.one) = T.zero
    calc (T.add (T.add (T.add (T.mul (T.mul h (T.neg (cc T h s))) (T.mul h (T.neg (cc T h s)))) (T.mul (T.add (T.mul (cc T h s) (cc T h s)) (T.neg (T.add (T.add (T.add T.one T.one) T.one) T.one))) (T.mul h h))) (T.add (T.mul (cc T h s) (T.mul h (T.neg (cc T h s)))) (T.mul (T.add (T.mul (cc T h s) (cc T h s)) (T.neg (T.add (T.add (T.add T.one T.one) T.one) T.one))) (T.mul T.zero h)))) T.one) = T.mul (T.add (T.add h h) (T.neg T.one)) (T.add (T.add (T.mul h (T.mul (cc T h s) (cc T h s))) (T.neg (T.add h h))) (T.neg T.one)) := by lib_ring
      _ = T.zero := by rw [e2]; lib_ring
  · show (T.add (T.add (T.add (T.mul (T.mul h (T.neg (cc T h s))) h) (T.mul h (T.mul h (T.neg (cc T h s))))) (T.add (T.mul (cc T h s) h) (T.mul T.zero (T.mul h (T.neg (cc T h s)))))) T.zero) = T.zero
    calc (T.add (T.add (T.add (T.mul (T.mul h (T.neg (cc T h s))) h) (T.mul h (T.mul h (T.neg (cc T h s))))) (T.add (T.mul (cc T h s) h) (T.mul T.zero (T.mul h (T.neg (cc T h s)))))) T.zero) = T.mul (T.add (T.add h h) (T.neg T.one)) (T.neg (T.mul h (cc T h s))) := by lib_ring
      _ = T.zero := by rw [e2]; lib_ring

theorem iota_cc (e2 : (T.add (T.add h h) (T.neg T.one)) = T.zero) (e5 : (T.add (T.mul s s) (T.neg (T.add (T.add (T.add (T.add T.one T.one) T.one) T.one) T.one))) = T.zero) : ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).mul (iota T (cc T h s)) (iota T (cc T h s))) ((Quad.quad T (dd T h s)).neg (iota T (cc T h s)))) ((Quad.quad T (dd T h s)).neg (Quad.quad T (dd T h s)).one)) = (Quad.quad T (dd T h s)).zero := by
  apply Prod.ext
  · show (T.add (T.add (T.add (T.mul (cc T h s) (cc T h s)) (T.mul (T.add (T.mul (cc T h s) (cc T h s)) (T.neg (T.add (T.add (T.add T.one T.one) T.one) T.one))) (T.mul T.zero T.zero))) (T.neg (cc T h s))) (T.neg T.one)) = T.zero
    rw [show (T.add (T.add (T.add (T.mul (cc T h s) (cc T h s)) (T.mul (T.add (T.mul (cc T h s) (cc T h s)) (T.neg (T.add (T.add (T.add T.one T.one) T.one) T.one))) (T.mul T.zero T.zero))) (T.neg (cc T h s))) (T.neg T.one)) = T.add (T.add (T.mul (cc T h s) (cc T h s)) (T.neg (cc T h s))) (T.neg T.one) by lib_ring]
    exact cc_rel T h s e2 e5
  · show (T.add (T.add (T.add (T.mul (cc T h s) T.zero) (T.mul T.zero (cc T h s))) (T.neg T.zero)) (T.neg T.zero)) = T.zero
    lib_ring

/-- **Φ₅(u) = 0** in T[√D]. -/
theorem phi5_root (e2 : (T.add (T.add h h) (T.neg T.one)) = T.zero) (e5 : (T.add (T.mul s s) (T.neg (T.add (T.add (T.add (T.add T.one T.one) T.one) T.one) T.one))) = T.zero) : ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).add (Quad.quad T (dd T h s)).one (uu T h s)) ((Quad.quad T (dd T h s)).mul (uu T h s) (uu T h s))) ((Quad.quad T (dd T h s)).mul ((Quad.quad T (dd T h s)).mul (uu T h s) (uu T h s)) (uu T h s))) ((Quad.quad T (dd T h s)).mul ((Quad.quad T (dd T h s)).mul ((Quad.quad T (dd T h s)).mul (uu T h s) (uu T h s)) (uu T h s)) (uu T h s))) = (Quad.quad T (dd T h s)).zero := by
  calc ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).add (Quad.quad T (dd T h s)).one (uu T h s)) ((Quad.quad T (dd T h s)).mul (uu T h s) (uu T h s))) ((Quad.quad T (dd T h s)).mul ((Quad.quad T (dd T h s)).mul (uu T h s) (uu T h s)) (uu T h s))) ((Quad.quad T (dd T h s)).mul ((Quad.quad T (dd T h s)).mul ((Quad.quad T (dd T h s)).mul (uu T h s) (uu T h s)) (uu T h s)) (uu T h s))) = (Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).mul ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).mul (uu T h s) (uu T h s)) ((Quad.quad T (dd T h s)).mul (iota T (cc T h s)) (uu T h s))) (Quad.quad T (dd T h s)).one) ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).mul (uu T h s) (uu T h s)) ((Quad.quad T (dd T h s)).mul ((Quad.quad T (dd T h s)).add (Quad.quad T (dd T h s)).one ((Quad.quad T (dd T h s)).neg (iota T (cc T h s)))) (uu T h s))) (Quad.quad T (dd T h s)).one)) ((Quad.quad T (dd T h s)).mul ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).add ((Quad.quad T (dd T h s)).mul (iota T (cc T h s)) (iota T (cc T h s))) ((Quad.quad T (dd T h s)).neg (iota T (cc T h s)))) ((Quad.quad T (dd T h s)).neg (Quad.quad T (dd T h s)).one)) ((Quad.quad T (dd T h s)).mul (uu T h s) (uu T h s))) := by lib_ring
    _ = (Quad.quad T (dd T h s)).zero := by rw [quad_root T h s e2, iota_cc T h s e2 e5]; lib_ring

theorem iota_add (a b : R) : iota T (T.add a b) = (Quad.quad T (dd T h s)).add (iota T a) (iota T b) := by
  apply Prod.ext
  · rfl
  · show T.zero = T.add T.zero T.zero; lib_ring
theorem iota_mul (a b : R) : iota T (T.mul a b) = (Quad.quad T (dd T h s)).mul (iota T a) (iota T b) := by
  apply Prod.ext
  · show T.mul a b = T.add (T.mul a b) (T.mul (dd T h s) (T.mul T.zero T.zero)); lib_ring
  · show T.zero = T.add (T.mul a T.zero) (T.mul T.zero b); lib_ring
theorem iota_neg (a : R) : iota T (T.neg a) = (Quad.quad T (dd T h s)).neg (iota T a) := by
  apply Prod.ext
  · rfl
  · show T.zero = T.neg T.zero; lib_ring
theorem iota_one : iota T T.one = (Quad.quad T (dd T h s)).one := rfl
theorem iota_zero : iota T T.zero = (Quad.quad T (dd T h s)).zero := rfl
end Gen

variable (n m : Nat)

/-- **q ≡ 4 (mod 5) in symbol form over 𝔽_q[√D]**, from 1/2 and √5 in 𝔽_q. -/
theorem quint_sym_inert' (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (hq : ∀ d, Dv d (5 * m + 2 + 1 + 1) → d = 1 ∨ d = 5 * m + 2 + 1 + 1) (hQ : (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero)
    (h s : Zp (5 * m + 2 + 1)) (e2 : ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add h h) ((ring (5 * m + 2 + 1)).neg (ring (5 * m + 2 + 1)).one)) = (ring (5 * m + 2 + 1)).zero) (e5 : ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).mul s s) ((ring (5 * m + 2 + 1)).neg ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add (ring (5 * m + 2 + 1)).one (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one))) = (ring (5 * m + 2 + 1)).zero) :
    Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) (uu (ring (5 * m + 2 + 1)) h s) (Quint14.map5 (iota (ring (5 * m + 2 + 1))) (Quint6.psi n (ring (5 * m + 2 + 1)) w (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one)))
      = (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)).mul (pw (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) ((Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)).mul ((Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)).mul (Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) (uu (ring (5 * m + 2 + 1)) h s) (Quint6.ph5 (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) (Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) (uu (ring (5 * m + 2 + 1)) h s) (Quint6.ph5 (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) (Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) ((Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)).mul (uu (ring (5 * m + 2 + 1)) h s) (uu (ring (5 * m + 2 + 1)) h s)) (Quint6.ph5 (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) (m + 1)) (pw (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) ((Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)).mul (Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) (uu (ring (5 * m + 2 + 1)) h s) (Quint6.ph5 (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) (Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) ((Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)).mul ((Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)).mul ((Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)).mul (uu (ring (5 * m + 2 + 1)) h s) (uu (ring (5 * m + 2 + 1)) h s)) (uu (ring (5 * m + 2 + 1)) h s)) (uu (ring (5 * m + 2 + 1)) h s)) (Quint6.ph5 (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) m) :=
  Quint14.quint_sym_inert n m hpr w hw1 hw5 hq hQ (Quad.quad (ring (5 * m + 2 + 1)) (dd (ring (5 * m + 2 + 1)) h s)) (iota (ring (5 * m + 2 + 1))) (iota_add (ring (5 * m + 2 + 1)) h s) (iota_mul (ring (5 * m + 2 + 1)) h s) (iota_neg (ring (5 * m + 2 + 1)) h s)
    (iota_one (ring (5 * m + 2 + 1)) h s) (iota_zero (ring (5 * m + 2 + 1)) h s) (uu (ring (5 * m + 2 + 1)) h s) (phi5_root (ring (5 * m + 2 + 1)) h s e2 e5)

end Quint15

#print axioms Quint15.cc_rel
#print axioms Quint15.quad_root
#print axioms Quint15.iota_cc
#print axioms Quint15.phi5_root
#print axioms Quint15.iota_add
#print axioms Quint15.iota_mul
#print axioms Quint15.iota_neg
#print axioms Quint15.iota_one
#print axioms Quint15.iota_zero
#print axioms Quint15.quint_sym_inert'
