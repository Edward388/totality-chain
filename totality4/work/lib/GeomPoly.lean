/-
  lib/GeomPoly.lean — T46 shared library, cycle 35: exponentials beat polynomials (summed form).

  YM_LOG (totality3): "polynomial box counts … needs exponential versus polynomial comparison". Without division or limits:
    S r d n  = Σ_{j<n} C(j+d, d) r^j        T d n = Σ_{i<n} C(i+d, d)
    hockey               T d n = C(n+d, d+1)                                     (hockey stick)
    geom0                (1 − r) S r 0 n = 1 − r^n                                (every commutative ring)
    shift                (1 − r) S r (d+1) n = S r d n − r^n T d n               (every commutative ring)
    geom_poly            0 ≤ r, 0 ≤ 1 − r ⇒ (1 − r)^(d+1) · Σ_{j<n} C(j+d, d) r^j ≤ 1   (positive cone)
  I.e. Σ_j C(j+d,d) r^j ≤ (1 − r)^(−d−1): a geometric series with polynomial weight (j+1)…(j+d)/d! is bounded by one constant.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.OField
import lib.Fermat
import lib.LinComb

namespace LibGeomPoly
open DetChain LibRing LibCS LibGron LibBinom

/-! ## Hockey stick (natural numbers) -/

def T (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => T d n + C (n + d) d

theorem hockey (d : Nat) : ∀ n, T d n = C (n + d) (d + 1)
  | 0 => by
    show 0 = C (0 + d) (d + 1)
    rw [show 0 + d = d by lib_nat]
    exact (C_gt d 0).symm
  | n + 1 => by
    show T d n + C (n + d) d = C (n + 1 + d) (d + 1)
    rw [hockey d n, show n + 1 + d = (n + d) + 1 by lib_nat, pascal]
    lib_nat

/-! ## Identities in a commutative ring -/

section Ring
variable {R : Type} (K : CRing R)

def S (r : R) (d : Nat) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (S r d n) (K.mul (castN K (C (n + d) d)) (pw K r n))

theorem geom0 (r : R) : ∀ n, K.mul (sub K K.one r) (S K r 0 n) = sub K K.one (pw K r n)
  | 0 => by show K.mul (sub K K.one r) K.zero = sub K K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (sub K K.one r) (K.add (S K r 0 n) (K.mul (castN K (C (n + 0) 0)) (pw K r n)))
      = sub K K.one (K.mul (pw K r n) r)
    rw [C_zero_right]
    show K.mul (sub K K.one r) (K.add (S K r 0 n) (K.mul (K.add K.one K.zero) (pw K r n))) = _
    have ih := geom0 r n
    lib_lc K [ih] [K.one]

theorem shift (r : R) (d : Nat) : ∀ n,
    K.mul (sub K K.one r) (S K r (d + 1) n) = sub K (S K r d n) (K.mul (pw K r n) (castN K (T d n)))
  | 0 => by
    show K.mul (sub K K.one r) K.zero = sub K K.zero (K.mul K.one (castN K 0)); show _ = sub K K.zero (K.mul K.one K.zero)
    lib_ring
  | n + 1 => by
    have ih := shift r d n
    -- C(n+d+1, d+1) = T d (n+1) = T d n + C(n+d, d)
    have hC : castN K (C (n + (d + 1)) (d + 1)) = K.add (castN K (T d n)) (castN K (C (n + d) d)) := by
      rw [← LibBinom.castN_add]
      congr 1
      rw [show n + (d + 1) = (n + d) + 1 by lib_nat, hockey d n, show C (n + d + 1) (d + 1) = C (n + d) d + C (n + d) (d + 1) from rfl]
      lib_nat
    show K.mul (sub K K.one r) (K.add (S K r (d + 1) n) (K.mul (castN K (C (n + (d + 1)) (d + 1))) (pw K r n)))
      = sub K (K.add (S K r d n) (K.mul (castN K (C (n + d) d)) (pw K r n)))
          (K.mul (K.mul (pw K r n) r) (castN K (T d n + C (n + d) d)))
    rw [hC, LibBinom.castN_add]
    lib_lc K [ih] [K.one]

end Ring

/-! ## Inequalities -/

variable {R : Type} (K : CRing R) (P : Pos K)

theorem nn_pw (x : R) (hx : P.nn x) : ∀ n, P.nn (pw K x n)
  | 0 => LibOF.nn_one K P
  | n + 1 => P.nn_mul _ _ (nn_pw x hx n) hx

/-- **Exponentials beat polynomials.** 0 ≤ r ≤ 1 ⇒ (1 − r)^(d+1) Σ_{j<n} C(j+d,d) r^j ≤ 1. -/
theorem geom_poly (r : R) (hr : P.nn r) (h1r : P.nn (sub K K.one r)) :
    ∀ d n, le K P (K.mul (pw K (sub K K.one r) (d + 1)) (S K r d n)) K.one
  | 0, n => by
    unfold le
    rw [show K.mul (pw K (sub K K.one r) (0 + 1)) (S K r 0 n) = K.mul (sub K K.one r) (S K r 0 n) by
      show K.mul (K.mul K.one (sub K K.one r)) (S K r 0 n) = _; lib_ring, geom0]
    rw [show sub K K.one (sub K K.one (pw K r n)) = pw K r n by lib_ring]
    exact nn_pw K P r hr n
  | d + 1, n => by
    have ih := geom_poly r hr h1r d n
    unfold le at ih ⊢
    -- (1−r)^(d+2) S_{d+1} = (1−r)^(d+1) (S_d − r^n T)
    have e : K.mul (pw K (sub K K.one r) (d + 1 + 1)) (S K r (d + 1) n)
        = sub K (K.mul (pw K (sub K K.one r) (d + 1)) (S K r d n))
            (K.mul (pw K (sub K K.one r) (d + 1)) (K.mul (pw K r n) (castN K (T d n)))) := by
      have hs := shift K r d n
      show K.mul (K.mul (pw K (sub K K.one r) (d + 1)) (sub K K.one r)) (S K r (d + 1) n) = _
      lib_lc K [hs] [pw K (sub K K.one r) (d + 1)]
    rw [e, show sub K K.one (sub K (K.mul (pw K (sub K K.one r) (d + 1)) (S K r d n))
          (K.mul (pw K (sub K K.one r) (d + 1)) (K.mul (pw K r n) (castN K (T d n)))))
        = K.add (sub K K.one (K.mul (pw K (sub K K.one r) (d + 1)) (S K r d n)))
            (K.mul (pw K (sub K K.one r) (d + 1)) (K.mul (pw K r n) (castN K (T d n)))) by lib_ring]
    exact P.nn_add _ _ ih (P.nn_mul _ _ (nn_pw K P _ h1r _) (P.nn_mul _ _ (nn_pw K P r hr n) (LibOF.nn_castN K P _)))

end LibGeomPoly

#print axioms LibGeomPoly.hockey
#print axioms LibGeomPoly.geom0
#print axioms LibGeomPoly.shift
#print axioms LibGeomPoly.geom_poly

#print axioms LibGeomPoly.nn_pw
