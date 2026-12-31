/-
  lib/QuadExt.lean — T46 shared library, cycle 28: quadratic extension ring R[√n] and Frobenius = conjugation over 𝔽_p.

  LANGLANDS_LOG: "𝔽_p[x]/(x² − n) via Poly — needs quotients". Instead of a quotient, use pairs (u, v) ↦ u + v√n:
    qR K n : CRing (R × R)      (u₁,v₁)(u₂,v₂) = (u₁u₂ + n v₁v₂, u₁v₂ + v₁u₂)
    conj, norm                  conjugate (u, −v), norm u² − n v²
    norm_mul                    N(xy) = N(x) N(y)
    mul_conj                    x · x̄ = (N x, 0)
    pw_base, pw_root            (u,0)^j = (u^j, 0),  √n^(2j+1) = (0, n^j)
    castN_q                     castN (qR) m = (castN m, 0)
    frob_conj                   p = 2m + 3 prime, K = 𝔽_p, n^((p−1)/2) = −1 (non-residue) ⇒ x^p = x̄ for all x
  (Frobenius, on top of Euler's criterion and Fermat.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Frob
import lib.EulerCrit

namespace LibQuad
open DetChain LibRing

variable {R : Type} (K : CRing R) (n : R)

theorem pext {p q : R × R} (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

def qR : CRing (R × R) where
  add x y := (K.add x.1 y.1, K.add x.2 y.2)
  mul x y := (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2)), K.add (K.mul x.1 y.2) (K.mul x.2 y.1))
  neg x := (K.neg x.1, K.neg x.2)
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc x y z := pext (by show K.add (K.add x.1 y.1) z.1 = K.add x.1 (K.add y.1 z.1); lib_ring)
    (by show K.add (K.add x.2 y.2) z.2 = K.add x.2 (K.add y.2 z.2); lib_ring)
  add_comm x y := pext (by show K.add x.1 y.1 = K.add y.1 x.1; lib_ring) (by show K.add x.2 y.2 = K.add y.2 x.2; lib_ring)
  zero_add x := pext (by show K.add K.zero x.1 = x.1; lib_ring) (by show K.add K.zero x.2 = x.2; lib_ring)
  add_neg x := pext (by show K.add x.1 (K.neg x.1) = K.zero; lib_ring) (by show K.add x.2 (K.neg x.2) = K.zero; lib_ring)
  mul_assoc x y z := pext
    (by
      show K.add (K.mul (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2))) z.1)
          (K.mul n (K.mul (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) z.2))
        = K.add (K.mul x.1 (K.add (K.mul y.1 z.1) (K.mul n (K.mul y.2 z.2))))
          (K.mul n (K.mul x.2 (K.add (K.mul y.1 z.2) (K.mul y.2 z.1))))
      lib_ring)
    (by
      show K.add (K.mul (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2))) z.2)
          (K.mul (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) z.1)
        = K.add (K.mul x.1 (K.add (K.mul y.1 z.2) (K.mul y.2 z.1)))
          (K.mul x.2 (K.add (K.mul y.1 z.1) (K.mul n (K.mul y.2 z.2))))
      lib_ring)
  mul_comm x y := pext
    (by show K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2)) = K.add (K.mul y.1 x.1) (K.mul n (K.mul y.2 x.2)); lib_ring)
    (by show K.add (K.mul x.1 y.2) (K.mul x.2 y.1) = K.add (K.mul y.1 x.2) (K.mul y.2 x.1); lib_ring)
  one_mul x := pext
    (by show K.add (K.mul K.one x.1) (K.mul n (K.mul K.zero x.2)) = x.1; lib_ring)
    (by show K.add (K.mul K.one x.2) (K.mul K.zero x.1) = x.2; lib_ring)
  distrib x y z := pext
    (by
      show K.add (K.mul x.1 (K.add y.1 z.1)) (K.mul n (K.mul x.2 (K.add y.2 z.2)))
        = K.add (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2))) (K.add (K.mul x.1 z.1) (K.mul n (K.mul x.2 z.2)))
      lib_ring)
    (by
      show K.add (K.mul x.1 (K.add y.2 z.2)) (K.mul x.2 (K.add y.1 z.1))
        = K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.add (K.mul x.1 z.2) (K.mul x.2 z.1))
      lib_ring)

def conj (x : R × R) : R × R := (x.1, K.neg x.2)

def norm (x : R × R) : R := sub K (K.mul x.1 x.1) (K.mul n (K.mul x.2 x.2))

theorem norm_mul (x y : R × R) : norm K n ((qR K n).mul x y) = K.mul (norm K n x) (norm K n y) := by
  show sub K (K.mul (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2))) (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2))))
      (K.mul n (K.mul (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.add (K.mul x.1 y.2) (K.mul x.2 y.1))))
    = K.mul (sub K (K.mul x.1 x.1) (K.mul n (K.mul x.2 x.2))) (sub K (K.mul y.1 y.1) (K.mul n (K.mul y.2 y.2)))
  lib_ring

theorem mul_conj (x : R × R) : (qR K n).mul x (conj K x) = (norm K n x, K.zero) := by
  apply pext
  · show K.add (K.mul x.1 x.1) (K.mul n (K.mul x.2 (K.neg x.2))) = sub K (K.mul x.1 x.1) (K.mul n (K.mul x.2 x.2))
    lib_ring
  · show K.add (K.mul x.1 (K.neg x.2)) (K.mul x.2 x.1) = K.zero
    lib_ring

theorem pw_base (u : R) : ∀ j, pw (qR K n) (u, K.zero) j = (pw K u j, K.zero)
  | 0 => rfl
  | j + 1 => by
    show (qR K n).mul (pw (qR K n) (u, K.zero) j) (u, K.zero) = (K.mul (pw K u j) u, K.zero)
    rw [pw_base u j]
    apply pext
    · show K.add (K.mul (pw K u j) u) (K.mul n (K.mul K.zero K.zero)) = K.mul (pw K u j) u; lib_ring
    · show K.add (K.mul (pw K u j) K.zero) (K.mul K.zero u) = K.zero; lib_ring

/-- √n^(2j+1) = (0, n^j). -/
theorem pw_root : ∀ j, pw (qR K n) (K.zero, K.one) (2 * j + 1) = (K.zero, pw K n j)
  | 0 => by
    apply pext
    · show K.add (K.mul K.one K.zero) (K.mul n (K.mul K.zero K.one)) = K.zero; lib_ring
    · show K.add (K.mul K.one K.one) (K.mul K.zero K.zero) = K.one; lib_ring
  | j + 1 => by
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by lib_nat]
    show (qR K n).mul ((qR K n).mul (pw (qR K n) (K.zero, K.one) (2 * j + 1)) (K.zero, K.one)) (K.zero, K.one)
      = (K.zero, K.mul (pw K n j) n)
    rw [pw_root j]
    apply pext
    · show K.add (K.mul (K.add (K.mul K.zero K.zero) (K.mul n (K.mul (pw K n j) K.one))) K.zero)
          (K.mul n (K.mul (K.add (K.mul K.zero K.one) (K.mul (pw K n j) K.zero)) K.one)) = K.zero
      lib_ring
    · show K.add (K.mul (K.add (K.mul K.zero K.zero) (K.mul n (K.mul (pw K n j) K.one))) K.one)
          (K.mul (K.add (K.mul K.zero K.one) (K.mul (pw K n j) K.zero)) K.zero) = K.mul (pw K n j) n
      lib_ring

theorem castN_q : ∀ m, castN (qR K n) m = (castN K m, K.zero)
  | 0 => rfl
  | m + 1 => by
    show (qR K n).add (qR K n).one (castN (qR K n) m) = (K.add K.one (castN K m), K.zero)
    rw [castN_q m]
    apply pext
    · rfl
    · show K.add K.zero K.zero = K.zero; lib_ring

/-! ## Frobenius = conjugation over 𝔽_p -/

section Fp
open LibMod LibZp LibEulerCrit
variable (m : Nat)

/-- **Frobenius = conjugation.** If p = 2m + 3 is prime and n is a non-residue (n^((p−1)/2) = −1), then x^p = x̄ in 𝔽_p[√n]. -/
theorem frob_conj (hp : Prime1 (k m)) (n : ZN (k m))
    (hn : pw (znR (k m)) n (m + 1) = (znR (k m)).neg (znR (k m)).one) (x : ZN (k m) × ZN (k m)) :
    pw (qR (znR (k m)) n) x (k m + 1) = conj (znR (k m)) x := by
  let F := znR (k m)
  let Q := qR F n
  have h0 : castN F (k m + 1) = F.zero :=
    eq_zero_of_val (k m) ((LibFermat.castN_val (k m) (k m + 1)).trans
      (md_zero_of_dvd (pos (k m)) (LibGcd.dvd_refl' _)))
  have hc : castN Q (k m + 1) = Q.zero := by
    rw [castN_q, h0]; rfl
  -- x = (u,0) + (v,0)·√n
  have hx : x = Q.add (x.1, F.zero) (Q.mul (x.2, F.zero) (F.zero, F.one)) := by
    apply pext
    · show x.1 = F.add x.1 (F.add (F.mul x.2 F.zero) (F.mul n (F.mul F.zero F.one))); lib_ring
    · show x.2 = F.add F.zero (F.add (F.mul x.2 F.one) (F.mul F.zero F.zero)); lib_ring
  conv => lhs; rw [hx]
  rw [LibFrob.frob_add Q (k m) hp hc, LibFrob.frob_mul, pw_base, pw_base,
    LibFermat.fermat (k m) hp, LibFermat.fermat (k m) hp]
  rw [show k m + 1 = 2 * (m + 1) + 1 from rfl, pw_root, hn]
  apply pext
  · show F.add x.1 (F.add (F.mul x.2 F.zero) (F.mul n (F.mul F.zero (F.neg F.one)))) = x.1
    lib_ring
  · show F.add F.zero (F.add (F.mul x.2 (F.neg F.one)) (F.mul F.zero F.zero)) = F.neg x.2
    lib_ring

end Fp

end LibQuad

#print axioms LibQuad.norm_mul
#print axioms LibQuad.mul_conj
#print axioms LibQuad.pw_root
#print axioms LibQuad.frob_conj

#print axioms LibQuad.pext
#print axioms LibQuad.pw_base
#print axioms LibQuad.castN_q
