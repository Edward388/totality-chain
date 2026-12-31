/-
  lib/SU2Adams.lean — T46 shared library, cycle 565 (G267, G268): power sums and characters, twisting of characters.

  Any commutative ring, χ = SU2Char.chi t d, s = Psum2.s t d (s₀ = 2, s₁ = t, s_{k+2} = t s_{k+1} − d s_k = tr A^k):
    s_chi       s_{k+2} = χ_{k+2} − d χ_k,  s₁ = χ₁            (Adams operations: traces of Frobenius powers in terms of characters)
    chi_twist   χ_n(ct, c²d) = cⁿ χ_n(t, d)                      (unramified twist)
    sym2_euler_chi   det(I − x Sym²A) = 1 − χ₂x + dχ₂x² − d³x³                     (G266)
    sym3_euler_chi   det(I − x Sym³A) = 1 − χ₃x + (dχ₄ + d³)x² − d³χ₃x³ + d⁶x⁴
  (Two-step induction, lib_ring.)
  Lean 4 core only, no axioms.
-/
import lib.SU2Trace

namespace LibSU2Adams
open DetChain LibRing LibDet LibPsum2 LibSU2Char

variable {R : Type} (K : CRing R) (t d : R)

theorem s_one : s K t d 1 = chi K t d 1 := by
  show t = K.add (K.mul t K.one) (K.neg (K.mul d K.zero)); lib_ring

/-- **s_{k+2} = χ_{k+2} − d χ_k.** -/
theorem s_chi : ∀ k, s K t d (k + 2) = K.add (chi K t d (k + 2)) (K.neg (K.mul d (chi K t d k)))
    ∧ s K t d (k + 3) = K.add (chi K t d (k + 3)) (K.neg (K.mul d (chi K t d (k + 1))))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one)))
        = K.add (K.add (K.mul t (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d K.one))) (K.neg (K.mul d K.one))
      lib_ring
    · show K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t))
        = K.add (K.add (K.mul t (K.add (K.mul t (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))) (K.neg (K.mul d K.one))))
            (K.neg (K.mul d (K.add (K.mul t K.one) (K.neg (K.mul d K.zero))))))
          (K.neg (K.mul d (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))))
      lib_ring
  | k + 1 => by
    have ⟨h0, h1⟩ := s_chi k
    refine ⟨h1, ?_⟩
    have e : s K t d (k + 4) = K.add (K.mul t (s K t d (k + 3))) (K.neg (K.mul d (s K t d (k + 2)))) := rfl
    show s K t d (k + 4) = K.add (chi K t d (k + 4)) (K.neg (K.mul d (chi K t d (k + 2))))
    rw [e, h0, h1]
    have r4 : chi K t d (k + 4) = K.add (K.mul t (chi K t d (k + 3))) (K.neg (K.mul d (chi K t d (k + 2)))) := chi_rec K t d (k + 2)
    have r2 : chi K t d (k + 2) = K.add (K.mul t (chi K t d (k + 1))) (K.neg (K.mul d (chi K t d k))) := chi_rec K t d k
    rw [r4, r2]
    generalize chi K t d (k + 3) = a3; generalize chi K t d (k + 1) = a1; generalize chi K t d k = a0
    lib_ring

/-- **χ_n(ct, c²d) = cⁿ χ_n(t, d).** -/
theorem chi_twist (c : R) : ∀ n, chi K (K.mul c t) (K.mul (K.mul c c) d) n = K.mul (pw K c n) (chi K t d n)
    ∧ chi K (K.mul c t) (K.mul (K.mul c c) d) (n + 1) = K.mul (pw K c (n + 1)) (chi K t d (n + 1))
  | 0 => by
    refine ⟨?_, ?_⟩
    · show K.one = K.mul K.one K.one; lib_ring
    · show K.add (K.mul (K.mul c t) K.one) (K.neg (K.mul (K.mul (K.mul c c) d) K.zero))
        = K.mul (K.mul K.one c) (K.add (K.mul t K.one) (K.neg (K.mul d K.zero)))
      lib_ring
  | n + 1 => by
    have ⟨h0, h1⟩ := chi_twist c n
    refine ⟨h1, ?_⟩
    have e : chi K (K.mul c t) (K.mul (K.mul c c) d) (n + 2)
        = K.add (K.mul (K.mul c t) (chi K (K.mul c t) (K.mul (K.mul c c) d) (n + 1)))
            (K.neg (K.mul (K.mul (K.mul c c) d) (chi K (K.mul c t) (K.mul (K.mul c c) d) n))) := rfl
    have r : chi K t d (n + 2) = K.add (K.mul t (chi K t d (n + 1))) (K.neg (K.mul d (chi K t d n))) := rfl
    show chi K (K.mul c t) (K.mul (K.mul c c) d) (n + 2) = K.mul (K.mul (K.mul (pw K c n) c) c) (chi K t d (n + 2))
    rw [e, h0, h1, r]
    show K.add (K.mul (K.mul c t) (K.mul (K.mul (pw K c n) c) (chi K t d (n + 1)))) _ = _
    generalize pw K c n = p; generalize chi K t d (n + 1) = a; generalize chi K t d n = b
    lib_ring

/-- **det(I − x Sym²A) = 1 − χ₂x + dχ₂x² − d³x³.** -/
theorem sym2_euler_chi (A : Nat → Nat → R) (x : R) :
    det K 3 (LibEulerSum.imx K (LibSym2.s2 K A) x) = K.add (K.add (K.add K.one (K.neg (K.mul (chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 2) x))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 2)) (K.mul x x))) (K.neg (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.mul x x) x))) := by
  rw [show det K 3 (LibEulerSum.imx K (LibSym2.s2 K A) x) = det K 3 (LibSym2Euler.im3 K A x) from rfl, LibSym2Euler.det_sym2_euler]
  show _ = K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one))) x))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one)))) (K.mul x x))) (K.neg (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.mul x x) x)))
  generalize (K.add (A 0 0) (A 1 1)) = t
  generalize (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) = d
  lib_ring

/-- **det(I − x Sym³A) = 1 − χ₃x + (dχ₄ + d³)x² − d³χ₃x³ + d⁶x⁴.** -/
theorem sym3_euler_chi (A : Nat → Nat → R) (x : R) :
    det K 4 (LibEulerSum.imx K (LibSym3.s3 K A) x) = K.add (K.add (K.add (K.add K.one (K.neg (K.mul (chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 3) x))) (K.mul (K.add (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 4)) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.mul x x))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (chi K (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) 3)) (K.mul (K.mul x x) x)))) (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.mul (K.mul x x) (K.mul x x))) := by
  rw [show det K 4 (LibEulerSum.imx K (LibSym3.s3 K A) x) = det K 4 (LibSym3Euler.im4 K A x) from rfl, LibSym3Euler.det_sym3_euler]
  show _ = K.add (K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))))) x))) (K.mul (K.add (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero))))))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one))))))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.mul x x))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.one)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) K.one) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) K.zero))))))) (K.mul (K.mul x x) x)))) (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.mul (K.mul x x) (K.mul x x)))
  generalize (K.add (A 0 0) (A 1 1)) = t
  generalize (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) = d
  lib_ring

end LibSU2Adams

#print axioms LibSU2Adams.s_chi
#print axioms LibSU2Adams.chi_twist
#print axioms LibSU2Adams.sym2_euler_chi
#print axioms LibSU2Adams.sym3_euler_chi

#print axioms LibSU2Adams.s_one
