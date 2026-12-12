/-
  lib/Sym2Rec.lean — T46 shared library, cycle 459 (G125): three-term recurrence for power sums of the symmetric square.

  Any commutative ring, A 2×2 (t, d, u = t² − d), σ_j = tr (Sym²A)^j:
    sym2_rec    σ_{k+4} − u σ_{k+3} + d u σ_{k+2} − d³ σ_{k+1} = 0
  (Substituting the recurrence of s into σ_j = s_j² − d^j (Sym2.tr_s2_pow) gives a polynomial identity:
   a²(u² − ut² + du) + b²(t²d² − ud² − d³) = 0 — characteristic polynomial x³ − ux² + dux − d³ = (x − α²)(x − αβ)(x − β²).)
  Lean 4 core only, no axioms.
-/
import lib.KronOne

namespace LibSym2Rec
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPsum2

variable {R : Type} (K : CRing R)

/-- **σ_{k+4} − uσ_{k+3} + duσ_{k+2} − d³σ_{k+1} = 0.** -/
theorem sym2_rec (A : Nat → Nat → R) (k : Nat) :
    let t := K.add (A 0 0) (A 1 1)
    let d := K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))
    let u := K.add (K.mul t t) (K.neg d)
    let σ := fun j => trace (toSemi K) 3 (mpow (toSemi K) 3 (LibSym2.s2 K A) j)
    K.add (K.add (K.add (σ (k + 4)) (K.neg (K.mul u (σ (k + 3))))) (K.mul (K.mul d u) (σ (k + 2))))
      (K.neg (K.mul (K.mul (K.mul d d) d) (σ (k + 1)))) = K.zero := by
  intro t d u σ
  show K.add (K.add (K.add (trace (toSemi K) 3 (mpow (toSemi K) 3 (LibSym2.s2 K A) (k + 3 + 1)))
      (K.neg (K.mul u (trace (toSemi K) 3 (mpow (toSemi K) 3 (LibSym2.s2 K A) (k + 2 + 1))))))
      (K.mul (K.mul d u) (trace (toSemi K) 3 (mpow (toSemi K) 3 (LibSym2.s2 K A) (k + 1 + 1)))))
    (K.neg (K.mul (K.mul (K.mul d d) d) (trace (toSemi K) 3 (mpow (toSemi K) 3 (LibSym2.s2 K A) (k + 1))))) = K.zero
  rw [LibSym2.tr_s2_pow, LibSym2.tr_s2_pow, LibSym2.tr_s2_pow, LibSym2.tr_s2_pow,
    LibTrace2.tr_pow, LibTrace2.tr_pow, LibTrace2.tr_pow, LibTrace2.tr_pow, det_two]
  show K.add (K.add (K.add (K.add (K.mul (s K t d (k + 1 + 2 + 1)) (s K t d (k + 1 + 2 + 1))) (K.neg (pw K d (k + 1 + 2 + 1))))
      (K.neg (K.mul u (K.add (K.mul (s K t d (k + 1 + 2)) (s K t d (k + 1 + 2))) (K.neg (pw K d (k + 1 + 2)))))))
      (K.mul (K.mul d u) (K.add (K.mul (s K t d (k + 1 + 1)) (s K t d (k + 1 + 1))) (K.neg (pw K d (k + 1 + 1))))))
    (K.neg (K.mul (K.mul (K.mul d d) d) (K.add (K.mul (s K t d (k + 1)) (s K t d (k + 1))) (K.neg (pw K d (k + 1)))))) = K.zero
  show K.add (K.add (K.add (K.add (K.mul (K.add (K.mul t (K.add (K.mul t (s K t d (k + 2))) (K.neg (K.mul d (s K t d (k + 1))))))
        (K.neg (K.mul d (s K t d (k + 2)))))
        (K.add (K.mul t (K.add (K.mul t (s K t d (k + 2))) (K.neg (K.mul d (s K t d (k + 1)))))) (K.neg (K.mul d (s K t d (k + 2))))))
        (K.neg (K.mul (K.mul (K.mul (pw K d (k + 1)) d) d) d)))
      (K.neg (K.mul u (K.add (K.mul (K.add (K.mul t (s K t d (k + 2))) (K.neg (K.mul d (s K t d (k + 1)))))
        (K.add (K.mul t (s K t d (k + 2))) (K.neg (K.mul d (s K t d (k + 1)))))) (K.neg (K.mul (K.mul (pw K d (k + 1)) d) d))))))
      (K.mul (K.mul d u) (K.add (K.mul (s K t d (k + 2)) (s K t d (k + 2))) (K.neg (K.mul (pw K d (k + 1)) d)))))
    (K.neg (K.mul (K.mul (K.mul d d) d) (K.add (K.mul (s K t d (k + 1)) (s K t d (k + 1))) (K.neg (pw K d (k + 1)))))) = K.zero
  generalize s K t d (k + 2) = a
  generalize s K t d (k + 1) = b
  generalize pw K d (k + 1) = D
  show _ = K.zero
  simp only [u]
  lib_ring

end LibSym2Rec

#print axioms LibSym2Rec.sym2_rec
