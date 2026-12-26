/-
  lang/GalCohNorm — LGL Shimura step, piece E4 (the norm of the cyclic group Z/N = Gal(F_(q^N)/F_q)). For the
  Frobenius cocycles c_m of lang/GalCohFrob (c_m(N) = m + F m + ⋯ + F^(N−1) m is the norm N_N(m)):
      F(c_m(n)) = c_m(n) + F^n m − m                              (cyc_F)
  so when F^N m = m the norm is Frobenius-fixed, F(N_N m) = N_N m (norm_fixed: the norm lands in H^0 = M^F), and
  the norm of a coboundary F b − b with F^N b = b vanishes (norm_cob: N_N kills (F − 1)M, so it is defined on
  M/(F − 1)M). Together with lang/GalCohFin these are the pieces of the Tate groups M^F / N M and ker N / (F − 1)M.
    cyc_F, norm_fixed, norm_cob
  Lean 4 core plus lang/GalCohFrob; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohFrob

namespace GalCohNorm

open DetChain LibRing GalCohFrob

section
variable {R : Type} (K : CRing R)

/-- **F(c_m(n)) = c_m(n) + F^n m − m.** -/
theorem cyc_F (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (m : R) :
    ∀ n, F (cyc K F m n) = K.add (cyc K F m n) (K.add (Fpow F n m) (K.neg m))
  | 0 => by
    show F K.zero = K.add K.zero (K.add m (K.neg m))
    rw [hF0]
    lib_ring
  | n + 1 => by
    show F (K.add (cyc K F m n) (Fpow F n m))
      = K.add (K.add (cyc K F m n) (Fpow F n m)) (K.add (F (Fpow F n m)) (K.neg m))
    rw [hF, cyc_F F hF hF0 m n]
    lib_ring

/-- **if F^N m = m the norm c_m(N) is fixed by F.** -/
theorem norm_fixed (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (m : R)
    (N : Nat) (hper : Fpow F N m = m) : F (cyc K F m N) = cyc K F m N := by
  rw [cyc_F K F hF hF0 m N, hper]
  lib_ring

/-- **the norm kills coboundaries: if F^N b = b then c_(F b − b)(N) = 0.** -/
theorem norm_cob (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (b : R)
    (N : Nat) (hper : Fpow F N b = b) : cyc K F (K.add (F b) (K.neg b)) N = K.zero := by
  rw [cyc_cob K F hF hF0 b (K.add (F b) (K.neg b)) rfl N, hper]
  lib_ring

end

end GalCohNorm

#print axioms GalCohNorm.cyc_F
#print axioms GalCohNorm.norm_fixed
#print axioms GalCohNorm.norm_cob
