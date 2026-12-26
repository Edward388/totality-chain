/-
  lang/GalCohTrans — LGL Shimura step, piece E4 (transitivity of norms in the tower F_q ⊂ F_(q^N) ⊂ F_(q^(N k))).
  With G = F^N the Frobenius of F_(q^N) and c_m(n) = m + F m + ⋯ + F^(n−1) m the norm cocycle of lang/GalCohFrob:
      F^(a + j) x = F^j (F^a x)                         (fpow_after)
      G^k x = F^(N k) x                                  (gpow)
      c_m(N k) = c^G_(c_m(N))(k)                         (norm_trans: N_(Nk) = N^G_k ∘ N_N, no periodicity needed)
  and if F^N m = m the outer norm is multiplication by k on the fixed vector c_m(N):
      F x = x ⇒ F^j x = x                                (fpow_fix)
      c_m(N k) = k · c_m(N)                              (norm_mult)
    fpow_after, gpow, norm_trans, fpow_fix, norm_mult
  Lean 4 core plus lang/GalCohNorm, lang/GalCohVan; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohNorm
import lang.GalCohVan

namespace GalCohTrans

open DetChain LibRing GalCohFrob

section
variable {R : Type} (K : CRing R)

theorem fpow_after (F : R → R) : ∀ j a (x : R), Fpow F (a + j) x = Fpow F j (Fpow F a x)
  | 0, _, _ => rfl
  | j + 1, a, x => congrArg F (fpow_after F j a x)

/-- **G^k = F^(N k) for G = F^N.** -/
theorem gpow (F : R → R) (N : Nat) : ∀ k (x : R), Fpow (Fpow F N) k x = Fpow F (N * k) x
  | 0, _ => rfl
  | k + 1, x => by
    show Fpow F N (Fpow (Fpow F N) k x) = Fpow F (N * k + N) x
    rw [gpow F N k x, fpow_after F N (N * k) x]

/-- **transitivity of norms: c_m(N k) = c^(F^N)_(c_m(N))(k).** -/
theorem norm_trans (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (m : R)
    (N : Nat) : ∀ k, cyc K F m (N * k) = cyc K (Fpow F N) (cyc K F m N) k
  | 0 => rfl
  | k + 1 => by
    show cyc K F m (N * k + N) = K.add (cyc K (Fpow F N) (cyc K F m N) k) (Fpow (Fpow F N) k (cyc K F m N))
    rw [cyc_cocycle K F hF hF0 m (N * k) N, norm_trans F hF hF0 m N k, gpow F N k]

theorem fpow_fix (F : R → R) (x : R) (hx : F x = x) : ∀ j, Fpow F j x = x
  | 0 => rfl
  | j + 1 => by
    show F (Fpow F j x) = x
    rw [fpow_fix F x hx j, hx]

/-- **if F^N m = m then c_m(N k) = k · c_m(N).** -/
theorem norm_mult (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (m : R)
    (N : Nat) (hper : Fpow F N m = m) : ∀ k, cyc K F m (N * k) = K.mul (GalCohVan.nR K k) (cyc K F m N)
  | 0 => by
    show K.zero = K.mul K.zero (cyc K F m N)
    lib_ring
  | k + 1 => by
    show cyc K F m (N * k + N) = K.mul (K.add (GalCohVan.nR K k) K.one) (cyc K F m N)
    rw [cyc_cocycle K F hF hF0 m (N * k) N, norm_mult F hF hF0 m N hper k,
      fpow_fix F (cyc K F m N) (GalCohNorm.norm_fixed K F hF hF0 m N hper) (N * k)]
    lib_ring

end

end GalCohTrans

#print axioms GalCohTrans.fpow_after
#print axioms GalCohTrans.gpow
#print axioms GalCohTrans.norm_trans
#print axioms GalCohTrans.fpow_fix
#print axioms GalCohTrans.norm_mult
