/-
  lang/GalCohH1 — LGL Shimura step, piece E4 (Galois cohomology of the Frobenius): the group structure on H¹.
  The cocycle c_m of lang/GalCohFrob is additive in m (cyc_add, cyc_neg), so m ↦ c_m is a homomorphism M → Z¹;
  changing m by a coboundary F b − b changes c_m by the coboundary k ↦ F^k b − b (cyc_cohom), so H¹ = M / (F − 1) M;
  for the trivial action (F = id) c_m(k) = k·m (Fpow_id, cyc_triv): H¹ = Hom(ℤ, M) = M, the unramified case.
    cyc_add, cyc_neg, cyc_cohom, Fpow_id, cyc_triv
  Lean 4 core plus lang/GalCohFrob; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohFrob

namespace GalCohH1

open DetChain LibRing GalCohFrob

section
variable {R : Type} (K : CRing R)

/-- **c_(m₁ + m₂) = c_(m₁) + c_(m₂).** -/
theorem cyc_add (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (m₁ m₂ : R) :
    ∀ n, cyc K F (K.add m₁ m₂) n = K.add (cyc K F m₁ n) (cyc K F m₂ n)
  | 0 => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | n + 1 => by
    show K.add (cyc K F (K.add m₁ m₂) n) (Fpow F n (K.add m₁ m₂))
      = K.add (K.add (cyc K F m₁ n) (Fpow F n m₁)) (K.add (cyc K F m₂ n) (Fpow F n m₂))
    rw [cyc_add F hF m₁ m₂ n, Fpow_add K F hF]
    lib_ring

/-- **c_(−m) = −c_m.** -/
theorem cyc_neg (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (m : R) :
    ∀ n, cyc K F (K.neg m) n = K.neg (cyc K F m n)
  | 0 => by
    show K.zero = K.neg K.zero
    lib_ring
  | n + 1 => by
    show K.add (cyc K F (K.neg m) n) (Fpow F n (K.neg m)) = K.neg (K.add (cyc K F m n) (Fpow F n m))
    rw [cyc_neg F hF hF0 m n, Fpow_neg K F hF hF0]
    lib_ring

/-- **cohomologous representatives: m' = m + (F b − b) gives c_(m') = c_m + (F^k b − b).** -/
theorem cyc_cohom (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero)
    (m b : R) (k : Nat) :
    cyc K F (K.add m (K.add (F b) (K.neg b))) k = K.add (cyc K F m k) (K.add (Fpow F k b) (K.neg b)) := by
  rw [cyc_add K F hF m (K.add (F b) (K.neg b)) k, cyc_cob K F hF hF0 b _ rfl k]

/-- F = id gives F^n = id. -/
theorem Fpow_id (F : R → R) (hid : ∀ x, F x = x) : ∀ n x, Fpow F n x = x
  | 0, _ => rfl
  | n + 1, x => by
    show F (Fpow F n x) = x
    rw [hid, Fpow_id F hid n x]

/-- n · m. -/
def nsm (m : R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (nsm m n) m

/-- **trivial action: c_m(n) = n · m.** -/
theorem cyc_triv (F : R → R) (hid : ∀ x, F x = x) (m : R) : ∀ n, cyc K F m n = nsm K m n
  | 0 => rfl
  | n + 1 => by
    show K.add (cyc K F m n) (Fpow F n m) = K.add (nsm K m n) m
    rw [cyc_triv F hid m n, Fpow_id F hid n m]

end

end GalCohH1

#print axioms GalCohH1.cyc_add
#print axioms GalCohH1.cyc_neg
#print axioms GalCohH1.cyc_cohom
#print axioms GalCohH1.Fpow_id
#print axioms GalCohH1.nsm
#print axioms GalCohH1.cyc_triv
