/-
  lang/GalCohConnEx2 — LGL Shimura step, piece E4 (the degree 1 part of the long exact sequence of a short exact
  sequence A → B → C of Frobenius modules, A = ker p, completing lang/GalCohConnEx):
      m ∈ A (p m = 0)  ⇒  p_* c_m = 0                                     (comp_zero: H^1(A) → H^1(B) → H^1(C) is 0)
      p m = F' c − c, p b0 = c  ⇒  m' = m + (F(−b0) + b0) lies in A and c_m ∼ c_(m')
                                                                          (exact_H1B: exact at H^1(B))
  so H^0(B) → H^0(C) → H^1(A) → H^1(B) → H^1(C) is exact on cocycles.
    al0, al1, cyc_zero, comp_zero, exact_H1B
  Lean 4 core plus lang/GalCohFun, lang/GalCohInfRes; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohFun
import lang.GalCohInfRes

namespace GalCohConnEx2

open DetChain LibRing GalCohFrob GalCohInfRes

section
variable {R : Type} (K : CRing R)

theorem al0 (z : R) (h : z = K.zero) : K.zero = K.add z (K.neg K.zero) := by
  rw [h]
  lib_ring

theorem al1 (Fc c : R) : K.add (K.add Fc (K.neg c)) (K.add (K.neg Fc) (K.neg (K.neg c))) = K.zero := by lib_ring

/-- the cocycle of 0 vanishes. -/
theorem cyc_zero (F' : R → R) (hF' : ∀ x y, F' (K.add x y) = K.add (F' x) (F' y)) (hF0' : F' K.zero = K.zero) (k : Nat) : cyc K F' K.zero k = K.zero := by
  rw [cyc_cob K F' hF' hF0' K.zero K.zero (al0 K (F' K.zero) hF0') k, Fpow_zero K F' hF0']
  exact (al0 K K.zero rfl).symm

/-- **H^1(A) → H^1(B) → H^1(C) is zero.** -/
theorem comp_zero (F F' p : R → R) (hF' : ∀ x y, F' (K.add x y) = K.add (F' x) (F' y)) (hF0' : F' K.zero = K.zero)
    (hpa : ∀ x y, p (K.add x y) = K.add (p x) (p y)) (hp0 : p K.zero = K.zero) (hpF : ∀ x, p (F x) = F' (p x))
    (m : R) (hm : p m = K.zero) (k : Nat) : p (cyc K F m k) = K.zero := by
  rw [GalCohFun.cyc_map K K F F' p hpa hp0 hpF m k, hm]
  exact cyc_zero K F' hF' hF0' k

/-- **exactness at H^1(B).** -/
theorem exact_H1B (F F' p : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (hF' : ∀ x y, F' (K.add x y) = K.add (F' x) (F' y)) (hF0' : F' K.zero = K.zero) (hpa : ∀ x y, p (K.add x y) = K.add (p x) (p y)) (hpn : ∀ x, p (K.neg x) = K.neg (p x)) (hpF : ∀ x, p (F x) = F' (p x))
    (m c b0 : R) (hm : p m = K.add (F' c) (K.neg c)) (hb : p b0 = c) :
    p (mpr K F m b0) = K.zero ∧ ∀ k, cyc K F m k = K.add (cyc K F (mpr K F m b0) k) (K.add (Fpow F k b0) (K.neg b0)) := by
  refine ⟨?_, fun k => res_cohom K F hF hF0 m b0 k⟩
  show p (K.add m (K.add (F (K.neg b0)) (K.neg (K.neg b0)))) = K.zero
  rw [hpa, hpa, hpn, hpF, hpn, hm, hb, F_neg K F' hF' hF0']
  exact al1 K (F' c) c

end

end GalCohConnEx2

#print axioms GalCohConnEx2.al0
#print axioms GalCohConnEx2.al1
#print axioms GalCohConnEx2.cyc_zero
#print axioms GalCohConnEx2.comp_zero
#print axioms GalCohConnEx2.exact_H1B
