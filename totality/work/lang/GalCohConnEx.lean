/-
  lang/GalCohConnEx — LGL Shimura step, piece E4 (exactness of the degree 0 → 1 connecting sequence of lang/GalCohConn).
  With A = ker p inside B (p : B → C additive, p ∘ F = F' ∘ p, F additive):
      exact at H^0(C): if δ(c) = F b − b (p b = c) equals the A-coboundary F a − a (p a = 0), then b − a is F-fixed
                       and lifts c                                                  (exact_H0C)
      exact at H^1(A): if m ∈ A (p m = 0) is a B-coboundary m = F b − b, then c = p b is F'-fixed and δ(c) = m
                                                                                    (exact_H1A)
  so H^0(B) → H^0(C) → H^1(A) → H^1(B) is exact on cocycles.
    alg1, alg2, alg3, alg4, exact_H0C, exact_H1A
  Lean 4 core plus lang/GalCohConn; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohConn

namespace GalCohConnEx

open DetChain LibRing GalCohFrob

section
variable {R : Type} (K : CRing R)

theorem alg1 (Fb b Fa a : R) (h : K.add Fb (K.neg b) = K.add Fa (K.neg a)) :
    K.add Fb (K.neg Fa) = K.add b (K.neg a) := by
  have e : K.add Fb (K.neg Fa) = K.add (K.add (K.add Fb (K.neg b)) (K.neg (K.add Fa (K.neg a)))) (K.add b (K.neg a)) := by
    lib_ring
  rw [e, h]
  lib_ring

theorem alg2 (c : R) : K.add c (K.neg K.zero) = c := by lib_ring

theorem alg3 (m b Fb : R) (h : m = K.add Fb (K.neg b)) : Fb = K.add m b := by
  rw [h]
  lib_ring

theorem alg4 (x : R) : K.add K.zero x = x := by lib_ring

/-- **exactness at H^0(C).** -/
theorem exact_H0C (F p : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero)
    (hpa : ∀ x y, p (K.add x y) = K.add (p x) (p y)) (hpn : ∀ x, p (K.neg x) = K.neg (p x))
    (b a c : R) (hb : p b = c) (ha : p a = K.zero) (hd : K.add (F b) (K.neg b) = K.add (F a) (K.neg a)) :
    F (K.add b (K.neg a)) = K.add b (K.neg a) ∧ p (K.add b (K.neg a)) = c := by
  refine ⟨?_, ?_⟩
  · rw [hF, F_neg K F hF hF0]
    exact alg1 K (F b) b (F a) a hd
  · rw [hpa, hpn, hb, ha]
    exact alg2 K c

/-- **exactness at H^1(A).** -/
theorem exact_H1A (F F' p : R → R) (hpa : ∀ x y, p (K.add x y) = K.add (p x) (p y)) (hpF : ∀ x, p (F x) = F' (p x))
    (m b : R) (hm0 : p m = K.zero) (hm : m = K.add (F b) (K.neg b)) :
    F' (p b) = p b ∧ K.add (F b) (K.neg b) = m := by
  refine ⟨?_, hm.symm⟩
  rw [← hpF, alg3 K m b (F b) hm, hpa, hm0]
  exact alg4 K (p b)

end

end GalCohConnEx

#print axioms GalCohConnEx.alg1
#print axioms GalCohConnEx.alg2
#print axioms GalCohConnEx.alg3
#print axioms GalCohConnEx.alg4
#print axioms GalCohConnEx.exact_H0C
#print axioms GalCohConnEx.exact_H1A
