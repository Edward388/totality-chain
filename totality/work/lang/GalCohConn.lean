/-
  lang/GalCohConn — LGL Shimura step, piece E4 (the connecting map of a short exact sequence of Frobenius modules,
  degree 0 → 1). Let p : B → C be additive with p ∘ F = F' ∘ p (all modelled in one ring). For c ∈ C fixed by F' and a
  lift b (p b = c), the connecting class is δ(c) = F b − b:
      p (F b − b) = 0                          (conn_ker: δ(c) lies in ker p = A)
      two lifts b, b' give δ(c) − δ'(c) = F(b − b') − (b − b') with p (b − b') = 0
                                               (conn_lift: independent of the lift up to a coboundary in A)
      F b = b  ⇒  δ(p b) = 0                   (conn_fixed: H^0(B) → H^0(C) → H^1(A) composes to 0)
      the Frobenius cocycle of δ(c) is the B-coboundary k ↦ F^k b − b
                                               (conn_cob: H^0(C) → H^1(A) → H^1(B) composes to 0)
  so H^0(B) → H^0(C) → H^1(A) → H^1(B) is a complex, with δ well defined on cocycles.
    alg, alg0, conn_ker, conn_lift, conn_fixed, conn_cob
  Lean 4 core plus lang/GalCohFrob; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohFrob

namespace GalCohConn

open DetChain LibRing GalCohFrob

section
variable {R : Type} (K : CRing R)

theorem alg (x y z w : R) : K.add (K.add x (K.neg y)) (K.neg (K.add z (K.neg w)))
    = K.add (K.add x (K.neg z)) (K.neg (K.add y (K.neg w))) := by lib_ring

theorem alg0 (x : R) : K.add x (K.neg x) = K.zero := by lib_ring

/-- **δ(c) = F b − b lies in ker p.** -/
theorem conn_ker (F F' p : R → R) (hpa : ∀ x y, p (K.add x y) = K.add (p x) (p y)) (hpn : ∀ x, p (K.neg x) = K.neg (p x))
    (hpF : ∀ x, p (F x) = F' (p x)) (b c : R) (hb : p b = c) (hc : F' c = c) :
    p (K.add (F b) (K.neg b)) = K.zero := by
  rw [hpa, hpn, hpF, hb, hc]
  exact alg0 K c

/-- **two lifts change δ(c) by the coboundary of b − b', and b − b' lies in ker p.** -/
theorem conn_lift (F p : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero)
    (hpa : ∀ x y, p (K.add x y) = K.add (p x) (p y)) (hpn : ∀ x, p (K.neg x) = K.neg (p x))
    (b b' : R) (hbb : p b = p b') :
    K.add (K.add (F b) (K.neg b)) (K.neg (K.add (F b') (K.neg b')))
      = K.add (F (K.add b (K.neg b'))) (K.neg (K.add b (K.neg b'))) ∧ p (K.add b (K.neg b')) = K.zero := by
  refine ⟨?_, ?_⟩
  · rw [hF, F_neg K F hF hF0]
    exact alg K (F b) b (F b') b'
  · rw [hpa, hpn, hbb]
    exact alg0 K (p b')

/-- **if F b = b then δ(p b) = 0.** -/
theorem conn_fixed (F : R → R) (b : R) (hb : F b = b) : K.add (F b) (K.neg b) = K.zero := by
  rw [hb]
  exact alg0 K b

/-- **the Frobenius cocycle of δ(c) is a coboundary in B.** -/
theorem conn_cob (F : R → R) (hF : ∀ x y, F (K.add x y) = K.add (F x) (F y)) (hF0 : F K.zero = K.zero) (b : R) :
    ∀ k, cyc K F (K.add (F b) (K.neg b)) k = K.add (Fpow F k b) (K.neg b) :=
  cyc_cob K F hF hF0 b _ rfl

end

end GalCohConn

#print axioms GalCohConn.alg
#print axioms GalCohConn.alg0
#print axioms GalCohConn.conn_ker
#print axioms GalCohConn.conn_lift
#print axioms GalCohConn.conn_fixed
#print axioms GalCohConn.conn_cob
