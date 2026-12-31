/-
  lang/GalCohH90Q — LGL Shimura step E4 (Hilbert 90 for a quadratic extension, with an explicit resolvent). In
  L = R(√d), elements u + v√d are pairs (u, v) with product qmul and conjugation qconj (v ↦ −v). For a of norm one
  (u^2 − d v^2 = 1) the resolvent b = 1 + a of lang/GalCohH90 works:
      a · conj(1 + a) = 1 + a                                                                      (h90_one)
  and when 1 + a = 0, i.e. a = −1, the resolvent b = √d works:
      (−1) · conj(√d) = √d                                                                         (h90_neg)
  so every norm-one element is b / conj(b) with b ∈ {1 + a, √d}: the invertible resolvent that lang/GalCohH90 assumes
  exists explicitly in the quadratic case (when √d is a unit).
    qmul, qconj, h90_one, h90_neg
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace GalCohH90Q

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- (u + v√d)(u' + v'√d). -/
def qmul (d : R) (a b : R × R) : R × R :=
  (K.add (K.mul a.1 b.1) (K.mul d (K.mul a.2 b.2)), K.add (K.mul a.1 b.2) (K.mul a.2 b.1))

/-- conjugation √d ↦ −√d. -/
def qconj (a : R × R) : R × R := (a.1, K.neg a.2)

/-- **norm one: a · conj(1 + a) = 1 + a.** -/
theorem h90_one (d u v : R) (hn : K.add (K.mul u u) (K.neg (K.mul d (K.mul v v))) = K.one) :
    qmul K d (u, v) (qconj K (K.add K.one u, v)) = (K.add K.one u, v) := by
  have h1 : K.add (K.mul u (K.add K.one u)) (K.mul d (K.mul v (K.neg v))) = K.add K.one u := by
    have e : K.add (K.mul u (K.add K.one u)) (K.mul d (K.mul v (K.neg v)))
        = K.add (K.add (K.mul u u) (K.neg (K.mul d (K.mul v v)))) u := by lib_ring
    rw [e, hn]
  have h2 : K.add (K.mul u (K.neg v)) (K.mul v (K.add K.one u)) = v := by lib_ring
  show (K.add (K.mul u (K.add K.one u)) (K.mul d (K.mul v (K.neg v))), K.add (K.mul u (K.neg v)) (K.mul v (K.add K.one u)))
    = (K.add K.one u, v)
  rw [h1, h2]

/-- **a = −1: (−1) · conj(√d) = √d.** -/
theorem h90_neg (d : R) : qmul K d (K.neg K.one, K.zero) (qconj K (K.zero, K.one)) = (K.zero, K.one) := by
  have h1 : K.add (K.mul (K.neg K.one) K.zero) (K.mul d (K.mul K.zero (K.neg K.one))) = (K.zero : R) := by lib_ring
  have h2 : K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.mul K.zero K.zero) = (K.one : R) := by lib_ring
  show (K.add (K.mul (K.neg K.one) K.zero) (K.mul d (K.mul K.zero (K.neg K.one))),
      K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.mul K.zero K.zero)) = (K.zero, K.one)
  rw [h1, h2]

end

end GalCohH90Q

#print axioms GalCohH90Q.qmul
#print axioms GalCohH90Q.qconj
#print axioms GalCohH90Q.h90_one
#print axioms GalCohH90Q.h90_neg
