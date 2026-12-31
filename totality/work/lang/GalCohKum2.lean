/-
  lang/GalCohKum2 — LGL Shimura step E4 (Kummer theory in degree 2). In R(√d) (lang/GalCohH90Q) with σ = conj:
      (0, v)^2 = (d v^2, 0)                                                                         (sq_pure)
      σ(0, v) = (−1) · (0, v)                                                                      (conj_pure)
      2 invertible, σ(u, v) = −(u, v)  ⇒  u = 0                                                    (anti_pure)
      v v' = 1  ⇒  (d v^2) v'^2 = d                                                                (kum_class)
  so the −1 eigenspace of σ is R·√d (the Kummer line), the squares of its units are d times unit squares, and the
  Kummer class of the extension is d in R^×/(R^×)^2: the map H^1(Z/2, μ_2) ≅ R^×/(R^×)^2 in this explicit case.
    sq_pure, conj_pure, anti_pure, kum_class
  Lean 4 core plus lang/GalCohH90Q; proofs by hand (lib_ring), no axioms.
-/
import lang.GalCohH90Q

namespace GalCohKum2

open DetChain LibRing GalCohH90Q

section
variable {R : Type} (K : CRing R)

/-- **(v√d)^2 = d v^2.** -/
theorem sq_pure (d v : R) : qmul K d (K.zero, v) (K.zero, v) = (K.mul d (K.mul v v), K.zero) := by
  have h1 : K.add (K.mul K.zero K.zero) (K.mul d (K.mul v v)) = K.mul d (K.mul v v) := by lib_ring
  have h2 : K.add (K.mul K.zero v) (K.mul v K.zero) = (K.zero : R) := by lib_ring
  show (K.add (K.mul K.zero K.zero) (K.mul d (K.mul v v)), K.add (K.mul K.zero v) (K.mul v K.zero)) = (K.mul d (K.mul v v), K.zero)
  rw [h1, h2]

/-- **σ(v√d) = −v√d.** -/
theorem conj_pure (d v : R) : qmul K d (K.neg K.one, K.zero) (K.zero, v) = qconj K (K.zero, v) := by
  have h1 : K.add (K.mul (K.neg K.one) K.zero) (K.mul d (K.mul K.zero v)) = (K.zero : R) := by lib_ring
  have h2 : K.add (K.mul (K.neg K.one) v) (K.mul K.zero K.zero) = K.neg v := by lib_ring
  show (K.add (K.mul (K.neg K.one) K.zero) (K.mul d (K.mul K.zero v)), K.add (K.mul (K.neg K.one) v) (K.mul K.zero K.zero)) = (K.zero, K.neg v)
  rw [h1, h2]

/-- **the −1 eigenspace of σ is R√d.** -/
theorem anti_pure (u v t : R) (ht : K.mul (K.add K.one K.one) t = K.one) (h : qconj K (u, v) = (K.neg u, K.neg v)) : u = K.zero := by
  have hu : u = K.neg u := congrArg Prod.fst h
  calc u = K.mul (K.mul (K.add K.one K.one) t) u := by rw [ht]; lib_ring
    _ = K.mul t (K.add u u) := by lib_ring
    _ = K.mul t (K.add u (K.neg u)) := by rw [← hu]
    _ = K.zero := by lib_ring

/-- **the Kummer class: (d v^2) v'^2 = d.** -/
theorem kum_class (d v vi : R) (hv : K.mul v vi = K.one) : K.mul (K.mul d (K.mul v v)) (K.mul vi vi) = d := by
  have e : K.mul (K.mul d (K.mul v v)) (K.mul vi vi) = K.mul d (K.mul (K.mul v vi) (K.mul v vi)) := by lib_ring
  rw [e, hv]
  lib_ring

end

end GalCohKum2

#print axioms GalCohKum2.sq_pure
#print axioms GalCohKum2.conj_pure
#print axioms GalCohKum2.anti_pure
#print axioms GalCohKum2.kum_class
