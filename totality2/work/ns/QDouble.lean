/-
  ns/QDouble.lean — T37 (goal G859c2-s6g, piece (3) for Q): the doubling time for the combined quantity
  Q_t = νZ_t + hν²A_t of ns/EnstGlobal, whose step (the hypothesis of EnstGlobal.q_le) is
  Q_{t+1} ≤ νZ_t + hc·A_tZ_t, over an ordered ring with ν ≠ 0:
    q_cubic    ν³·Q_{t+1} ≤ ν³·Q_t + c·Q_t²          (since c·(hν²A)(νZ) ≤ c·Q²)
    sq_mono    0 ≤ z ≤ w ⇒ c·z² ≤ c·w²
    q_double   Q_0 ≤ λ, m·c·(2λ)² ≤ ν³λ  ⇒  Q_t ≤ 2λ for t ≤ m      (via ns/RiccatiDouble on ν³Q)
  — large data stay below twice their start for m ≈ ν³/(4cλ) steps, uniformly in the cutoff.
  Lean 4 core plus ns/RiccatiDouble, ns/EnstGlobal.
-/
import ns.RiccatiDouble
import ns.EnstGlobal

namespace QDouble
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem q_cubic (ν h c : R) (Z A : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (EnstGlobal.Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (t : Nat) :
    Le K O.toCone (K.mul (K.mul ν (K.mul ν ν)) (EnstGlobal.Q K ν h Z A (t + 1)))
      (K.add (K.mul (K.mul ν (K.mul ν ν)) (EnstGlobal.Q K ν h Z A t))
        (K.mul c (K.mul (EnstGlobal.Q K ν h Z A t) (EnstGlobal.Q K ν h Z A t)))) := by
  have n3 : O.nn (K.mul ν (K.mul ν ν)) := O.nn_mul _ _ hν (O.nn_sq ν)
  have s := le_mul_nn K O.toCone _ _ _ n3 (step t)
  refine le_trans' K O.toCone _ _ _ s ?_
  -- gap: ν³·hν²A_t (from ν³Q_t) + c·[(νZ)² + (νZ)(hν²A) + (hν²A)²] (from cQ² − c(hν²A)(νZ))
  have a : O.nn (K.mul h (K.mul ν ν)) := O.nn_mul _ _ hh (O.nn_sq ν)
  refine ⟨K.add (K.mul (K.mul ν (K.mul ν ν)) (K.mul (K.mul h (K.mul ν ν)) (A t)))
      (K.mul c (K.add (K.add (K.mul (K.mul ν (Z t)) (K.mul ν (Z t)))
        (K.mul (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t))))
        (K.mul (K.mul (K.mul h (K.mul ν ν)) (A t)) (K.mul (K.mul h (K.mul ν ν)) (A t))))),
    O.nn_add _ _ (O.nn_mul _ _ n3 (O.nn_mul _ _ a (hA t)))
      (O.nn_mul _ _ hc (O.nn_add _ _ (O.nn_add _ _ (O.nn_sq _)
        (O.nn_mul _ _ (O.nn_mul _ _ hν (hZ t)) (O.nn_mul _ _ a (hA t)))) (O.nn_sq _))), ?_⟩
  show _ = K.add (K.mul (K.mul ν (K.mul ν ν)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t))))
    (K.mul c (K.mul (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t)))
      (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t)))))
  generalize Z t = z
  generalize A t = w
  lib_ring

theorem sq_mono (c z w : R) (hc : O.nn c) (hz : O.nn z) (h : Le K O.toCone z w) :
    Le K O.toCone (K.mul c (K.mul z z)) (K.mul c (K.mul w w)) := by
  obtain ⟨d, hd, E⟩ := h
  refine ⟨K.mul c (K.add (K.add (K.mul z d) (K.mul z d)) (K.mul d d)),
    O.nn_mul _ _ hc (O.nn_add _ _ (O.nn_add _ _ (O.nn_mul _ _ hz hd) (O.nn_mul _ _ hz hd)) (O.nn_sq d)), ?_⟩
  rw [← E]
  lib_ring

/-- **Doubling time for Q.** -/
theorem q_double (ν h c lam : R) (Z A : Nat → R) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hh : O.nn h) (hc : O.nn c)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t))
    (step : ∀ t, Le K O.toCone (EnstGlobal.Q K ν h Z A (t + 1)) (K.add (K.mul ν (Z t)) (K.mul (K.mul h c) (K.mul (A t) (Z t)))))
    (m : Nat) (h0 : Le K O.toCone (EnstGlobal.Q K ν h Z A 0) lam)
    (hm : Le K O.toCone (K.mul (castN K m) (K.mul c (K.mul (K.add lam lam) (K.add lam lam)))) (K.mul (K.mul ν (K.mul ν ν)) lam))
    (t : Nat) (ht : t ≤ m) :
    Le K O.toCone (EnstGlobal.Q K ν h Z A t) (K.add lam lam) := by
  have n3 : O.nn (K.mul ν (K.mul ν ν)) := O.nn_mul _ _ hν (O.nn_sq ν)
  have hQ : ∀ t, O.nn (EnstGlobal.Q K ν h Z A t) := fun t =>
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ t)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA t))
  -- cancel ν³ = ν·(ν·ν)
  have canc : ∀ x y : R, Le K O.toCone (K.mul (K.mul ν (K.mul ν ν)) x) (K.mul (K.mul ν (K.mul ν ν)) y) →
      Le K O.toCone x y := fun x y hxy => by
    have e1 : ∀ u, K.mul (K.mul ν (K.mul ν ν)) u = K.mul ν (K.mul ν (K.mul ν u)) := fun u => by lib_ring
    rw [e1, e1] at hxy
    exact EnstGlobal.le_of_mul_le K O ν _ _ hν hν0 (EnstGlobal.le_of_mul_le K O ν _ _ hν hν0
      (EnstGlobal.le_of_mul_le K O ν _ _ hν hν0 hxy))
  have hD : O.nn (K.mul c (K.mul (K.add lam lam) (K.add lam lam))) := O.nn_mul _ _ hc (O.nn_sq _)
  have hstep : ∀ s, Le K O.toCone (K.mul (K.mul ν (K.mul ν ν)) (EnstGlobal.Q K ν h Z A s))
      (K.add (K.mul (K.mul ν (K.mul ν ν)) lam) (K.mul (K.mul ν (K.mul ν ν)) lam)) →
      Le K O.toCone (K.mul (K.mul ν (K.mul ν ν)) (EnstGlobal.Q K ν h Z A (s + 1)))
        (K.add (K.mul (K.mul ν (K.mul ν ν)) (EnstGlobal.Q K ν h Z A s)) (K.mul c (K.mul (K.add lam lam) (K.add lam lam)))) := by
    intro s hs
    have hs' : Le K O.toCone (EnstGlobal.Q K ν h Z A s) (K.add lam lam) := by
      refine canc _ _ (le_trans' K O.toCone _ _ _ hs ⟨K.zero, O.nn_zero, ?_⟩)
      lib_ring
    exact le_trans' K O.toCone _ _ _ (q_cubic K O ν h c Z A hν hh hc hZ hA step s)
      (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) (sq_mono K O c _ _ hc (hQ s) hs'))
  have d := RiccatiDouble.double K O (K.mul (K.mul ν (K.mul ν ν)) lam) _
    (fun s => K.mul (K.mul ν (K.mul ν ν)) (EnstGlobal.Q K ν h Z A s)) m hD hstep
    (le_mul_nn K O.toCone _ _ _ n3 h0) hm t ht
  refine canc _ _ (le_trans' K O.toCone _ _ _ d ⟨K.zero, O.nn_zero, ?_⟩)
  lib_ring

end Gen
end QDouble

#print axioms QDouble.q_cubic
#print axioms QDouble.sq_mono
#print axioms QDouble.q_double
