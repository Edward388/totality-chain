/-
  lang/CechRefine — LGL Shimura step, piece E3 (refinement maps on Čech cochains). Let V_a ⊂ U_(φ a) refine a cover U,
  with presheaf restrictions res on U-intersections and res' on V-intersections, and transfer maps
  τ s : F(U_(φ s)) → F(V_s) (additive, compatible with restriction: res' s t ∘ τ s = τ t ∘ res (φ s) (φ t), hypothesis
  hcomp). The pullback (φ^* c)_a = τ [a] (c_(φ a)) (pb0, pb1) commutes with the Čech differentials:
      δ0' (φ^* c) = φ^* (δ0 c)                       (refine_d0)
      δ1' (φ^* c) = φ^* (δ1 c)                       (refine_d1)
  so φ^* maps cocycles to cocycles and coboundaries to coboundaries and induces Ȟ(U) → Ȟ(V) (cocycle_pb).
    pb0, pb1, refine_d0, refine_d1, cocycle_pb
  Lean 4 core plus lang/CechCx; proofs by hand (lib_ring), no axioms.
-/
import lang.CechCx

namespace CechRefine

open DetChain LibRing CechCx

section
variable {R : Type} (K : CRing R)

/-- (φ^* c)_a = τ [a] (c_(φ a)). -/
def pb0 (τ : List Nat → R → R) (φ : Nat → Nat) (c : Nat → R) (a : Nat) : R := τ [a] (c (φ a))

/-- (φ^* c)_(a b) = τ [a, b] (c_(φ a, φ b)). -/
def pb1 (τ : List Nat → R → R) (φ : Nat → Nat) (c : Nat → Nat → R) (a b : Nat) : R := τ [a, b] (c (φ a) (φ b))

/-- **δ0' φ^* = φ^* δ0.** -/
theorem refine_d0 (res res' : List Nat → List Nat → R → R) (τ : List Nat → R → R) (φ : Nat → Nat)
    (hτa : ∀ s x y, τ s (K.add x y) = K.add (τ s x) (τ s y)) (hτn : ∀ s x, τ s (K.neg x) = K.neg (τ s x))
    (hcomp : ∀ s t x, res' s t (τ s x) = τ t (res (s.map φ) (t.map φ) x)) (c : Nat → R) (a b : Nat) :
    d0 K res' (pb0 τ φ c) a b = pb1 τ φ (d0 K res c) a b := by
  show K.add (res' [b] [a, b] (τ [b] (c (φ b)))) (K.neg (res' [a] [a, b] (τ [a] (c (φ a)))))
    = τ [a, b] (K.add (res [φ b] [φ a, φ b] (c (φ b))) (K.neg (res [φ a] [φ a, φ b] (c (φ a)))))
  rw [hcomp [b] [a, b], hcomp [a] [a, b], hτa, hτn]
  rfl

/-- **δ1' φ^* = φ^* δ1.** -/
theorem refine_d1 (res res' : List Nat → List Nat → R → R) (τ : List Nat → R → R) (φ : Nat → Nat)
    (hτa : ∀ s x y, τ s (K.add x y) = K.add (τ s x) (τ s y)) (hτn : ∀ s x, τ s (K.neg x) = K.neg (τ s x))
    (hcomp : ∀ s t x, res' s t (τ s x) = τ t (res (s.map φ) (t.map φ) x)) (c : Nat → Nat → R) (a b d : Nat) :
    d1 K res' (pb1 τ φ c) a b d = τ [a, b, d] (d1 K res c (φ a) (φ b) (φ d)) := by
  show K.add (K.add (res' [b, d] [a, b, d] (τ [b, d] (c (φ b) (φ d))))
      (K.neg (res' [a, d] [a, b, d] (τ [a, d] (c (φ a) (φ d))))))
      (res' [a, b] [a, b, d] (τ [a, b] (c (φ a) (φ b))))
    = τ [a, b, d] (K.add (K.add (res [φ b, φ d] [φ a, φ b, φ d] (c (φ b) (φ d)))
      (K.neg (res [φ a, φ d] [φ a, φ b, φ d] (c (φ a) (φ d))))) (res [φ a, φ b] [φ a, φ b, φ d] (c (φ a) (φ b))))
  rw [hcomp [b, d] [a, b, d], hcomp [a, d] [a, b, d], hcomp [a, b] [a, b, d], hτa, hτa, hτn]
  rfl

/-- **φ^* maps 1-cocycles to 1-cocycles.** -/
theorem cocycle_pb (res res' : List Nat → List Nat → R → R) (τ : List Nat → R → R) (φ : Nat → Nat)
    (hτa : ∀ s x y, τ s (K.add x y) = K.add (τ s x) (τ s y)) (hτn : ∀ s x, τ s (K.neg x) = K.neg (τ s x))
    (hτ0 : ∀ s, τ s K.zero = K.zero)
    (hcomp : ∀ s t x, res' s t (τ s x) = τ t (res (s.map φ) (t.map φ) x)) (c : Nat → Nat → R)
    (hc : ∀ i j k, d1 K res c i j k = K.zero) (a b d : Nat) :
    d1 K res' (pb1 τ φ c) a b d = K.zero := by
  rw [refine_d1 K res res' τ φ hτa hτn hcomp c a b d, hc, hτ0]

end

end CechRefine

#print axioms CechRefine.pb0
#print axioms CechRefine.pb1
#print axioms CechRefine.refine_d0
#print axioms CechRefine.refine_d1
#print axioms CechRefine.cocycle_pb
