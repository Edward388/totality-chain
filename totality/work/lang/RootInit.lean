/-
  lang/RootInit — the starting state of Newton's method from a Bézout-controlled approximate root (LGL P2d-0, T4,
  Tr23f-3g, K7a: the roots of the global splitting polynomial H in the local layer ℤ_ℓ[y]/(G) of lang/LocFirst).
  In a commutative ring R, let p ∈ R[x], a ∈ R and M = c (Q (c l)) with
      p(a) = M E0,       A p(a) + B p′(a) = c w + M E1,       w′ w + k l = 1.
  Then with u = w′ B and d = −k + (c Q) w′ (E1 − A E0) the state (a, E0, 0, d) satisfies HenselRootC.InvR at scale
  Q (root_init), so the explicit Newton sequence satisfies InvR at every scale Q l^n (root_seq): for c = ℓ^δ,
  l = ℓ it converges to a root of p. (For a = θ in ℤ[y]/(G) with H = G b + M e′ and A H + B H′ = c w + M E,
  p(θ) = M e′(θ) and the Bézout identity holds at θ.)
    root_alg, root_init, root_seq
  Lean 4 core plus lang/HenselRootC; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselRootC
import lib.RingTac

namespace RootInit

open DetChain LibRing LibPoly HenselPoly

section
variable {R : Type} (K : CRing R)

/-- the Bézout identity at a, rewritten for Newton's method. -/
theorem root_alg (P P' A B E0 E1 c w w' k l Q : R)
    (hv : P = K.mul (K.mul c (K.mul Q (K.mul c l))) E0)
    (hb : K.add (K.mul A P) (K.mul B P') = K.add (K.mul c w) (K.mul (K.mul c (K.mul Q (K.mul c l))) E1))
    (hw : K.add (K.mul w' w) (K.mul k l) = K.one) :
    K.mul P' (K.mul w' B) = K.add c (K.add (K.mul (K.mul c l)
      (K.add (K.neg k) (K.mul (K.mul c Q) (K.mul w' (K.add E1 (K.neg (K.mul A E0)))))))
      (K.mul K.zero K.zero)) := by
  have hb' : K.mul B P' = K.add (K.add (K.mul c w) (K.mul (K.mul c (K.mul Q (K.mul c l))) E1)) (K.neg (K.mul A P)) := by
    rw [← hb]
    lib_ring
  calc K.mul P' (K.mul w' B) = K.mul w' (K.mul B P') := by lib_ring
    _ = K.mul w' (K.add (K.add (K.mul c w) (K.mul (K.mul c (K.mul Q (K.mul c l))) E1)) (K.neg (K.mul A P))) := by
        rw [hb']
    _ = K.add (K.mul c (K.add (K.mul w' w) (K.mul k l))) (K.add (K.mul (K.mul c l) (K.neg k))
          (K.mul w' (K.add (K.mul (K.mul c (K.mul Q (K.mul c l))) E1) (K.neg (K.mul A P))))) := by lib_ring
    _ = _ := by rw [hw, hv]; lib_ring

/-- **the starting invariant of Newton's method.** -/
theorem root_init (p : List R) (a A B E0 E1 c w w' k l Q : R)
    (hv : ev K p a = K.mul (K.mul c (K.mul Q (K.mul c l))) E0)
    (hb : K.add (K.mul A (ev K p a)) (K.mul B (ev K (derivP K p) a))
      = K.add (K.mul c w) (K.mul (K.mul c (K.mul Q (K.mul c l))) E1))
    (hw : K.add (K.mul w' w) (K.mul k l) = K.one) :
    HenselRootC.InvR K p (K.mul w' B) c l K.zero K.zero Q
      (a, E0, K.zero, K.add (K.neg k) (K.mul (K.mul c Q) (K.mul w' (K.add E1 (K.neg (K.mul A E0)))))) := by
  refine ⟨?_, root_alg K _ _ A B E0 E1 c w w' k l Q hv hb hw⟩
  show ev K p a = K.add (K.mul (K.mul c (K.mul Q (K.mul c l))) E0) (K.mul K.zero K.zero)
  rw [hv]
  lib_ring

/-- **the Newton sequence from a Bézout-controlled approximate root.** -/
theorem root_seq (p : List R) (a A B E0 E1 c w w' k l Q : R)
    (hv : ev K p a = K.mul (K.mul c (K.mul Q (K.mul c l))) E0)
    (hb : K.add (K.mul A (ev K p a)) (K.mul B (ev K (derivP K p) a))
      = K.add (K.mul c w) (K.mul (K.mul c (K.mul Q (K.mul c l))) E1))
    (hw : K.add (K.mul w' w) (K.mul k l) = K.one) :
    ∀ n, HenselRootC.InvR K p (K.mul w' B) c l K.zero K.zero (K.mul Q (pw K l n))
      (HenselRootC.seqR K p (K.mul w' B) c l K.zero Q
        (a, E0, K.zero, K.add (K.neg k) (K.mul (K.mul c Q) (K.mul w' (K.add E1 (K.neg (K.mul A E0)))))) n) := by
  have hQ : Q = K.mul Q (pw K l 0) := by
    show Q = K.mul Q K.one
    lib_ring
  exact HenselRootC.hensel_root_c K p _ c l K.zero K.zero Q _
    (HenselRootC.invR_congr K p _ c l K.zero K.zero Q _ _ hQ (root_init K p a A B E0 E1 c w w' k l Q hv hb hw))

end

end RootInit

#print axioms RootInit.root_alg
#print axioms RootInit.root_init
#print axioms RootInit.root_seq
