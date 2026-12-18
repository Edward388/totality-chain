/-
  lang/NewtonW — Newton's method started from a Bezout identity with a non-unit derivative (LGL P2d-0, T4, K7c,
  MG9d-3c-3h: exact roots of the integer layer polynomial w from approximate roots, toward Tower.galois). In a
  commutative ring, let c = ℓ^δ, l = ℓ, and at a point s
      A(s) p(s) + B(s) p′(s) = c w₀ + (c (c l)) E        (the Bezout identity of lang/LocFirst at s),
      w₀ v = 1 + l k                                     (w₀ a unit modulo ℓ),
      p(s) = c (Q (c l)) e                               (s a root modulo c² l Q).
  Then p′(s) · (B(s) v) = c + (c l) d′ with an explicit d′, so (s, e, 0, d′) satisfies the invariant of
  lang/HenselRootC with u = B(s) v (start_inv), and Newton's sequence keeps it at every scale Q l^k (newton_all).
    dP, start_inv, newton_all
  Lean 4 core plus lang/HenselRootC; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselRootC
import lib.RingTac

namespace NewtonW

open DetChain LibRing LibPoly HenselPoly HenselRootC

section
variable {R : Type} (K : CRing R)

/-- the correction term d′ of the derivative at the start. -/
def dP (a c k v Q e E : R) : R :=
  K.add k (K.mul c (K.mul (K.add E (K.neg (K.mul a (K.mul Q e)))) v))

/-- **the Bezout identity at an approximate root starts Newton's method.** -/
theorem start_inv (p A B : List R) (s c l w0 v k Q e E : R)
    (hB : K.add (K.mul (ev K A s) (ev K p s)) (K.mul (ev K B s) (ev K (derivP K p) s))
      = K.add (K.mul c w0) (K.mul (K.mul c (K.mul c l)) E))
    (hw : K.mul w0 v = K.add K.one (K.mul l k))
    (hp : ev K p s = K.mul (K.mul c (K.mul Q (K.mul c l))) e) :
    InvR K p (K.mul (ev K B s) v) c l K.zero K.zero Q (s, e, K.zero, dP K (ev K A s) c k v Q e E) := by
  refine ⟨?_, ?_⟩
  · show ev K p s = K.add (K.mul (K.mul c (K.mul Q (K.mul c l))) e) (K.mul K.zero K.zero)
    rw [hp]
    lib_ring
  · show K.mul (ev K (derivP K p) s) (K.mul (ev K B s) v)
      = K.add c (K.add (K.mul (K.mul c l) (dP K (ev K A s) c k v Q e E)) (K.mul K.zero K.zero))
    unfold dP
    rw [hp] at hB
    generalize ev K A s = a at hB ⊢
    generalize ev K B s = b at hB ⊢
    generalize ev K (derivP K p) s = P' at hB ⊢
    have hb : K.mul b P' = K.add (K.add (K.mul c w0) (K.mul (K.mul c (K.mul c l)) E))
        (K.neg (K.mul a (K.mul (K.mul c (K.mul Q (K.mul c l))) e))) := by
      rw [← hB]
      lib_ring
    have e1 : K.mul P' (K.mul b v) = K.mul (K.mul b P') v := by lib_ring
    rw [e1, hb]
    have e2 : K.mul (K.add (K.add (K.mul c w0) (K.mul (K.mul c (K.mul c l)) E))
        (K.neg (K.mul a (K.mul (K.mul c (K.mul Q (K.mul c l))) e)))) v
        = K.add (K.mul c (K.mul w0 v)) (K.mul (K.add (K.mul (K.mul c (K.mul c l)) E)
          (K.neg (K.mul a (K.mul (K.mul c (K.mul Q (K.mul c l))) e)))) v) := by lib_ring
    rw [e2, hw]
    lib_ring

/-- **Newton's sequence from the Bezout start keeps the invariant at every scale Q l^k.** -/
theorem newton_all (p A B : List R) (s c l w0 v k Q e E : R)
    (hB : K.add (K.mul (ev K A s) (ev K p s)) (K.mul (ev K B s) (ev K (derivP K p) s))
      = K.add (K.mul c w0) (K.mul (K.mul c (K.mul c l)) E))
    (hw : K.mul w0 v = K.add K.one (K.mul l k))
    (hp : ev K p s = K.mul (K.mul c (K.mul Q (K.mul c l))) e) :
    ∀ n, InvR K p (K.mul (ev K B s) v) c l K.zero K.zero (K.mul Q (pw K l n))
      (seqR K p (K.mul (ev K B s) v) c l K.zero Q (s, e, K.zero, dP K (ev K A s) c k v Q e E) n) :=
  hensel_root_c K p _ c l K.zero K.zero Q _
    (invR_congr K p _ c l K.zero K.zero Q (K.mul Q (pw K l 0)) _ (by show Q = K.mul Q K.one; lib_ring)
      (start_inv K p A B s c l w0 v k Q e E hB hw hp))

end

end NewtonW

#print axioms NewtonW.dP
#print axioms NewtonW.start_inv
#print axioms NewtonW.newton_all
