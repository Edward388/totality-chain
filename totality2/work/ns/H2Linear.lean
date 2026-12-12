/-
  ns/H2Linear.lean — T37 (goal G859c2c, piece a): linear growth of the H² energy of the implicit-viscosity scheme
  once the force is absorbed, over an ordered field (scalar lemma). If, for every step s,
      ν·A_{s+1} + hν²·B_{s+1} ≤ ν·A_s + hε·B_s + h·D      with ε ≤ ν², h ≥ 0, B ≥ 0,
  (EnstStepV.enst_stepV with ForceAbsorb.force_absorb: ε = ι²(k₁e₁ + k₂e₂ + 2k₂e₃), D = D(Z_s) bounded on the
  EnstLocalTime interval), then E_s = ν·A_s + hε·B_s satisfies
    h2_linear   E_n ≤ E_0 + n·h·D,
  i.e. the H² norm grows at most linearly on [0, t], uniformly in the truncation.

  Lean 4 core plus ns/ForceSob, ns/DyadicLarge.
-/
import ns.ForceSob
import ns.DyadicLarge

namespace H2Linear
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem le_eq (x y : R) (h : x = y) : Le K O.toCone x y := by
  rw [h]; exact le_refl' K O.toCone y

def En (ν h ε : R) (A B : Nat → R) (s : Nat) : R := K.add (K.mul ν (A s)) (K.mul (K.mul h ε) (B s))

/-- **Linear growth of the H² energy.** -/
theorem h2_linear (ν h ε D : R) (A B : Nat → R) (hh : O.nn h) (hB : ∀ s, O.nn (B s))
    (hε : Le K O.toCone ε (K.mul ν ν))
    (hs : ∀ s, Le K O.toCone (K.add (K.mul ν (A (s + 1))) (K.mul (K.mul h (K.mul ν ν)) (B (s + 1))))
      (K.add (En K ν h ε A B s) (K.mul h D))) :
    ∀ n, Le K O.toCone (En K ν h ε A B n) (K.add (En K ν h ε A B 0) (K.mul (castN K n) (K.mul h D)))
  | 0 => ⟨K.zero, O.nn_zero, by show K.add (En K ν h ε A B 0) K.zero = K.add (En K ν h ε A B 0) (K.mul K.zero (K.mul h D)); lib_ring⟩
  | n + 1 => by
    have ih := h2_linear ν h ε D A B hh hB hε hs n
    -- E_{n+1} ≤ ν A_{n+1} + hν² B_{n+1}
    have m1 := le_mul_nn K O.toCone h _ _ hh (ForceSob.le_mul_right' K O.toCone hε (hB (n + 1)))
    have s1 : Le K O.toCone (En K ν h ε A B (n + 1))
        (K.add (K.mul ν (A (n + 1))) (K.mul (K.mul h (K.mul ν ν)) (B (n + 1)))) := by
      refine le_trans' K O.toCone _ _ _ ?_ (le_trans' K O.toCone _ _ _
        (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul ν (A (n + 1)))) m1) ?_)
      · apply le_eq K O; unfold En; lib_ring
      · apply le_eq K O; lib_ring
    have s2 := le_trans' K O.toCone _ _ _ s1 (hs n)
    have s3 := le_add' K O.toCone _ _ _ _ ih (le_refl' K O.toCone (K.mul h D))
    refine le_trans' K O.toCone _ _ _ (le_trans' K O.toCone _ _ _ s2 s3) ?_
    apply le_eq K O
    show K.add (K.add (En K ν h ε A B 0) (K.mul (castN K n) (K.mul h D))) (K.mul h D)
      = K.add (En K ν h ε A B 0) (K.mul (K.add K.one (castN K n)) (K.mul h D))
    lib_ring

end Gen

end H2Linear

#print axioms H2Linear.le_eq
#print axioms H2Linear.h2_linear
