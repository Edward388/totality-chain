/-
  lib/SnakeExactEnds.lean — T46 shared library: exactness of the snake sequence at ker fC and at coker fA
  (connecting map δ of lib/SnakeDelta, c ↦ [a'] for a lift (b, a') of c).
    snake_exact_kerC_mid   c = π b0 with fB b0 = 0  ⇒  δ c = 0 (a' ∈ im fA)
    snake_exact_kerC       δ c = 0 (a' ∈ im fA)  ⇒  c = π b0 for some b0 ∈ ker fB      (π ι = 0)
    snake_exact_cokA_comp  ι'(δ c) ∈ im fB
    snake_exact_cokA       ι' a' ∈ im fB  ⇒  a' = δ c for some c ∈ ker fC              (π' ι' = 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SnakeDelta

namespace LibSnakeExactEnds
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibSnakeDelta

variable {R : Type} (K : CRing R)

section E
variable (na nb nc na' nb' nc' : Nat) (ι π ι' π' fA fB fC : Nat → Nat → R)

/-- **Image of ker fB has zero connecting class.** -/
theorem snake_exact_kerC_mid
    (sqA : ∀ a i, i < nb' → mvec (toSemi K) nb fB (mvec (toSemi K) na ι a) i
      = mvec (toSemi K) na' ι' (mvec (toSemi K) na fA a) i)
    (exB : ∀ y, Ker K nc nb π y → Img K nb na ι y)
    (inj' : ∀ x, Ker K nb' na' ι' x → VEq na' x (vzero K))
    (c b a' b0 : Nat → R) (h : Lift K nb nc na' nb' π ι' fB c b a')
    (hb0 : Ker K nb' nb fB b0) (hc : VEq nc (mvec (toSemi K) nb π b0) c) : Img K na' na fA a' := by
  have h0 : Lift K nb nc na' nb' π ι' fB c b0 (vzero K) :=
    ⟨hc, fun i hi => (mvec_zero K na' ι' i).trans (hb0 i hi).symm⟩
  obtain ⟨x, hx⟩ := delta_welldef K na nb nc na' nb' ι π ι' fA fB sqA exB inj' c b a' b0 (vzero K) h h0
  exact ⟨x, fun i hi => by
    rw [hx i hi]; show K.add (a' i) (K.neg K.zero) = a' i; lib_ring⟩

/-- **Zero connecting class comes from ker fB.** -/
theorem snake_exact_kerC
    (sqA : ∀ a i, i < nb' → mvec (toSemi K) nb fB (mvec (toSemi K) na ι a) i
      = mvec (toSemi K) na' ι' (mvec (toSemi K) na fA a) i)
    (h0 : ∀ a i, i < nc → mvec (toSemi K) nb π (mvec (toSemi K) na ι a) i = K.zero)
    (c b a' : Nat → R) (h : Lift K nb nc na' nb' π ι' fB c b a') (ha : Img K na' na fA a') :
    ∃ b0, Ker K nb' nb fB b0 ∧ VEq nc (mvec (toSemi K) nb π b0) c := by
  obtain ⟨a, ha⟩ := ha
  refine ⟨vadd K b (vneg K (mvec (toSemi K) na ι a)), fun i hi => ?_, fun i hi => ?_⟩
  · rw [mvec_add, mvec_neg, sqA a i hi, mvec_congr K na' ι' _ a' ha i, h.2 i hi]; lib_ring
  · rw [mvec_add, mvec_neg, h0 a i hi, h.1 i hi]; lib_ring

/-- **ι' of a connecting class lies in im fB.** -/
theorem snake_exact_cokA_comp (c b a' : Nat → R) (h : Lift K nb nc na' nb' π ι' fB c b a') :
    Img K nb' nb fB (mvec (toSemi K) na' ι' a') :=
  ⟨b, fun i hi => (h.2 i hi).symm⟩

/-- **Classes killed by ι' are connecting classes.** -/
theorem snake_exact_cokA
    (sqC : ∀ b i, i < nc' → mvec (toSemi K) nc fC (mvec (toSemi K) nb π b) i
      = mvec (toSemi K) nb' π' (mvec (toSemi K) nb fB b) i)
    (h0' : ∀ x i, i < nc' → mvec (toSemi K) nb' π' (mvec (toSemi K) na' ι' x) i = K.zero)
    (a' : Nat → R) (ha : Img K nb' nb fB (mvec (toSemi K) na' ι' a')) :
    ∃ c b, Ker K nc' nc fC c ∧ Lift K nb nc na' nb' π ι' fB c b a' := by
  obtain ⟨b, hb⟩ := ha
  refine ⟨mvec (toSemi K) nb π b, b, fun i hi => ?_, fun _ _ => rfl, fun i hi => (hb i hi).symm⟩
  rw [sqC b i hi, mvec_congr K nb' π' _ _ hb i, h0' a' i hi]

end E
end LibSnakeExactEnds

#print axioms LibSnakeExactEnds.snake_exact_kerC_mid
#print axioms LibSnakeExactEnds.snake_exact_kerC
#print axioms LibSnakeExactEnds.snake_exact_cokA_comp
#print axioms LibSnakeExactEnds.snake_exact_cokA
