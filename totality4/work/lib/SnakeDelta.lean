/-
  lib/SnakeDelta.lean — T46 shared library: the connecting map of the snake lemma (notation of lib/SnakeKer).
  Rows A →ι B →π C and A' →ι' B' →π' C', vertical maps fA, fB, fC with fB ι = ι' fA, fC π = π' fB.
  For c ∈ ker fC choose b with π b = c and a' with ι' a' = fB b; then δ c = [a'] ∈ coker fA.
    delta_exists    lifts exist (π onto, ker π' ⊆ im ι')
    delta_welldef   two choices of lifts give a' that differ by an element of im fA (ker π ⊆ im ι, ι' injective)
    delta_add       lifts of c1, c2 add to lifts of c1 + c2
    delta_neg       lifts of c negate to lifts of −c
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibSnakeDelta
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

section D
variable (na nb nc na' nb' nc' : Nat) (ι π ι' π' fA fB fC : Nat → Nat → R)

/-- (b, a') lifts c: π b = c and ι' a' = fB b. -/
def Lift (c b a' : Nat → R) : Prop :=
  VEq nc (mvec (toSemi K) nb π b) c ∧ VEq nb' (mvec (toSemi K) na' ι' a') (mvec (toSemi K) nb fB b)

/-- **Lifts exist for every c ∈ ker fC.** -/
theorem delta_exists
    (sqC : ∀ b i, i < nc' → mvec (toSemi K) nc fC (mvec (toSemi K) nb π b) i
      = mvec (toSemi K) nb' π' (mvec (toSemi K) nb fB b) i)
    (onto : ∀ c : Nat → R, ∃ b, VEq nc (mvec (toSemi K) nb π b) c)
    (exB' : ∀ y, Ker K nc' nb' π' y → Img K nb' na' ι' y)
    (c : Nat → R) (hc : Ker K nc' nc fC c) : ∃ b a', Lift K nb nc na' nb' π ι' fB c b a' := by
  obtain ⟨b, hb⟩ := onto c
  have hk : Ker K nc' nb' π' (mvec (toSemi K) nb fB b) := fun i hi => by
    rw [← sqC b i hi, mvec_congr K nc fC _ c hb i]; exact hc i hi
  obtain ⟨a', ha'⟩ := exB' _ hk
  exact ⟨b, a', hb, ha'⟩

theorem eq_of_sub_zero (x y : R) (h : K.add x (K.neg y) = K.zero) : x = y := by
  have e : x = K.add (K.add x (K.neg y)) y := by lib_ring
  rw [e, h]; lib_ring

/-- **The connecting map is well defined: two lifts of c give cohomologous a'.** -/
theorem delta_welldef
    (sqA : ∀ a i, i < nb' → mvec (toSemi K) nb fB (mvec (toSemi K) na ι a) i
      = mvec (toSemi K) na' ι' (mvec (toSemi K) na fA a) i)
    (exB : ∀ y, Ker K nc nb π y → Img K nb na ι y)
    (inj' : ∀ x, Ker K nb' na' ι' x → VEq na' x (vzero K))
    (c b1 a1 b2 a2 : Nat → R) (h1 : Lift K nb nc na' nb' π ι' fB c b1 a1)
    (h2 : Lift K nb nc na' nb' π ι' fB c b2 a2) : Cong K (Img K na' na fA) a1 a2 := by
  have hk : Ker K nc nb π (vadd K b1 (vneg K b2)) := fun i hi => by
    rw [mvec_add, mvec_neg, h1.1 i hi, h2.1 i hi]; lib_ring
  obtain ⟨a, ha⟩ := exB _ hk
  have hx : Ker K nb' na' ι' (vadd K (mvec (toSemi K) na fA a) (vneg K (vadd K a1 (vneg K a2)))) := fun i hi => by
    rw [mvec_add, mvec_neg, mvec_add, mvec_neg, ← sqA a i hi, mvec_congr K nb fB _ _ ha i, mvec_add, mvec_neg,
      h1.2 i hi, h2.2 i hi]
    lib_ring
  have h0 := inj' _ hx
  exact ⟨a, fun i hi => eq_of_sub_zero K _ _ (h0 i hi)⟩

/-- **Lifts add.** -/
theorem delta_add (c1 b1 a1 c2 b2 a2 : Nat → R) (h1 : Lift K nb nc na' nb' π ι' fB c1 b1 a1)
    (h2 : Lift K nb nc na' nb' π ι' fB c2 b2 a2) :
    Lift K nb nc na' nb' π ι' fB (vadd K c1 c2) (vadd K b1 b2) (vadd K a1 a2) :=
  ⟨fun i hi => by rw [mvec_add, h1.1 i hi, h2.1 i hi]; rfl,
   fun i hi => by rw [mvec_add, mvec_add, h1.2 i hi, h2.2 i hi]⟩

/-- **Lifts negate.** -/
theorem delta_neg (c b a : Nat → R) (h : Lift K nb nc na' nb' π ι' fB c b a) :
    Lift K nb nc na' nb' π ι' fB (vneg K c) (vneg K b) (vneg K a) :=
  ⟨fun i hi => by rw [mvec_neg, h.1 i hi]; rfl,
   fun i hi => by rw [mvec_neg, mvec_neg, h.2 i hi]⟩

end D
end LibSnakeDelta

#print axioms LibSnakeDelta.delta_exists
#print axioms LibSnakeDelta.eq_of_sub_zero
#print axioms LibSnakeDelta.delta_welldef
#print axioms LibSnakeDelta.delta_add
#print axioms LibSnakeDelta.delta_neg
