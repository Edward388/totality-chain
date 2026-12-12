/-
  lib/SnakeKer.lean — T46 shared library: the kernel row of the snake lemma.
  Two short exact rows A →ι B →π C and A' →ι' B' →π' C', vertical maps fA, fB, fC with fB ι = ι' fA and
  fC π = π' fB (action form). Then ker fA →ι ker fB →π ker fC is a complex, exact at ker fB.
    ker_map_inc     ι(ker fA) ⊆ ker fB
    ker_map_proj     π(ker fB) ⊆ ker fC
    ker_exact     b ∈ ker fB, π b = 0 ⇒ b = ι a with a ∈ ker fA     (exactness at B, ι' injective)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibSnakeKer
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

theorem ker_map_inc (na nb na' nb' : Nat) (ι ι' fA fB : Nat → Nat → R)
    (sqA : ∀ a i, i < nb' → mvec (toSemi K) nb fB (mvec (toSemi K) na ι a) i
      = mvec (toSemi K) na' ι' (mvec (toSemi K) na fA a) i)
    (a : Nat → R) (ha : Ker K na' na fA a) : Ker K nb' nb fB (mvec (toSemi K) na ι a) := fun i hi => by
  rw [sqA a i hi, mvec_congr K na' ι' _ (vzero K) ha i, mvec_zero]

theorem ker_map_proj (nb nc nb' nc' : Nat) (π π' fB fC : Nat → Nat → R)
    (sqC : ∀ b i, i < nc' → mvec (toSemi K) nc fC (mvec (toSemi K) nb π b) i
      = mvec (toSemi K) nb' π' (mvec (toSemi K) nb fB b) i)
    (b : Nat → R) (hb : Ker K nb' nb fB b) : Ker K nc' nc fC (mvec (toSemi K) nb π b) := fun i hi => by
  rw [sqC b i hi, mvec_congr K nb' π' _ (vzero K) hb i, mvec_zero]

/-- **Exactness of the kernel row at ker fB.** -/
theorem ker_exact (na nb nc na' nb' : Nat) (ι π ι' fA fB : Nat → Nat → R)
    (sqA : ∀ a i, i < nb' → mvec (toSemi K) nb fB (mvec (toSemi K) na ι a) i
      = mvec (toSemi K) na' ι' (mvec (toSemi K) na fA a) i)
    (exB : ∀ y, Ker K nc nb π y → Img K nb na ι y)
    (inj' : ∀ x, Ker K nb' na' ι' x → VEq na' x (vzero K))
    (b : Nat → R) (hb : Ker K nb' nb fB b) (hπ : Ker K nc nb π b) :
    ∃ a, Ker K na' na fA a ∧ VEq nb (mvec (toSemi K) na ι a) b := by
  obtain ⟨a, ha⟩ := exB b hπ
  refine ⟨a, inj' _ (fun i hi => ?_), ha⟩
  rw [← sqA a i hi, mvec_congr K nb fB _ b ha i]; exact hb i hi

end LibSnakeKer

#print axioms LibSnakeKer.ker_map_inc
#print axioms LibSnakeKer.ker_map_proj
#print axioms LibSnakeKer.ker_exact
