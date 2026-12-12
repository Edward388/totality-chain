/-
  lib/SnakeCoker.lean — T46 shared library: the cokernel row of the snake lemma (notation of lib/SnakeKer).
  Two short exact rows A →ι B →π C and A' →ι' B' →π' C', vertical maps fA, fB, fC with fB ι = ι' fA and
  fC π = π' fB (action form). Then coker fA →ι' coker fB →π' coker fC is well defined and exact at coker fB.
    coker_map_inc    ι'(im fA) ⊆ im fB      (ι' descends to the cokernels)
    coker_map_proj   π'(im fB) ⊆ im fC      (π' descends to the cokernels)
    coker_comp       π' ι' = 0 ⇒ the composite coker fA → coker fC vanishes
    coker_exact      π' b' ∈ im fC ⇒ b' = ι' a' + fB b for some a', b   (exactness at coker fB; π onto, ker π' ⊆ im ι')
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibSnakeCoker
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

/-- **ι' sends im fA into im fB.** -/
theorem coker_map_inc (na nb na' nb' : Nat) (ι ι' fA fB : Nat → Nat → R)
    (sqA : ∀ a i, i < nb' → mvec (toSemi K) nb fB (mvec (toSemi K) na ι a) i
      = mvec (toSemi K) na' ι' (mvec (toSemi K) na fA a) i)
    (y : Nat → R) (hy : Img K na' na fA y) : Img K nb' nb fB (mvec (toSemi K) na' ι' y) := by
  obtain ⟨a, ha⟩ := hy
  exact ⟨mvec (toSemi K) na ι a, fun i hi => (sqA a i hi).trans (mvec_congr K na' ι' _ y ha i)⟩

/-- **π' sends im fB into im fC.** -/
theorem coker_map_proj (nb nc nb' nc' : Nat) (π π' fB fC : Nat → Nat → R)
    (sqC : ∀ b i, i < nc' → mvec (toSemi K) nc fC (mvec (toSemi K) nb π b) i
      = mvec (toSemi K) nb' π' (mvec (toSemi K) nb fB b) i)
    (y : Nat → R) (hy : Img K nb' nb fB y) : Img K nc' nc fC (mvec (toSemi K) nb' π' y) := by
  obtain ⟨b, hb⟩ := hy
  exact ⟨mvec (toSemi K) nb π b, fun i hi => (sqC b i hi).trans (mvec_congr K nb' π' _ y hb i)⟩

/-- **The composite coker fA → coker fC is zero** (already zero on A'). -/
theorem coker_comp (na' nb' nc' nc : Nat) (ι' π' fC : Nat → Nat → R)
    (h0 : ∀ x i, i < nc' → mvec (toSemi K) nb' π' (mvec (toSemi K) na' ι' x) i = K.zero)
    (x : Nat → R) : Img K nc' nc fC (mvec (toSemi K) nb' π' (mvec (toSemi K) na' ι' x)) :=
  ⟨vzero K, fun i hi => (mvec_zero K nc fC i).trans (h0 x i hi).symm⟩

/-- **Exactness of the cokernel row at coker fB.** -/
theorem coker_exact (nb nc na' nb' nc' : Nat) (π ι' π' fB fC : Nat → Nat → R)
    (sqC : ∀ b i, i < nc' → mvec (toSemi K) nc fC (mvec (toSemi K) nb π b) i
      = mvec (toSemi K) nb' π' (mvec (toSemi K) nb fB b) i)
    (onto : ∀ c : Nat → R, ∃ b, VEq nc (mvec (toSemi K) nb π b) c)
    (exB' : ∀ y, Ker K nc' nb' π' y → Img K nb' na' ι' y)
    (b' : Nat → R) (hb' : Img K nc' nc fC (mvec (toSemi K) nb' π' b')) :
    ∃ a' b, ∀ i, i < nb' → b' i = K.add (mvec (toSemi K) na' ι' a' i) (mvec (toSemi K) nb fB b i) := by
  obtain ⟨c, hc⟩ := hb'
  obtain ⟨b, hb⟩ := onto c
  have hker : Ker K nc' nb' π' (vadd K b' (vneg K (mvec (toSemi K) nb fB b))) := fun i hi => by
    rw [mvec_add, mvec_neg, ← sqC b i hi, mvec_congr K nc fC _ c hb i, hc i hi]; lib_ring
  obtain ⟨a', ha'⟩ := exB' _ hker
  refine ⟨a', b, fun i hi => ?_⟩
  rw [ha' i hi]
  show b' i = K.add (K.add (b' i) (K.neg (mvec (toSemi K) nb fB b i))) (mvec (toSemi K) nb fB b i)
  lib_ring

end LibSnakeCoker

#print axioms LibSnakeCoker.coker_map_inc
#print axioms LibSnakeCoker.coker_map_proj
#print axioms LibSnakeCoker.coker_comp
#print axioms LibSnakeCoker.coker_exact
