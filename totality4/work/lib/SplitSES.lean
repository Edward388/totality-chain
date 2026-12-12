/-
  lib/SplitSES.lean — T46 shared library: a short exact sequence 0 → A →ι B →π C → 0 with a section σ (π σ = id)
  splits: every y in B is ι a + σ c, and the pair (a, c) is unique.
    split_exists   y = ι a + σ(π y) for some a                  (exactness at B)
    split_unique   ι a + σ c = ι a' + σ c' ⇒ a = a' and c = c'   (π ι = 0, π σ = id, ι injective)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibSplitSES
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

section S
variable (na nb nc : Nat) (ι π σ : Nat → Nat → R)

/-- **Existence of the splitting.** -/
theorem split_exists
    (sec : ∀ z i, i < nc → mvec (toSemi K) nb π (mvec (toSemi K) nc σ z) i = z i)
    (exB : ∀ y, Ker K nc nb π y → Img K nb na ι y)
    (y : Nat → R) : ∃ a, ∀ i, i < nb →
      y i = K.add (mvec (toSemi K) na ι a i) (mvec (toSemi K) nc σ (mvec (toSemi K) nb π y) i) := by
  have hk : Ker K nc nb π (vadd K y (vneg K (mvec (toSemi K) nc σ (mvec (toSemi K) nb π y)))) := fun i hi => by
    rw [mvec_add, mvec_neg, sec _ i hi]; lib_ring
  obtain ⟨a, ha⟩ := exB _ hk
  refine ⟨a, fun i hi => ?_⟩
  rw [ha i hi]
  show y i = K.add (K.add (y i) (K.neg (mvec (toSemi K) nc σ (mvec (toSemi K) nb π y) i)))
    (mvec (toSemi K) nc σ (mvec (toSemi K) nb π y) i)
  lib_ring

/-- **Uniqueness of the splitting.** -/
theorem split_unique
    (sec : ∀ z i, i < nc → mvec (toSemi K) nb π (mvec (toSemi K) nc σ z) i = z i)
    (piι : ∀ x i, i < nc → mvec (toSemi K) nb π (mvec (toSemi K) na ι x) i = K.zero)
    (injι : ∀ x, Ker K nb na ι x → VEq na x (vzero K))
    (a a' c c' : Nat → R)
    (h : ∀ i, i < nb → K.add (mvec (toSemi K) na ι a i) (mvec (toSemi K) nc σ c i)
      = K.add (mvec (toSemi K) na ι a' i) (mvec (toSemi K) nc σ c' i)) :
    VEq na a a' ∧ VEq nc c c' := by
  -- the difference vector in B
  let w : Nat → R := vadd K (vadd K (mvec (toSemi K) na ι a) (mvec (toSemi K) nc σ c))
    (vneg K (vadd K (mvec (toSemi K) na ι a') (mvec (toSemi K) nc σ c')))
  have hw : VEq nb w (vzero K) := fun i hi => by
    show K.add (K.add (mvec (toSemi K) na ι a i) (mvec (toSemi K) nc σ c i))
      (K.neg (K.add (mvec (toSemi K) na ι a' i) (mvec (toSemi K) nc σ c' i))) = K.zero
    rw [h i hi]; lib_ring
  have hc : VEq nc c c' := fun i hi => by
    have e := mvec_congr K nb π w (vzero K) hw i
    rw [mvec_zero] at e
    have e2 : mvec (toSemi K) nb π w i
        = K.add (K.add (mvec (toSemi K) nb π (mvec (toSemi K) na ι a) i) (mvec (toSemi K) nb π (mvec (toSemi K) nc σ c) i))
          (K.neg (K.add (mvec (toSemi K) nb π (mvec (toSemi K) na ι a') i)
            (mvec (toSemi K) nb π (mvec (toSemi K) nc σ c') i))) := by
      show mvec (toSemi K) nb π (vadd K _ _) i = _
      rw [mvec_add, mvec_neg, mvec_add, mvec_add]
    rw [e2, piι a i hi, piι a' i hi, sec c i hi, sec c' i hi] at e
    have q : c i = K.add (K.add (K.add K.zero (c i)) (K.neg (K.add K.zero (c' i)))) (c' i) := by lib_ring
    rw [q, e]; lib_ring
  have hσ : ∀ i, mvec (toSemi K) nc σ c i = mvec (toSemi K) nc σ c' i := fun i => mvec_congr K nc σ c c' hc i
  have hk : Ker K nb na ι (vadd K a (vneg K a')) := fun i hi => by
    rw [mvec_add, mvec_neg]
    have e := h i hi
    rw [hσ i] at e
    have q : K.add (mvec (toSemi K) na ι a i) (K.neg (mvec (toSemi K) na ι a' i))
        = K.add (K.add (K.add (mvec (toSemi K) na ι a i) (mvec (toSemi K) nc σ c' i))
            (K.neg (mvec (toSemi K) nc σ c' i))) (K.neg (mvec (toSemi K) na ι a' i)) := by lib_ring
    rw [q, e]; lib_ring
  refine ⟨fun i hi => ?_, hc⟩
  have e : K.add (a i) (K.neg (a' i)) = K.zero := injι _ hk i hi
  have q : a i = K.add (K.add (a i) (K.neg (a' i))) (a' i) := by lib_ring
  rw [q, e]; lib_ring

end S
end LibSplitSES

#print axioms LibSplitSES.split_exists
#print axioms LibSplitSES.split_unique
