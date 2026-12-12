/-
  lib/ExactRank.lean — T46 shared library: dimensions add along a short exact sequence 0 → A →ι B →π C → 0.
  A basis of A (columns of Ea, p of them) and lifts L of a basis of C (columns of Ec, q of them, π L = Ec) give a
  basis of B with p + q members: y = ι(Ea u) + L v.
    ses_span    every y in B is ι(Ea u) + L v               (span of A, span of C, exactness at B)
    ses_indep   ι(Ea u) + L v = 0 ⇒ u = 0 and v = 0          (independence of both, π ι = 0, ι injective)
  So dim B = dim A + dim C, the base of the Euler characteristic. Works over any commutative ring.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibExactRank
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

section SES
variable (na nb nc p q : Nat) (ι π Ea Ec L : Nat → Nat → R)

/-- The candidate family on B. -/
def fam (u v : Nat → R) : Nat → R :=
  vadd K (mvec (toSemi K) na ι (mvec (toSemi K) p Ea u)) (mvec (toSemi K) q L v)

/-- **Spanning.** -/
theorem ses_span
    (spanA : ∀ x, ∃ u, VEq na (mvec (toSemi K) p Ea u) x)
    (spanC : ∀ z, ∃ v, VEq nc (mvec (toSemi K) q Ec v) z)
    (lift : ∀ v i, i < nc → mvec (toSemi K) nb π (mvec (toSemi K) q L v) i = mvec (toSemi K) q Ec v i)
    (exB : ∀ y, Ker K nc nb π y → Img K nb na ι y)
    (y : Nat → R) : ∃ u v, VEq nb (fam K na p q ι Ea L u v) y := by
  obtain ⟨v, hv⟩ := spanC (mvec (toSemi K) nb π y)
  have hk : Ker K nc nb π (vadd K y (vneg K (mvec (toSemi K) q L v))) := fun i hi => by
    rw [mvec_add, mvec_neg, lift v i hi, hv i hi]; lib_ring
  obtain ⟨x, hx⟩ := exB _ hk
  obtain ⟨u, hu⟩ := spanA x
  refine ⟨u, v, fun i hi => ?_⟩
  show K.add (mvec (toSemi K) na ι (mvec (toSemi K) p Ea u) i) (mvec (toSemi K) q L v i) = y i
  rw [mvec_congr K na ι _ x hu i, hx i hi]
  show K.add (K.add (y i) (K.neg (mvec (toSemi K) q L v i))) (mvec (toSemi K) q L v i) = y i
  lib_ring

/-- **Independence.** -/
theorem ses_indep
    (indA : ∀ u, Ker K na p Ea u → VEq p u (vzero K))
    (indC : ∀ v, Ker K nc q Ec v → VEq q v (vzero K))
    (lift : ∀ v i, i < nc → mvec (toSemi K) nb π (mvec (toSemi K) q L v) i = mvec (toSemi K) q Ec v i)
    (piι : ∀ x i, i < nc → mvec (toSemi K) nb π (mvec (toSemi K) na ι x) i = K.zero)
    (injι : ∀ x, Ker K nb na ι x → VEq na x (vzero K))
    (u v : Nat → R) (h : VEq nb (fam K na p q ι Ea L u v) (vzero K)) :
    VEq p u (vzero K) ∧ VEq q v (vzero K) := by
  have hv : VEq q v (vzero K) := indC v (fun i hi => by
    have e := mvec_congr K nb π _ _ h i
    rw [mvec_zero] at e
    have e2 : mvec (toSemi K) nb π (fam K na p q ι Ea L u v) i
        = K.add (mvec (toSemi K) nb π (mvec (toSemi K) na ι (mvec (toSemi K) p Ea u)) i)
            (mvec (toSemi K) nb π (mvec (toSemi K) q L v) i) := mvec_add K nb π _ _ i
    rw [e2, piι _ i hi, lift v i hi] at e
    rw [← e]; lib_ring)
  have hL : ∀ i, mvec (toSemi K) q L v i = K.zero := fun i =>
    (mvec_congr K q L v (vzero K) hv i).trans (mvec_zero K q L i)
  have hι : Ker K nb na ι (mvec (toSemi K) p Ea u) := fun i hi => by
    have e := h i hi
    have e2 : fam K na p q ι Ea L u v i
        = K.add (mvec (toSemi K) na ι (mvec (toSemi K) p Ea u) i) (mvec (toSemi K) q L v i) := rfl
    rw [e2, hL i] at e
    have e' : K.add (mvec (toSemi K) na ι (mvec (toSemi K) p Ea u) i) K.zero = K.zero := e
    exact (show mvec (toSemi K) na ι (mvec (toSemi K) p Ea u) i
      = K.add (mvec (toSemi K) na ι (mvec (toSemi K) p Ea u) i) K.zero by lib_ring).trans e'
  exact ⟨indA u (fun i hi => injι _ hι i hi), hv⟩

end SES
end LibExactRank

#print axioms LibExactRank.ses_span
#print axioms LibExactRank.ses_indep
