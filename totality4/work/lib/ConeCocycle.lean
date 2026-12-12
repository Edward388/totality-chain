/-
  lib/ConeCocycle.lean — T46 shared library: cocycles and coboundaries of the mapping cone (notation of
  lib/ConeComplex: D(a, b) = (coneFst a, coneSnd a b) = (−d_A a, f a + d_B b)).
    cone_cocyc_fst    D(a, b) = 0 in the first component  ⇒  d_A a = 0
    cone_cocyc_snd    D(a, b) = 0 in the second component ⇒  f a ∈ im d_B   (f a = d_B(−b))
    cone_cocyc_of     d_A a = 0 and f a = d_B(−b)  ⇒  D(a, b) = 0
    cone_cobd_fst     (a, b) = D(a0, b0)  ⇒  a = d_A(−a0)   (projection to A[1] respects coboundaries)
    cone_delta        for d_A a = 0 the lift (a, 0) has D(a, 0) = (0, f a): the connecting map of
                      0 → B → Cone(f) → A[1] → 0 is H(f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConeComplex

namespace LibConeCocycle
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibConeComplex

variable {R : Type} (K : CRing R)

section C
variable (a1 a2 b0 b1 : Nat) (dA dB f : Nat → Nat → R)

theorem neg_eq_zero (x : R) (h : K.neg x = K.zero) : x = K.zero := by
  have e : x = K.neg (K.neg x) := by lib_ring
  rw [e, h]; lib_ring

theorem eq_neg_of_add_zero (x y : R) (h : K.add x y = K.zero) : K.neg y = x := by
  have e : K.neg y = K.add x (K.neg (K.add x y)) := by lib_ring
  rw [e, h]; lib_ring

/-- **First component of a cone cocycle: a is a cocycle of A.** -/
theorem cone_cocyc_fst (a : Nat → R) (h : VEq a2 (coneFst K a1 dA a) (vzero K)) : Ker K a2 a1 dA a :=
  fun i hi => neg_eq_zero K _ (h i hi)

/-- **Second component of a cone cocycle: f a is a coboundary of B.** -/
theorem cone_cocyc_snd (a b : Nat → R) (h : VEq b1 (coneSnd K a1 b0 dB f a b) (vzero K)) :
    Img K b1 b0 dB (mvec (toSemi K) a1 f a) :=
  ⟨vneg K b, fun i hi => by rw [mvec_neg]; exact eq_neg_of_add_zero K _ _ (h i hi)⟩

/-- **Converse: such (a, b) is a cone cocycle.** -/
theorem cone_cocyc_of (a b : Nat → R) (ha : Ker K a2 a1 dA a)
    (hb : ∀ i, i < b1 → mvec (toSemi K) a1 f a i = mvec (toSemi K) b0 dB (vneg K b) i) :
    VEq a2 (coneFst K a1 dA a) (vzero K) ∧ VEq b1 (coneSnd K a1 b0 dB f a b) (vzero K) :=
  ⟨fun i hi => by show K.neg (mvec (toSemi K) a1 dA a i) = K.zero; rw [ha i hi]; lib_ring,
   fun i hi => by
     show K.add (mvec (toSemi K) a1 f a i) (mvec (toSemi K) b0 dB b i) = K.zero
     rw [hb i hi, mvec_neg]; lib_ring⟩

/-- **First component of a cone coboundary is a coboundary of A.** -/
theorem cone_cobd_fst (a a0 : Nat → R) (h : VEq a2 (coneFst K a1 dA a0) a) : Img K a2 a1 dA a :=
  ⟨vneg K a0, fun i hi => by rw [mvec_neg]; exact h i hi⟩

/-- **The connecting map of the cone sequence is f.** -/
theorem cone_delta (a : Nat → R) (ha : Ker K a2 a1 dA a) :
    VEq a2 (coneFst K a1 dA a) (vzero K) ∧ VEq b1 (coneSnd K a1 b0 dB f a (vzero K)) (mvec (toSemi K) a1 f a) :=
  ⟨fun i hi => by show K.neg (mvec (toSemi K) a1 dA a i) = K.zero; rw [ha i hi]; lib_ring,
   fun i _ => by
     show K.add (mvec (toSemi K) a1 f a i) (mvec (toSemi K) b0 dB (vzero K) i) = mvec (toSemi K) a1 f a i
     rw [mvec_zero]; lib_ring⟩

end C
end LibConeCocycle

#print axioms LibConeCocycle.neg_eq_zero
#print axioms LibConeCocycle.eq_neg_of_add_zero
#print axioms LibConeCocycle.cone_cocyc_fst
#print axioms LibConeCocycle.cone_cocyc_snd
#print axioms LibConeCocycle.cone_cocyc_of
#print axioms LibConeCocycle.cone_cobd_fst
#print axioms LibConeCocycle.cone_delta
