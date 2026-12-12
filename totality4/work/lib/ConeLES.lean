/-
  lib/ConeLES.lean — T46 shared library: the long exact sequence of the mapping cone at H(A[1]) and at H(B)
  (notation of lib/ConeComplex, lib/ConeCocycle). Sequence … → H^n(A) →H(f) H^n(B) →i H^n(Cone f) →p H^(n+1)(A)
  →H(f) H^(n+1)(B) → …
    cone_les_A       a cocycle of A^(n+1) with f a ∈ im d_B lifts to a cone cocycle (a, b)       (ker H(f) ⊆ im p)
    cone_les_B_img   for x a cocycle of A^n: (0, f0 x + d_B y) = D(x, y)                          (i ∘ H(f) = 0)
    cone_les_B       (0, b) = D(x, y) ⇒ x is a cocycle and b = f0 x + d_B y                         (ker i ⊆ im H(f))
  (im p ⊆ ker H(f) is LibConeCocycle.cone_cocyc_snd; exactness at H(Cone) is lib/ConeExactH.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConeCocycle

namespace LibConeLES
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibConeComplex LibConeCocycle

variable {R : Type} (K : CRing R)

/-- **ker H(f) ⊆ im p at H^(n+1)(A).** -/
theorem cone_les_A (a1 a2 b0 b1 : Nat) (dA dB f : Nat → Nat → R)
    (a : Nat → R) (ha : Ker K a2 a1 dA a) (hf : Img K b1 b0 dB (mvec (toSemi K) a1 f a)) :
    ∃ b, VEq a2 (coneFst K a1 dA a) (vzero K) ∧ VEq b1 (coneSnd K a1 b0 dB f a b) (vzero K) := by
  obtain ⟨y, hy⟩ := hf
  refine ⟨vneg K y, fun i hi => ?_, fun i hi => ?_⟩
  · show K.neg (mvec (toSemi K) a1 dA a i) = K.zero
    rw [ha i hi]; lib_ring
  · show K.add (mvec (toSemi K) a1 f a i) (mvec (toSemi K) b0 dB (vneg K y) i) = K.zero
    rw [mvec_neg, ← hy i hi]; lib_ring

/-- **i ∘ H(f) = 0: (0, f0 x + d_B y) is the cone coboundary D(x, y) when d_A x = 0.** -/
theorem cone_les_B_img (n0 a1 bm : Nat) (dA0 dBm f0 : Nat → Nat → R)
    (x y : Nat → R) (hx : Ker K a1 n0 dA0 x) :
    VEq a1 (coneFst K n0 dA0 x) (vzero K)
      ∧ ∀ i, coneSnd K n0 bm dBm f0 x y i = vadd K (mvec (toSemi K) n0 f0 x) (mvec (toSemi K) bm dBm y) i :=
  ⟨fun i hi => by show K.neg (mvec (toSemi K) n0 dA0 x i) = K.zero; rw [hx i hi]; lib_ring, fun _ => rfl⟩

/-- **ker i ⊆ im H(f): (0, b) = D(x, y) ⇒ d_A x = 0 and b = f0 x + d_B y.** -/
theorem cone_les_B (n0 a1 bm b0 : Nat) (dA0 dBm f0 : Nat → Nat → R)
    (b x y : Nat → R) (h1 : VEq a1 (coneFst K n0 dA0 x) (vzero K)) (h2 : VEq b0 (coneSnd K n0 bm dBm f0 x y) b) :
    Ker K a1 n0 dA0 x ∧ VEq b0 (vadd K (mvec (toSemi K) n0 f0 x) (mvec (toSemi K) bm dBm y)) b :=
  ⟨fun i hi => neg_eq_zero K _ (h1 i hi), h2⟩

end LibConeLES

#print axioms LibConeLES.cone_les_A
#print axioms LibConeLES.cone_les_B_img
#print axioms LibConeLES.cone_les_B
