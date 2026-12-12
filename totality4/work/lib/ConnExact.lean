/-
  lib/ConnExact.lean — T46 shared library: exactness of the long exact cohomology sequence
  … → H^k(A) →ι H^k(B) →π H^k(C) →δ H^(k+1)(A) →ι1 H^(k+1)(B) → …  of 0 → A → B → C → 0
  (notation of lib/Connecting: dimensions na, na1, nb0, nb, nb1, nc0, nc, nc1; maps dA, dB0, dB, dC0, ι, ι1, π0, π).
    exact_C_in    δ(π[b]) = 0: b a cocycle, ι1 a = dB b ⇒ a is a coboundary (ι1 injective)
    exact_C_out   δ[c] = 0 ⇒ c = π b' for a cocycle b' (b' = b − ι a0)
    exact_B       π[b] = 0 ⇒ [b] = ι[a] for a cocycle a (π0 onto, exactness at B_k, ι1 injective)
    exact_A       ι1(δ[c]) = 0: ι1 a = dB b is a coboundary
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Connecting

namespace LibConnExact
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibConnecting

variable {R : Type} (K : CRing R)

/-- **δ ∘ π = 0 on classes.** -/
theorem exact_C_in (na na1 nb nb1 : Nat) (dA dB ι1 : Nat → Nat → R)
    (inj1 : ∀ a, Ker K nb1 na1 ι1 a → VEq na1 a (vzero K))
    (b a : Nat → R) (hb : Cocyc K nb1 nb dB b)
    (ha : VEq nb1 (mvec (toSemi K) na1 ι1 a) (mvec (toSemi K) nb dB b)) : Cobd K na1 na dA a :=
  (cobd_sub K na1 na dA).congr _ _ (fun i hi => (inj1 a (fun j hj => (ha j hj).trans (hb j hj)) i hi).symm)
    (cobd_sub K na1 na dA).zero

/-- **ker δ ⊆ im π**: if δ[c] = 0 then c = π b' with b' a cocycle. -/
theorem exact_C_out (na na1 nb nb1 nc : Nat) (dA dB ι ι1 π : Nat → Nat → R)
    (sqι1 : ∀ a i, i < nb1 → mvec (toSemi K) nb dB (mvec (toSemi K) na ι a) i
      = mvec (toSemi K) na1 ι1 (mvec (toSemi K) na dA a) i)
    (πι : ∀ a i, i < nc → mvec (toSemi K) nb π (mvec (toSemi K) na ι a) i = K.zero)
    (c b a : Nat → R) (hb : VEq nc (mvec (toSemi K) nb π b) c)
    (ha : VEq nb1 (mvec (toSemi K) na1 ι1 a) (mvec (toSemi K) nb dB b)) (h0 : Cobd K na1 na dA a) :
    ∃ b', Cocyc K nb1 nb dB b' ∧ VEq nc (mvec (toSemi K) nb π b') c := by
  obtain ⟨a0, ha0⟩ := h0
  refine ⟨vadd K b (vneg K (mvec (toSemi K) na ι a0)), fun i hi => ?_, fun i hi => ?_⟩
  · show mvec (toSemi K) nb dB (vadd K b (vneg K (mvec (toSemi K) na ι a0))) i = K.zero
    rw [mvec_add, mvec_neg, sqι1 a0 i hi, mvec_congr K na1 ι1 _ _ ha0 i, ← ha i hi]; lib_ring
  · show mvec (toSemi K) nb π (vadd K b (vneg K (mvec (toSemi K) na ι a0))) i = c i
    rw [mvec_add, mvec_neg, πι a0 i hi, hb i hi]; lib_ring

/-- **ker π ⊆ im ι on cohomology**: b a cocycle with π b a coboundary ⇒ b ≡ ι a (mod im dB0), a a cocycle. -/
theorem exact_B (na na1 nb0 nb nb1 nc0 nc : Nat) (dA dB0 dB dC0 ι ι1 π0 π : Nat → Nat → R)
    (sqι1 : ∀ a i, i < nb1 → mvec (toSemi K) nb dB (mvec (toSemi K) na ι a) i
      = mvec (toSemi K) na1 ι1 (mvec (toSemi K) na dA a) i)
    (sqπ0 : ∀ b i, i < nc → mvec (toSemi K) nc0 dC0 (mvec (toSemi K) nb0 π0 b) i
      = mvec (toSemi K) nb π (mvec (toSemi K) nb0 dB0 b) i)
    (ddB : ∀ b i, i < nb1 → mvec (toSemi K) nb dB (mvec (toSemi K) nb0 dB0 b) i = K.zero)
    (ex0 : ∀ y, Ker K nc nb π y → Img K nb na ι y)
    (onto0 : ∀ c, ∃ b, VEq nc0 (mvec (toSemi K) nb0 π0 b) c)
    (inj1 : ∀ a, Ker K nb1 na1 ι1 a → VEq na1 a (vzero K))
    (b : Nat → R) (hb : Cocyc K nb1 nb dB b) (hπ : Cobd K nc nc0 dC0 (mvec (toSemi K) nb π b)) :
    ∃ a, Cocyc K na1 na dA a ∧ CohEq K nb nb0 dB0 b (mvec (toSemi K) na ι a) := by
  obtain ⟨c0, hc0⟩ := hπ
  obtain ⟨b0, hb0⟩ := onto0 c0
  have hw : Ker K nc nb π (vadd K b (vneg K (mvec (toSemi K) nb0 dB0 b0))) := by
    intro i hi
    rw [mvec_add, mvec_neg, ← sqπ0 b0 i hi, mvec_congr K nc0 dC0 _ _ hb0 i, hc0 i hi]; lib_ring
  obtain ⟨a, ha⟩ := ex0 _ hw
  refine ⟨a, inj1 _ (fun i hi => ?_), ⟨b0, fun i hi => ?_⟩⟩
  · rw [← sqι1 a i hi, mvec_congr K nb dB _ _ ha i, mvec_add, mvec_neg, hb i hi, ddB b0 i hi]; lib_ring
  · show mvec (toSemi K) nb0 dB0 b0 i = K.add (b i) (K.neg (mvec (toSemi K) na ι a i))
    rw [ha i hi]
    show mvec (toSemi K) nb0 dB0 b0 i = K.add (b i) (K.neg (K.add (b i) (K.neg (mvec (toSemi K) nb0 dB0 b0 i))))
    lib_ring

/-- **ι1 ∘ δ = 0 on classes.** -/
theorem exact_A (na1 nb nb1 : Nat) (dB ι1 : Nat → Nat → R) (a b : Nat → R)
    (ha : VEq nb1 (mvec (toSemi K) na1 ι1 a) (mvec (toSemi K) nb dB b)) :
    Cobd K nb1 nb dB (mvec (toSemi K) na1 ι1 a) :=
  ⟨b, fun i hi => (ha i hi).symm⟩

end LibConnExact

#print axioms LibConnExact.exact_C_in
#print axioms LibConnExact.exact_C_out
#print axioms LibConnExact.exact_B
#print axioms LibConnExact.exact_A
