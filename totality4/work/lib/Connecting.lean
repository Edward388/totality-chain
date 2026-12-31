/-
  lib/Connecting.lean — T46 shared library: the connecting map of a short exact sequence of cochain complexes
  0 → A → B → C → 0 of finite free modules (matrices acting on vectors Nat → R read on [0, dim)).
  Degrees: A_k (na) →dA A_(k+1) (na1) →dA1 A_(k+2) (na2);  B_(k−1) (nb0) →dB0 B_k (nb) →dB B_(k+1) (nb1) →dB1 B_(k+2) (nb2);
  C_(k−1) (nc0) →dC0 C_k (nc) →dC C_(k+1) (nc1);  ι, ι1, ι2 : A → B and π0, π, π1 : B → C commute with d.
  For a cocycle c ∈ C_k pick b with π b = c and a with ι1 a = dB b; then δ[c] = [a].
    delta_exists     such a exists (exactness at B_(k+1))
    delta_cocyc      a is a cocycle (ι2 injective)
    delta_welldef    cohomologous c, c' and any choices b, b', a, a' give cohomologous a, a'
                     (π0 onto, exactness at B_k, ι1 injective, dB dB0 = 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibConnecting
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

theorem eq_of_sub_zero (x y : R) (h : K.add x (K.neg y) = K.zero) : x = y := by
  have q : x = K.add (K.add x (K.neg y)) y := by lib_ring
  rw [q, h]; lib_ring

/-- **δ exists**: π b = c cocycle ⇒ dB b = ι1 a for some a. -/
theorem delta_exists (nc nc1 nb nb1 na1 : Nat) (dC dB π π1 ι1 : Nat → Nat → R)
    (sqπ : ∀ b i, i < nc1 → mvec (toSemi K) nc dC (mvec (toSemi K) nb π b) i
      = mvec (toSemi K) nb1 π1 (mvec (toSemi K) nb dB b) i)
    (ex1 : ∀ y, Ker K nc1 nb1 π1 y → Img K nb1 na1 ι1 y)
    (c b : Nat → R) (hb : VEq nc (mvec (toSemi K) nb π b) c) (hc : Cocyc K nc1 nc dC c) :
    ∃ a, VEq nb1 (mvec (toSemi K) na1 ι1 a) (mvec (toSemi K) nb dB b) :=
  ex1 _ (fun i hi => ((sqπ b i hi).symm.trans (mvec_congr K nc dC _ _ hb i)).trans (hc i hi))

/-- **δ lands in cocycles.** -/
theorem delta_cocyc (na1 na2 nb nb1 nb2 : Nat) (dA1 dB dB1 ι1 ι2 : Nat → Nat → R)
    (sqι2 : ∀ a i, i < nb2 → mvec (toSemi K) nb1 dB1 (mvec (toSemi K) na1 ι1 a) i
      = mvec (toSemi K) na2 ι2 (mvec (toSemi K) na1 dA1 a) i)
    (ddB1 : ∀ b i, i < nb2 → mvec (toSemi K) nb1 dB1 (mvec (toSemi K) nb dB b) i = K.zero)
    (inj2 : ∀ a, Ker K nb2 na2 ι2 a → VEq na2 a (vzero K))
    (a b : Nat → R) (ha : VEq nb1 (mvec (toSemi K) na1 ι1 a) (mvec (toSemi K) nb dB b)) :
    Cocyc K na2 na1 dA1 a :=
  inj2 _ (fun i hi => ((sqι2 a i hi).symm.trans (mvec_congr K nb1 dB1 _ _ ha i)).trans (ddB1 b i hi))

/-- **δ is well defined**: c ≡ c' (mod im dC0), π b = c, π b' = c', ι1 a = dB b, ι1 a' = dB b' ⇒ a ≡ a' (mod im dA). -/
theorem delta_welldef (na na1 nb0 nb nb1 nc0 nc : Nat) (dA dB0 dB dC0 ι ι1 π0 π : Nat → Nat → R)
    (sqι1 : ∀ a i, i < nb1 → mvec (toSemi K) nb dB (mvec (toSemi K) na ι a) i
      = mvec (toSemi K) na1 ι1 (mvec (toSemi K) na dA a) i)
    (sqπ0 : ∀ b i, i < nc → mvec (toSemi K) nc0 dC0 (mvec (toSemi K) nb0 π0 b) i
      = mvec (toSemi K) nb π (mvec (toSemi K) nb0 dB0 b) i)
    (ddB : ∀ b i, i < nb1 → mvec (toSemi K) nb dB (mvec (toSemi K) nb0 dB0 b) i = K.zero)
    (ex0 : ∀ y, Ker K nc nb π y → Img K nb na ι y)
    (onto0 : ∀ c, ∃ b, VEq nc0 (mvec (toSemi K) nb0 π0 b) c)
    (inj1 : ∀ a, Ker K nb1 na1 ι1 a → VEq na1 a (vzero K))
    (c c' b b' a a' : Nat → R) (hcc : CohEq K nc nc0 dC0 c c')
    (hb : VEq nc (mvec (toSemi K) nb π b) c) (hb' : VEq nc (mvec (toSemi K) nb π b') c')
    (ha : VEq nb1 (mvec (toSemi K) na1 ι1 a) (mvec (toSemi K) nb dB b))
    (ha' : VEq nb1 (mvec (toSemi K) na1 ι1 a') (mvec (toSemi K) nb dB b')) :
    CohEq K na1 na dA a a' := by
  obtain ⟨c0, hc0⟩ := hcc
  obtain ⟨b0, hb0⟩ := onto0 c0
  -- w = b − b' − dB0 b0 lies in ker π, hence w = ι a0
  have hw : Ker K nc nb π (vadd K (vadd K b (vneg K b')) (vneg K (mvec (toSemi K) nb0 dB0 b0))) := by
    intro i hi
    rw [mvec_add, mvec_add, mvec_neg, mvec_neg, ← sqπ0 b0 i hi, mvec_congr K nc0 dC0 _ _ hb0 i,
      hb i hi, hb' i hi]
    have t : mvec (toSemi K) nc0 dC0 c0 i = K.add (c i) (K.neg (c' i)) := hc0 i hi
    rw [t]; lib_ring
  obtain ⟨a0, ha0⟩ := ex0 _ hw
  refine ⟨a0, fun i hi => ?_⟩
  -- ι1 (dA a0 − (a − a')) = 0
  have hz := inj1 (vadd K (mvec (toSemi K) na dA a0) (vneg K (vadd K a (vneg K a')))) (fun j hj => by
    rw [mvec_add, mvec_neg, mvec_add, mvec_neg, ← sqι1 a0 j hj, mvec_congr K nb dB _ _ ha0 j,
      mvec_add, mvec_add, mvec_neg, mvec_neg, ddB b0 j hj, ha j hj, ha' j hj]
    lib_ring) i hi
  exact eq_of_sub_zero K _ _ hz

end LibConnecting

#print axioms LibConnecting.delta_exists
#print axioms LibConnecting.delta_cocyc
#print axioms LibConnecting.delta_welldef

#print axioms LibConnecting.eq_of_sub_zero
