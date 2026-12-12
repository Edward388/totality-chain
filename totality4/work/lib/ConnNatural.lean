/-
  lib/ConnNatural.lean — T46 shared library: the connecting map is natural.
  A map of short exact sequences (fA1 : A_(k+1) → A'_(k+1), fB : B_k → B'_k, fB1 : B_(k+1) → B'_(k+1),
  fC : C_k → C'_k) commuting with ι1, π and d_B (action form). Notation of lib/Connecting, primes for the target.
    nat_lift      π b = c ⇒ π'(fB b) = fC c                       (fB b lifts fC c)
    nat_delta     ι1 a = dB b ⇒ ι1'(fA1 a) = dB'(fB b)            (fA1 a is a choice for δ'(fC c))
    conn_natural  every choice a' for δ'[fC c] is cohomologous to fA1 a:  δ' ∘ fC = fA1 ∘ δ on classes
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Connecting

namespace LibConnNatural
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibConnecting

variable {R : Type} (K : CRing R)

theorem nat_lift (nb nc nb' nc' : Nat) (π π' fB fC : Nat → Nat → R)
    (sqπ : ∀ b i, i < nc' → mvec (toSemi K) nb' π' (mvec (toSemi K) nb fB b) i
      = mvec (toSemi K) nc fC (mvec (toSemi K) nb π b) i)
    (b c : Nat → R) (hb : VEq nc (mvec (toSemi K) nb π b) c) :
    VEq nc' (mvec (toSemi K) nb' π' (mvec (toSemi K) nb fB b)) (mvec (toSemi K) nc fC c) :=
  fun i hi => (sqπ b i hi).trans (mvec_congr K nc fC _ _ hb i)

theorem nat_delta (na1 nb nb1 na1' nb' nb1' : Nat) (ι1 ι1' dB dB' fA1 fB fB1 : Nat → Nat → R)
    (sqι : ∀ a i, i < nb1' → mvec (toSemi K) na1' ι1' (mvec (toSemi K) na1 fA1 a) i
      = mvec (toSemi K) nb1 fB1 (mvec (toSemi K) na1 ι1 a) i)
    (sqd : ∀ b i, i < nb1' → mvec (toSemi K) nb' dB' (mvec (toSemi K) nb fB b) i
      = mvec (toSemi K) nb1 fB1 (mvec (toSemi K) nb dB b) i)
    (a b : Nat → R) (ha : VEq nb1 (mvec (toSemi K) na1 ι1 a) (mvec (toSemi K) nb dB b)) :
    VEq nb1' (mvec (toSemi K) na1' ι1' (mvec (toSemi K) na1 fA1 a)) (mvec (toSemi K) nb' dB' (mvec (toSemi K) nb fB b)) :=
  fun i hi => ((sqι a i hi).trans (mvec_congr K nb1 fB1 _ _ ha i)).trans (sqd b i hi).symm

/-- **Naturality of δ.** The primed sequence has the hypotheses of delta_welldef. -/
theorem conn_natural (na1 nb nb1 nc : Nat) (na' na1' nb0' nb' nb1' nc0' nc' : Nat)
    (ι1 π dB fA1 fB fB1 fC : Nat → Nat → R) (dA' dB0' dB' dC0' ι' ι1' π0' π' : Nat → Nat → R)
    (sqπ : ∀ b i, i < nc' → mvec (toSemi K) nb' π' (mvec (toSemi K) nb fB b) i
      = mvec (toSemi K) nc fC (mvec (toSemi K) nb π b) i)
    (sqι : ∀ a i, i < nb1' → mvec (toSemi K) na1' ι1' (mvec (toSemi K) na1 fA1 a) i
      = mvec (toSemi K) nb1 fB1 (mvec (toSemi K) na1 ι1 a) i)
    (sqd : ∀ b i, i < nb1' → mvec (toSemi K) nb' dB' (mvec (toSemi K) nb fB b) i
      = mvec (toSemi K) nb1 fB1 (mvec (toSemi K) nb dB b) i)
    (sqι1' : ∀ a i, i < nb1' → mvec (toSemi K) nb' dB' (mvec (toSemi K) na' ι' a) i
      = mvec (toSemi K) na1' ι1' (mvec (toSemi K) na' dA' a) i)
    (sqπ0' : ∀ b i, i < nc' → mvec (toSemi K) nc0' dC0' (mvec (toSemi K) nb0' π0' b) i
      = mvec (toSemi K) nb' π' (mvec (toSemi K) nb0' dB0' b) i)
    (ddB' : ∀ b i, i < nb1' → mvec (toSemi K) nb' dB' (mvec (toSemi K) nb0' dB0' b) i = K.zero)
    (ex0' : ∀ y, Ker K nc' nb' π' y → Img K nb' na' ι' y)
    (onto0' : ∀ c, ∃ b, VEq nc0' (mvec (toSemi K) nb0' π0' b) c)
    (inj1' : ∀ a, Ker K nb1' na1' ι1' a → VEq na1' a (vzero K))
    (c b a b' a' : Nat → R)
    (hb : VEq nc (mvec (toSemi K) nb π b) c) (ha : VEq nb1 (mvec (toSemi K) na1 ι1 a) (mvec (toSemi K) nb dB b))
    (hb' : VEq nc' (mvec (toSemi K) nb' π' b') (mvec (toSemi K) nc fC c))
    (ha' : VEq nb1' (mvec (toSemi K) na1' ι1' a') (mvec (toSemi K) nb' dB' b')) :
    CohEq K na1' na' dA' a' (mvec (toSemi K) na1 fA1 a) :=
  delta_welldef K na' na1' nb0' nb' nb1' nc0' nc' dA' dB0' dB' dC0' ι' ι1' π0' π' sqι1' sqπ0' ddB' ex0' onto0' inj1'
    _ _ b' (mvec (toSemi K) nb fB b) a' _ (coh_refl K nc' nc0' dC0' _) hb'
    (nat_lift K nb nc nb' nc' π π' fB fC sqπ b c hb) ha'
    (nat_delta K na1 nb nb1 na1' nb' nb1' ι1 ι1' dB dB' fA1 fB fB1 sqι sqd a b ha)

end LibConnNatural

#print axioms LibConnNatural.nat_lift
#print axioms LibConnNatural.nat_delta
#print axioms LibConnNatural.conn_natural
