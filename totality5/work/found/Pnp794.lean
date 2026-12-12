/-
  T330 piece 794. found/Pnp794 -- Kannan's theorem from its parts (route (a)-3: the case split that
  turns Karp-Lipton and the third-level hard language into a second-level hard language).

  Classes are predicates on languages. Parts: sig3_hard (some third-level language H is outside a
  size class Sz, Pnp791 with Pnp777), kl (if every NP language is in P/poly, the third level is
  inside the second, Karp-Lipton, Pnp783-Pnp788), np_sig2 (NP inside the second level), and
  sz_ppoly (the size class inside P/poly). With excluded middle on the statement "NP is inside
  P/poly" taken as a hypothesis (the classical point, not a global axiom), some second-level
  language is outside Sz (kannan): if NP is inside P/poly, H itself is second level; otherwise
  some NP language is outside P/poly, hence outside Sz.
  principle: AXIOM_SOURCES#AS-LEM (lem is a hypothesis of kannan only).
    * kannan.
  Written with ASCII forms only. CIC dependence: none.
-/
namespace Found.Pnp794

theorem kannan (NP Sig2 Sig3 Ppoly Sz : (List Bool -> Bool) -> Prop)
    (lem : (forall L, NP L -> Ppoly L) \/ Not (forall L, NP L -> Ppoly L))
    (dne : Not (forall L, NP L -> Ppoly L) -> Exists fun L => NP L /\ Not (Ppoly L))
    (sig3_hard : Exists fun H => Sig3 H /\ Not (Sz H))
    (kl : (forall L, NP L -> Ppoly L) -> forall L, Sig3 L -> Sig2 L)
    (np_sig2 : forall L, NP L -> Sig2 L)
    (sz_ppoly : forall L, Sz L -> Ppoly L) :
    Exists fun L => Sig2 L /\ Not (Sz L) :=
  match lem with
  | Or.inl h => match sig3_hard with
    | ⟨H, h3, hs⟩ => ⟨H, kl h H h3, hs⟩
  | Or.inr h => match dne h with
    | ⟨L, hn, hp⟩ => ⟨L, np_sig2 L hn, fun hs => hp (sz_ppoly L hs)⟩

end Found.Pnp794

#print axioms Found.Pnp794.kannan
