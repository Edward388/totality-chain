/-
  lang/FiveLem — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the five lemma at the cochain level,
  where cohomology classes are cocycles modulo coboundaries (no quotient types, as in lang/MVExact–MVUnion).
  An object is a commutative ring A (only + and − are used; cochains with pointwise operations) with two additive
  subgroups Bd ⊆ Z (coboundaries, cocycles) — SQ; x ~ y means x − y ∈ Bd (Eqv). A map is additive and sends Z to Z
  and Bd to Bd (Hom). Exactness of g, h at the middle object: h g x ~ 0 for cocycles x, and h y ~ 0 ⇒ y ~ g x for some
  cocycle x (Exact); squares commute up to coboundaries (Comm); Mono f: f x ~ 0 ⇒ x ~ 0; Epi f: every cocycle is ~ f x.
  For a commutative diagram with exact rows A1 → … → A5, B1 → … → B5 and vertical f1, …, f5:
      f1 epi, f2 mono, f4 mono  ⇒  f3 mono                                                       (five_mono)
      f2 epi, f4 epi, f5 mono   ⇒  f3 epi                                                        (five_epi)
    SQ, Hom, Eqv, Exact, Comm, Mono, Epi, eqv_symm, eqv_trans, bd_of_eqv, zsub, map_sub, map_eqv, five_mono, five_epi
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac

namespace FiveLem

open DetChain LibRing

/-- cocycles Z and coboundaries Bd ⊆ Z of an additive group (carried by a commutative ring). -/
structure SQ {A : Type} (K : CRing A) where
  Z : A → Prop
  Bd : A → Prop
  zadd : ∀ a b, Z a → Z b → Z (K.add a b)
  zneg : ∀ a, Z a → Z (K.neg a)
  badd : ∀ a b, Bd a → Bd b → Bd (K.add a b)
  bneg : ∀ a, Bd a → Bd (K.neg a)

/-- an additive map preserving cocycles and coboundaries. -/
structure Hom {A B : Type} {K : CRing A} {L : CRing B} (S : SQ K) (T : SQ L) where
  f : A → B
  add : ∀ a b, f (K.add a b) = L.add (f a) (f b)
  neg : ∀ a, f (K.neg a) = L.neg (f a)
  mz : ∀ a, S.Z a → T.Z (f a)
  mb : ∀ a, S.Bd a → T.Bd (f a)

/-- same class: the difference is a coboundary. -/
def Eqv {A : Type} {K : CRing A} (S : SQ K) (a b : A) : Prop := S.Bd (K.add a (K.neg b))

/-- exactness at the middle object of g, h. -/
structure Exact {A1 A2 A3 : Type} {K1 : CRing A1} {K2 : CRing A2} {K3 : CRing A3} {S1 : SQ K1} {S2 : SQ K2}
    {S3 : SQ K3} (g : Hom S1 S2) (h : Hom S2 S3) : Prop where
  comp : ∀ x, S1.Z x → S3.Bd (h.f (g.f x))
  ker : ∀ y, S2.Z y → S3.Bd (h.f y) → Exists fun x => S1.Z x ∧ Eqv S2 y (g.f x)

/-- the square f2 ∘ g ~ g′ ∘ f1 commutes on cocycles up to coboundaries. -/
def Comm {A1 A2 B1 B2 : Type} {K1 : CRing A1} {K2 : CRing A2} {L1 : CRing B1} {L2 : CRing B2} {S1 : SQ K1}
    {S2 : SQ K2} {T1 : SQ L1} {T2 : SQ L2} (g : Hom S1 S2) (f1 : Hom S1 T1) (f2 : Hom S2 T2) (g' : Hom T1 T2) : Prop :=
  ∀ x, S1.Z x → Eqv T2 (f2.f (g.f x)) (g'.f (f1.f x))

/-- injective on classes. -/
def Mono {A B : Type} {K : CRing A} {L : CRing B} {S : SQ K} {T : SQ L} (f : Hom S T) : Prop :=
  ∀ x, S.Z x → T.Bd (f.f x) → S.Bd x

/-- surjective on classes. -/
def Epi {A B : Type} {K : CRing A} {L : CRing B} {S : SQ K} {T : SQ L} (f : Hom S T) : Prop :=
  ∀ y, T.Z y → Exists fun x => S.Z x ∧ Eqv T y (f.f x)

section
variable {A : Type} {K : CRing A} (S : SQ K)

theorem eqv_symm (a b : A) (h : Eqv S a b) : Eqv S b a := by
  have e : K.add b (K.neg a) = K.neg (K.add a (K.neg b)) := by lib_ring
  show S.Bd (K.add b (K.neg a))
  rw [e]
  exact S.bneg _ h

theorem eqv_trans (a b c : A) (h1 : Eqv S a b) (h2 : Eqv S b c) : Eqv S a c := by
  have e : K.add a (K.neg c) = K.add (K.add a (K.neg b)) (K.add b (K.neg c)) := by lib_ring
  show S.Bd (K.add a (K.neg c))
  rw [e]
  exact S.badd _ _ h1 h2

theorem bd_of_eqv (u v : A) (h : Eqv S u v) (hv : S.Bd v) : S.Bd u := by
  have e : u = K.add (K.add u (K.neg v)) v := by lib_ring
  rw [e]
  exact S.badd _ _ h hv

theorem zsub (a b : A) (ha : S.Z a) (hb : S.Z b) : S.Z (K.add a (K.neg b)) := S.zadd _ _ ha (S.zneg _ hb)

end

section
variable {A B : Type} {K : CRing A} {L : CRing B} {S : SQ K} {T : SQ L}

theorem map_sub (φ : Hom S T) (a b : A) : φ.f (K.add a (K.neg b)) = L.add (φ.f a) (L.neg (φ.f b)) := by
  rw [φ.add, φ.neg]

theorem map_eqv (φ : Hom S T) (a b : A) (h : Eqv S a b) : Eqv T (φ.f a) (φ.f b) := by
  show T.Bd (L.add (φ.f a) (L.neg (φ.f b)))
  rw [← map_sub φ a b]
  exact φ.mb _ h

end

/-- **five lemma, injectivity.** -/
theorem five_mono {A1 A2 A3 A4 B1 B2 B3 B4 : Type} {KA1 : CRing A1} {KA2 : CRing A2} {KA3 : CRing A3}
    {KA4 : CRing A4} {KB1 : CRing B1} {KB2 : CRing B2} {KB3 : CRing B3} {KB4 : CRing B4}
    {SA1 : SQ KA1} {SA2 : SQ KA2} {SA3 : SQ KA3} {SA4 : SQ KA4} {SB1 : SQ KB1} {SB2 : SQ KB2} {SB3 : SQ KB3}
    {SB4 : SQ KB4}
    (a1 : Hom SA1 SA2) (a2 : Hom SA2 SA3) (a3 : Hom SA3 SA4) (b1 : Hom SB1 SB2) (b2 : Hom SB2 SB3) (b3 : Hom SB3 SB4)
    (f1 : Hom SA1 SB1) (f2 : Hom SA2 SB2) (f3 : Hom SA3 SB3) (f4 : Hom SA4 SB4)
    (eA2 : Exact a1 a2) (eA3 : Exact a2 a3) (eB2 : Exact b1 b2)
    (s1 : Comm a1 f1 f2 b1) (s2 : Comm a2 f2 f3 b2) (s3 : Comm a3 f3 f4 b3)
    (h1 : Epi f1) (h2 : Mono f2) (h4 : Mono f4) : Mono f3 := by
  intro x hx hfx
  have hb3 : SB4.Bd (b3.f (f3.f x)) := b3.mb _ hfx
  have hf4 : SB4.Bd (f4.f (a3.f x)) := bd_of_eqv SB4 _ _ (s3 x hx) hb3
  have ha3 : SA4.Bd (a3.f x) := h4 _ (a3.mz _ hx) hf4
  obtain ⟨y, hy, hxy⟩ := eA3.ker x hx ha3
  have e1 : Eqv SB3 (b2.f (f2.f y)) (f3.f x) :=
    eqv_symm SB3 _ _ (eqv_trans SB3 _ _ _ (map_eqv f3 _ _ hxy) (s2 y hy))
  have hb2 : SB3.Bd (b2.f (f2.f y)) := bd_of_eqv SB3 _ _ e1 hfx
  obtain ⟨z, hz, hfz⟩ := eB2.ker _ (f2.mz _ hy) hb2
  obtain ⟨w, hw, hzw⟩ := h1 z hz
  have e2 : Eqv SB2 (f2.f y) (f2.f (a1.f w)) :=
    eqv_trans SB2 _ _ _ hfz (eqv_trans SB2 _ _ _ (map_eqv b1 _ _ hzw) (eqv_symm SB2 _ _ (s1 w hw)))
  have e3 : SB2.Bd (f2.f (KA2.add y (KA2.neg (a1.f w)))) := by
    rw [map_sub]
    exact e2
  have e4 : SA2.Bd (KA2.add y (KA2.neg (a1.f w))) := h2 _ (zsub SA2 _ _ hy (a1.mz _ hw)) e3
  have e5 : Eqv SA3 x (a2.f (a1.f w)) := eqv_trans SA3 _ _ _ hxy (map_eqv a2 _ _ e4)
  exact bd_of_eqv SA3 _ _ e5 (eA2.comp w hw)

/-- **five lemma, surjectivity.** -/
theorem five_epi {A2 A3 A4 A5 B2 B3 B4 B5 : Type} {KA2 : CRing A2} {KA3 : CRing A3} {KA4 : CRing A4}
    {KA5 : CRing A5} {KB2 : CRing B2} {KB3 : CRing B3} {KB4 : CRing B4} {KB5 : CRing B5}
    {SA2 : SQ KA2} {SA3 : SQ KA3} {SA4 : SQ KA4} {SA5 : SQ KA5} {SB2 : SQ KB2} {SB3 : SQ KB3} {SB4 : SQ KB4}
    {SB5 : SQ KB5}
    (a2 : Hom SA2 SA3) (a3 : Hom SA3 SA4) (a4 : Hom SA4 SA5) (b2 : Hom SB2 SB3) (b3 : Hom SB3 SB4) (b4 : Hom SB4 SB5)
    (f2 : Hom SA2 SB2) (f3 : Hom SA3 SB3) (f4 : Hom SA4 SB4) (f5 : Hom SA5 SB5)
    (eA4 : Exact a3 a4) (eB3 : Exact b2 b3) (eB4 : Exact b3 b4)
    (s2 : Comm a2 f2 f3 b2) (s3 : Comm a3 f3 f4 b3) (s4 : Comm a4 f4 f5 b4)
    (h2 : Epi f2) (h4 : Epi f4) (h5 : Mono f5) : Epi f3 := by
  intro y hy
  obtain ⟨u, hu, hyu⟩ := h4 _ (b3.mz _ hy)
  have e1 : Eqv SB5 (f5.f (a4.f u)) (b4.f (b3.f y)) :=
    eqv_trans SB5 _ _ _ (s4 u hu) (eqv_symm SB5 _ _ (map_eqv b4 _ _ hyu))
  have e2 : SB5.Bd (f5.f (a4.f u)) := bd_of_eqv SB5 _ _ e1 (eB4.comp y hy)
  have e3 : SA5.Bd (a4.f u) := h5 _ (a4.mz _ hu) e2
  obtain ⟨x, hx, hux⟩ := eA4.ker u hu e3
  have e4 : Eqv SB4 (b3.f y) (b3.f (f3.f x)) :=
    eqv_trans SB4 _ _ _ hyu (eqv_trans SB4 _ _ _ (map_eqv f4 _ _ hux) (s3 x hx))
  have e5 : SB4.Bd (b3.f (KB3.add y (KB3.neg (f3.f x)))) := by
    rw [map_sub]
    exact e4
  obtain ⟨v, hv, hyv⟩ := eB3.ker _ (zsub SB3 _ _ hy (f3.mz _ hx)) e5
  obtain ⟨t, ht, hvt⟩ := h2 v hv
  have e6 : Eqv SB3 (b2.f v) (f3.f (a2.f t)) :=
    eqv_trans SB3 _ _ _ (map_eqv b2 _ _ hvt) (eqv_symm SB3 _ _ (s2 t ht))
  refine ⟨KA3.add x (a2.f t), SA3.zadd _ _ hx (a2.mz _ ht), ?_⟩
  show SB3.Bd (KB3.add y (KB3.neg (f3.f (KA3.add x (a2.f t)))))
  rw [f3.add, show KB3.add y (KB3.neg (KB3.add (f3.f x) (f3.f (a2.f t))))
    = KB3.add (KB3.add (KB3.add y (KB3.neg (f3.f x))) (KB3.neg (b2.f v))) (KB3.add (b2.f v) (KB3.neg (f3.f (a2.f t))))
    by lib_ring]
  exact SB3.badd _ _ hyv e6

end FiveLem

#print axioms FiveLem.SQ
#print axioms FiveLem.Hom
#print axioms FiveLem.Eqv
#print axioms FiveLem.Exact
#print axioms FiveLem.Comm
#print axioms FiveLem.Mono
#print axioms FiveLem.Epi
#print axioms FiveLem.eqv_symm
#print axioms FiveLem.eqv_trans
#print axioms FiveLem.bd_of_eqv
#print axioms FiveLem.zsub
#print axioms FiveLem.map_sub
#print axioms FiveLem.map_eqv
#print axioms FiveLem.five_mono
#print axioms FiveLem.five_epi
