/-
  lang/FiveLemF — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the five lemma of lang/FiveLem for
  objects whose elements are functions D → R (cochains), with all identities pointwise. A ring structure on
  D → R with equalities of functions would need function extensionality (Quot.sound); here an object only asks that
  its coboundaries are closed under pointwise equality (bext), and maps are additive pointwise.
      SQ, Hom, Eqv, Exact, Comm, Mono, Epi, five_mono, five_epi, five_iso
  Direct sums are functions on the disjoint union D ⊕ E (sqProd, sumF, homProd), and a direct sum of maps
  injective (surjective) on classes is one (mono_prod, epi_prod).
    SQ, Hom, Eqv, Exact, Comm, Mono, Epi, eqv_symm, eqv_trans, bd_of_eqv, zsub, map_sub, map_eqv, five_mono,
    five_epi, five_iso, sqProd, sumF, homProd, mono_prod, epi_prod
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac

namespace FiveLemF

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- cocycles Z and coboundaries Bd among the functions D → R; Bd is closed under pointwise equality. -/
structure SQ (D : Type) where
  Z : (D → R) → Prop
  Bd : (D → R) → Prop
  zadd : ∀ a b, Z a → Z b → Z (fun d => K.add (a d) (b d))
  zneg : ∀ a, Z a → Z (fun d => K.neg (a d))
  badd : ∀ a b, Bd a → Bd b → Bd (fun d => K.add (a d) (b d))
  bneg : ∀ a, Bd a → Bd (fun d => K.neg (a d))
  bext : ∀ a b, (∀ d, a d = b d) → Bd a → Bd b

end

section
variable {R : Type} {K : CRing R}

/-- a pointwise additive map preserving cocycles and coboundaries. -/
structure Hom {D E : Type} (S : SQ K D) (T : SQ K E) where
  f : (D → R) → E → R
  add : ∀ a b e, f (fun d => K.add (a d) (b d)) e = K.add (f a e) (f b e)
  neg : ∀ a e, f (fun d => K.neg (a d)) e = K.neg (f a e)
  mz : ∀ a, S.Z a → T.Z (f a)
  mb : ∀ a, S.Bd a → T.Bd (f a)

/-- same class: the pointwise difference is a coboundary. -/
def Eqv {D : Type} (S : SQ K D) (a b : D → R) : Prop := S.Bd (fun d => K.add (a d) (K.neg (b d)))

/-- exactness at the middle object of g, h. -/
structure Exact {D1 D2 D3 : Type} {S1 : SQ K D1} {S2 : SQ K D2} {S3 : SQ K D3} (g : Hom S1 S2) (h : Hom S2 S3) :
    Prop where
  comp : ∀ x, S1.Z x → S3.Bd (h.f (g.f x))
  ker : ∀ y, S2.Z y → S3.Bd (h.f y) → Exists fun x => S1.Z x ∧ Eqv S2 y (g.f x)

/-- the square f2 ∘ g ~ g′ ∘ f1 commutes on cocycles up to coboundaries. -/
def Comm {D1 D2 E1 E2 : Type} {S1 : SQ K D1} {S2 : SQ K D2} {T1 : SQ K E1} {T2 : SQ K E2} (g : Hom S1 S2)
    (f1 : Hom S1 T1) (f2 : Hom S2 T2) (g' : Hom T1 T2) : Prop :=
  ∀ x, S1.Z x → Eqv T2 (f2.f (g.f x)) (g'.f (f1.f x))

/-- injective on classes. -/
def Mono {D E : Type} {S : SQ K D} {T : SQ K E} (f : Hom S T) : Prop := ∀ x, S.Z x → T.Bd (f.f x) → S.Bd x

/-- surjective on classes. -/
def Epi {D E : Type} {S : SQ K D} {T : SQ K E} (f : Hom S T) : Prop :=
  ∀ y, T.Z y → Exists fun x => S.Z x ∧ Eqv T y (f.f x)

theorem eqv_symm {D : Type} (S : SQ K D) (a b : D → R) (h : Eqv S a b) : Eqv S b a :=
  S.bext _ _ (fun d => by
    show K.neg (K.add (a d) (K.neg (b d))) = K.add (b d) (K.neg (a d))
    lib_ring) (S.bneg _ h)

theorem eqv_trans {D : Type} (S : SQ K D) (a b c : D → R) (h1 : Eqv S a b) (h2 : Eqv S b c) : Eqv S a c :=
  S.bext _ _ (fun d => by
    show K.add (K.add (a d) (K.neg (b d))) (K.add (b d) (K.neg (c d))) = K.add (a d) (K.neg (c d))
    lib_ring) (S.badd _ _ h1 h2)

theorem bd_of_eqv {D : Type} (S : SQ K D) (u v : D → R) (h : Eqv S u v) (hv : S.Bd v) : S.Bd u :=
  S.bext _ _ (fun d => by
    show K.add (K.add (u d) (K.neg (v d))) (v d) = u d
    lib_ring) (S.badd _ _ h hv)

theorem zsub {D : Type} (S : SQ K D) (a b : D → R) (ha : S.Z a) (hb : S.Z b) :
    S.Z (fun d => K.add (a d) (K.neg (b d))) :=
  S.zadd _ _ ha (S.zneg _ hb)

theorem map_sub {D E : Type} {S : SQ K D} {T : SQ K E} (φ : Hom S T) (a b : D → R) (e : E) :
    φ.f (fun d => K.add (a d) (K.neg (b d))) e = K.add (φ.f a e) (K.neg (φ.f b e)) := by
  rw [φ.add a (fun d => K.neg (b d)) e, φ.neg b e]

theorem map_eqv {D E : Type} {S : SQ K D} {T : SQ K E} (φ : Hom S T) (a b : D → R) (h : Eqv S a b) :
    Eqv T (φ.f a) (φ.f b) :=
  T.bext _ _ (fun e => map_sub φ a b e) (φ.mb _ h)

/-- **five lemma, injectivity.** -/
theorem five_mono {A1 A2 A3 A4 B1 B2 B3 B4 : Type}
    {SA1 : SQ K A1} {SA2 : SQ K A2} {SA3 : SQ K A3} {SA4 : SQ K A4} {SB1 : SQ K B1} {SB2 : SQ K B2}
    {SB3 : SQ K B3} {SB4 : SQ K B4}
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
  have e3 : SB2.Bd (f2.f (fun d => K.add (y d) (K.neg (a1.f w d)))) :=
    SB2.bext _ _ (fun e => (map_sub f2 y (a1.f w) e).symm) e2
  have e4 : SA2.Bd (fun d => K.add (y d) (K.neg (a1.f w d))) := h2 _ (zsub SA2 _ _ hy (a1.mz _ hw)) e3
  have e5 : Eqv SA3 x (a2.f (a1.f w)) := eqv_trans SA3 _ _ _ hxy (map_eqv a2 _ _ e4)
  exact bd_of_eqv SA3 _ _ e5 (eA2.comp w hw)

/-- **five lemma, surjectivity.** -/
theorem five_epi {A2 A3 A4 A5 B2 B3 B4 B5 : Type}
    {SA2 : SQ K A2} {SA3 : SQ K A3} {SA4 : SQ K A4} {SA5 : SQ K A5} {SB2 : SQ K B2} {SB3 : SQ K B3}
    {SB4 : SQ K B4} {SB5 : SQ K B5}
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
  have e5 : SB4.Bd (b3.f (fun d => K.add (y d) (K.neg (f3.f x d)))) :=
    SB4.bext _ _ (fun e => (map_sub b3 y (f3.f x) e).symm) e4
  obtain ⟨v, hv, hyv⟩ := eB3.ker _ (zsub SB3 _ _ hy (f3.mz _ hx)) e5
  obtain ⟨t, ht, hvt⟩ := h2 v hv
  have e6 : Eqv SB3 (b2.f v) (f3.f (a2.f t)) :=
    eqv_trans SB3 _ _ _ (map_eqv b2 _ _ hvt) (eqv_symm SB3 _ _ (s2 t ht))
  refine ⟨fun d => K.add (x d) (a2.f t d), SA3.zadd _ _ hx (a2.mz _ ht), ?_⟩
  refine SB3.bext _ _ (fun e => ?_) (SB3.badd _ _ hyv e6)
  show K.add (K.add (K.add (y e) (K.neg (f3.f x e))) (K.neg (b2.f v e))) (K.add (b2.f v e) (K.neg (f3.f (a2.f t) e)))
    = K.add (y e) (K.neg (f3.f (fun d => K.add (x d) (a2.f t d)) e))
  rw [f3.add x (a2.f t) e]
  lib_ring

/-- **five lemma, isomorphism form.** -/
theorem five_iso {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Type}
    {SA1 : SQ K A1} {SA2 : SQ K A2} {SA3 : SQ K A3} {SA4 : SQ K A4} {SA5 : SQ K A5}
    {SB1 : SQ K B1} {SB2 : SQ K B2} {SB3 : SQ K B3} {SB4 : SQ K B4} {SB5 : SQ K B5}
    (a1 : Hom SA1 SA2) (a2 : Hom SA2 SA3) (a3 : Hom SA3 SA4) (a4 : Hom SA4 SA5)
    (b1 : Hom SB1 SB2) (b2 : Hom SB2 SB3) (b3 : Hom SB3 SB4) (b4 : Hom SB4 SB5)
    (f1 : Hom SA1 SB1) (f2 : Hom SA2 SB2) (f3 : Hom SA3 SB3) (f4 : Hom SA4 SB4) (f5 : Hom SA5 SB5)
    (eA2 : Exact a1 a2) (eA3 : Exact a2 a3) (eA4 : Exact a3 a4)
    (eB2 : Exact b1 b2) (eB3 : Exact b2 b3) (eB4 : Exact b3 b4)
    (s1 : Comm a1 f1 f2 b1) (s2 : Comm a2 f2 f3 b2) (s3 : Comm a3 f3 f4 b3) (s4 : Comm a4 f4 f5 b4)
    (h1 : Epi f1) (h2 : Mono f2 ∧ Epi f2) (h4 : Mono f4 ∧ Epi f4) (h5 : Mono f5) : Mono f3 ∧ Epi f3 :=
  ⟨five_mono a1 a2 a3 b1 b2 b3 f1 f2 f3 f4 eA2 eA3 eB2 s1 s2 s3 h1 h2.1 h4.1,
    five_epi a2 a3 a4 b2 b3 b4 f2 f3 f4 f5 eA4 eB3 eB4 s2 s3 s4 h2.2 h4.2 h5⟩

/-- the direct sum: functions on the disjoint union, componentwise cocycles and coboundaries. -/
def sqProd {D E : Type} (S : SQ K D) (T : SQ K E) : SQ K (Sum D E) where
  Z := fun a => S.Z (fun d => a (Sum.inl d)) ∧ T.Z (fun e => a (Sum.inr e))
  Bd := fun a => S.Bd (fun d => a (Sum.inl d)) ∧ T.Bd (fun e => a (Sum.inr e))
  zadd := fun _ _ ha hb => ⟨S.zadd _ _ ha.1 hb.1, T.zadd _ _ ha.2 hb.2⟩
  zneg := fun _ ha => ⟨S.zneg _ ha.1, T.zneg _ ha.2⟩
  badd := fun _ _ ha hb => ⟨S.badd _ _ ha.1 hb.1, T.badd _ _ ha.2 hb.2⟩
  bneg := fun _ ha => ⟨S.bneg _ ha.1, T.bneg _ ha.2⟩
  bext := fun _ _ h ha => ⟨S.bext _ _ (fun d => h (Sum.inl d)) ha.1, T.bext _ _ (fun e => h (Sum.inr e)) ha.2⟩

/-- a function on D ⊕ E from its two parts. -/
def sumF {D E : Type} (u : D → R) (v : E → R) : Sum D E → R
  | Sum.inl d => u d
  | Sum.inr e => v e

/-- the direct sum of two maps. -/
def homProd {D E D' E' : Type} {S : SQ K D} {T : SQ K E} {S' : SQ K D'} {T' : SQ K E'} (f : Hom S S') (g : Hom T T') :
    Hom (sqProd S T) (sqProd S' T') where
  f := fun a => sumF (f.f (fun d => a (Sum.inl d))) (g.f (fun e => a (Sum.inr e)))
  add := fun a b x => by
    cases x with
    | inl d => exact f.add (fun d => a (Sum.inl d)) (fun d => b (Sum.inl d)) d
    | inr e => exact g.add (fun e => a (Sum.inr e)) (fun e => b (Sum.inr e)) e
  neg := fun a x => by
    cases x with
    | inl d => exact f.neg (fun d => a (Sum.inl d)) d
    | inr e => exact g.neg (fun e => a (Sum.inr e)) e
  mz := fun _ ha => ⟨f.mz _ ha.1, g.mz _ ha.2⟩
  mb := fun _ ha => ⟨f.mb _ ha.1, g.mb _ ha.2⟩

/-- **a direct sum of maps injective on classes is injective on classes.** -/
theorem mono_prod {D E D' E' : Type} {S : SQ K D} {T : SQ K E} {S' : SQ K D'} {T' : SQ K E'} (f : Hom S S')
    (g : Hom T T') (hf : Mono f) (hg : Mono g) : Mono (homProd f g) :=
  fun _ hx hfx => ⟨hf _ hx.1 hfx.1, hg _ hx.2 hfx.2⟩

/-- **a direct sum of maps surjective on classes is surjective on classes.** -/
theorem epi_prod {D E D' E' : Type} {S : SQ K D} {T : SQ K E} {S' : SQ K D'} {T' : SQ K E'} (f : Hom S S')
    (g : Hom T T') (hf : Epi f) (hg : Epi g) : Epi (homProd f g) := by
  intro y hy
  obtain ⟨a, ha, hya⟩ := hf (fun d => y (Sum.inl d)) hy.1
  obtain ⟨b, hb, hyb⟩ := hg (fun e => y (Sum.inr e)) hy.2
  exact ⟨sumF a b, ⟨ha, hb⟩, ⟨hya, hyb⟩⟩

end

end FiveLemF

#print axioms FiveLemF.SQ
#print axioms FiveLemF.Hom
#print axioms FiveLemF.Eqv
#print axioms FiveLemF.Exact
#print axioms FiveLemF.Comm
#print axioms FiveLemF.Mono
#print axioms FiveLemF.Epi
#print axioms FiveLemF.eqv_symm
#print axioms FiveLemF.eqv_trans
#print axioms FiveLemF.bd_of_eqv
#print axioms FiveLemF.zsub
#print axioms FiveLemF.map_sub
#print axioms FiveLemF.map_eqv
#print axioms FiveLemF.five_mono
#print axioms FiveLemF.five_epi
#print axioms FiveLemF.five_iso
#print axioms FiveLemF.sqProd
#print axioms FiveLemF.sumF
#print axioms FiveLemF.homProd
#print axioms FiveLemF.mono_prod
#print axioms FiveLemF.epi_prod
