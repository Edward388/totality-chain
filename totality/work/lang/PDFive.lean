/-
  lang/PDFive — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the duality maps of the two
  Mayer–Vietoris sequences assembled as a ladder for the five lemma (lang/FiveLem, cocycles modulo coboundaries).
  The middle term H(A) ⊕ H(B) is the product object (prodK, sqProd) and the map on it is the product of the
  duality maps of A and B (homProd); a product of isomorphisms on classes is one (mono_prod, epi_prod). Then
      f1, f2, f4, f5 isomorphisms on classes  ⇒  f3 isomorphism                                 (five_iso)
  and for the Mayer–Vietoris ladder
      H(A∩B) → H(A) ⊕ H(B) → H(A∪B) → H(A∩B)[+1] → H(A)[+1] ⊕ H(B)[+1]
  duality for A ∩ B (two degrees), A and B (two degrees) gives duality for A ∪ B                (pd_mv)
  once the squares commute up to coboundaries (lang/MVCap, lang/MVCapConn) and the rows are exact (lang/MVExact,
  lang/MVKer, lang/MVUnion): this is the induction step on the number of simplices.
    prodK, sqProd, homProd, mono_prod, epi_prod, five_iso, pd_mv
  Lean 4 core plus lang/FiveLem; proofs by hand, no axioms.
-/
import lang.FiveLem

namespace PDFive

open DetChain LibRing FiveLem

/-- the product of two commutative rings (componentwise operations). -/
def prodK {A B : Type} (K : CRing A) (L : CRing B) : CRing (A × B) where
  add := fun x y => (K.add x.1 y.1, L.add x.2 y.2)
  mul := fun x y => (K.mul x.1 y.1, L.mul x.2 y.2)
  neg := fun x => (K.neg x.1, L.neg x.2)
  zero := (K.zero, L.zero)
  one := (K.one, L.one)
  add_assoc := fun x y z => by
    show (K.add (K.add x.1 y.1) z.1, L.add (L.add x.2 y.2) z.2) = (K.add x.1 (K.add y.1 z.1), L.add x.2 (L.add y.2 z.2))
    rw [K.add_assoc, L.add_assoc]
  add_comm := fun x y => by
    show (K.add x.1 y.1, L.add x.2 y.2) = (K.add y.1 x.1, L.add y.2 x.2)
    rw [K.add_comm, L.add_comm]
  zero_add := fun x => by
    show (K.add K.zero x.1, L.add L.zero x.2) = x
    rw [K.zero_add, L.zero_add]
  add_neg := fun x => by
    show (K.add x.1 (K.neg x.1), L.add x.2 (L.neg x.2)) = (K.zero, L.zero)
    rw [K.add_neg, L.add_neg]
  mul_assoc := fun x y z => by
    show (K.mul (K.mul x.1 y.1) z.1, L.mul (L.mul x.2 y.2) z.2) = (K.mul x.1 (K.mul y.1 z.1), L.mul x.2 (L.mul y.2 z.2))
    rw [K.mul_assoc, L.mul_assoc]
  mul_comm := fun x y => by
    show (K.mul x.1 y.1, L.mul x.2 y.2) = (K.mul y.1 x.1, L.mul y.2 x.2)
    rw [K.mul_comm, L.mul_comm]
  one_mul := fun x => by
    show (K.mul K.one x.1, L.mul L.one x.2) = x
    rw [K.one_mul, L.one_mul]
  distrib := fun x y z => by
    show (K.mul x.1 (K.add y.1 z.1), L.mul x.2 (L.add y.2 z.2))
      = (K.add (K.mul x.1 y.1) (K.mul x.1 z.1), L.add (L.mul x.2 y.2) (L.mul x.2 z.2))
    rw [K.distrib, L.distrib]

/-- cocycles and coboundaries of a direct sum: componentwise. -/
def sqProd {A B : Type} {K : CRing A} {L : CRing B} (S : SQ K) (T : SQ L) : SQ (prodK K L) where
  Z := fun x => S.Z x.1 ∧ T.Z x.2
  Bd := fun x => S.Bd x.1 ∧ T.Bd x.2
  zadd := fun _ _ ha hb => ⟨S.zadd _ _ ha.1 hb.1, T.zadd _ _ ha.2 hb.2⟩
  zneg := fun _ ha => ⟨S.zneg _ ha.1, T.zneg _ ha.2⟩
  badd := fun _ _ ha hb => ⟨S.badd _ _ ha.1 hb.1, T.badd _ _ ha.2 hb.2⟩
  bneg := fun _ ha => ⟨S.bneg _ ha.1, T.bneg _ ha.2⟩

section
variable {A B A' B' : Type} {K : CRing A} {L : CRing B} {K' : CRing A'} {L' : CRing B'}
  {S : SQ K} {T : SQ L} {S' : SQ K'} {T' : SQ L'}

/-- the direct sum of two maps. -/
def homProd (f : Hom S S') (g : Hom T T') : Hom (sqProd S T) (sqProd S' T') where
  f := fun x => (f.f x.1, g.f x.2)
  add := fun a b => by
    show (f.f (K.add a.1 b.1), g.f (L.add a.2 b.2)) = (K'.add (f.f a.1) (f.f b.1), L'.add (g.f a.2) (g.f b.2))
    rw [f.add, g.add]
  neg := fun a => by
    show (f.f (K.neg a.1), g.f (L.neg a.2)) = (K'.neg (f.f a.1), L'.neg (g.f a.2))
    rw [f.neg, g.neg]
  mz := fun _ ha => ⟨f.mz _ ha.1, g.mz _ ha.2⟩
  mb := fun _ ha => ⟨f.mb _ ha.1, g.mb _ ha.2⟩

/-- **a direct sum of maps injective on classes is injective on classes.** -/
theorem mono_prod (f : Hom S S') (g : Hom T T') (hf : Mono f) (hg : Mono g) : Mono (homProd f g) :=
  fun _ hx hfx => ⟨hf _ hx.1 hfx.1, hg _ hx.2 hfx.2⟩

/-- **a direct sum of maps surjective on classes is surjective on classes.** -/
theorem epi_prod (f : Hom S S') (g : Hom T T') (hf : Epi f) (hg : Epi g) : Epi (homProd f g) := by
  intro y hy
  obtain ⟨a, ha, hya⟩ := hf y.1 hy.1
  obtain ⟨b, hb, hyb⟩ := hg y.2 hy.2
  exact ⟨(a, b), ⟨ha, hb⟩, ⟨hya, hyb⟩⟩

end

/-- **five lemma, isomorphism form.** -/
theorem five_iso {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Type} {KA1 : CRing A1} {KA2 : CRing A2} {KA3 : CRing A3}
    {KA4 : CRing A4} {KA5 : CRing A5} {KB1 : CRing B1} {KB2 : CRing B2} {KB3 : CRing B3} {KB4 : CRing B4}
    {KB5 : CRing B5}
    {SA1 : SQ KA1} {SA2 : SQ KA2} {SA3 : SQ KA3} {SA4 : SQ KA4} {SA5 : SQ KA5}
    {SB1 : SQ KB1} {SB2 : SQ KB2} {SB3 : SQ KB3} {SB4 : SQ KB4} {SB5 : SQ KB5}
    (a1 : Hom SA1 SA2) (a2 : Hom SA2 SA3) (a3 : Hom SA3 SA4) (a4 : Hom SA4 SA5)
    (b1 : Hom SB1 SB2) (b2 : Hom SB2 SB3) (b3 : Hom SB3 SB4) (b4 : Hom SB4 SB5)
    (f1 : Hom SA1 SB1) (f2 : Hom SA2 SB2) (f3 : Hom SA3 SB3) (f4 : Hom SA4 SB4) (f5 : Hom SA5 SB5)
    (eA2 : Exact a1 a2) (eA3 : Exact a2 a3) (eA4 : Exact a3 a4)
    (eB2 : Exact b1 b2) (eB3 : Exact b2 b3) (eB4 : Exact b3 b4)
    (s1 : Comm a1 f1 f2 b1) (s2 : Comm a2 f2 f3 b2) (s3 : Comm a3 f3 f4 b3) (s4 : Comm a4 f4 f5 b4)
    (h1 : Epi f1) (h2 : Mono f2 ∧ Epi f2) (h4 : Mono f4 ∧ Epi f4) (h5 : Mono f5) : Mono f3 ∧ Epi f3 :=
  ⟨five_mono a1 a2 a3 b1 b2 b3 f1 f2 f3 f4 eA2 eA3 eB2 s1 s2 s3 h1 h2.1 h4.1,
    five_epi a2 a3 a4 b2 b3 b4 f2 f3 f4 f5 eA4 eB3 eB4 s2 s3 s4 h2.2 h4.2 h5⟩

/-- **the Mayer–Vietoris step of Poincaré duality**: duality on A ∩ B, A, B (in the two degrees of the ladder)
gives duality on A ∪ B. -/
theorem pd_mv {C0 A0 B0 U0 C1 A1 B1 : Type} {KC0 : CRing C0} {KA0 : CRing A0} {KB0 : CRing B0} {KU0 : CRing U0}
    {KC1 : CRing C1} {KA1 : CRing A1} {KB1 : CRing B1}
    {DC0 : Type} {DA0 : Type} {DB0 : Type} {DU0 : Type} {DC1 : Type} {DA1 : Type} {DB1 : Type}
    {LC0 : CRing DC0} {LA0 : CRing DA0} {LB0 : CRing DB0} {LU0 : CRing DU0} {LC1 : CRing DC1} {LA1 : CRing DA1}
    {LB1 : CRing DB1}
    {SC0 : SQ KC0} {SA0 : SQ KA0} {SB0 : SQ KB0} {SU0 : SQ KU0} {SC1 : SQ KC1} {SA1 : SQ KA1} {SB1 : SQ KB1}
    {TC0 : SQ LC0} {TA0 : SQ LA0} {TB0 : SQ LB0} {TU0 : SQ LU0} {TC1 : SQ LC1} {TA1 : SQ LA1} {TB1 : SQ LB1}
    (a1 : Hom SC0 (sqProd SA0 SB0)) (a2 : Hom (sqProd SA0 SB0) SU0) (a3 : Hom SU0 SC1) (a4 : Hom SC1 (sqProd SA1 SB1))
    (b1 : Hom TC0 (sqProd TA0 TB0)) (b2 : Hom (sqProd TA0 TB0) TU0) (b3 : Hom TU0 TC1) (b4 : Hom TC1 (sqProd TA1 TB1))
    (dC0 : Hom SC0 TC0) (dA0 : Hom SA0 TA0) (dB0 : Hom SB0 TB0) (dU0 : Hom SU0 TU0) (dC1 : Hom SC1 TC1)
    (dA1 : Hom SA1 TA1) (dB1 : Hom SB1 TB1)
    (eA2 : Exact a1 a2) (eA3 : Exact a2 a3) (eA4 : Exact a3 a4)
    (eB2 : Exact b1 b2) (eB3 : Exact b2 b3) (eB4 : Exact b3 b4)
    (s1 : Comm a1 dC0 (homProd dA0 dB0) b1) (s2 : Comm a2 (homProd dA0 dB0) dU0 b2) (s3 : Comm a3 dU0 dC1 b3)
    (s4 : Comm a4 dC1 (homProd dA1 dB1) b4)
    (hC0 : Epi dC0) (hA0 : Mono dA0 ∧ Epi dA0) (hB0 : Mono dB0 ∧ Epi dB0) (hC1 : Mono dC1 ∧ Epi dC1)
    (hA1 : Mono dA1) (hB1 : Mono dB1) : Mono dU0 ∧ Epi dU0 :=
  five_iso a1 a2 a3 a4 b1 b2 b3 b4 dC0 (homProd dA0 dB0) dU0 dC1 (homProd dA1 dB1) eA2 eA3 eA4 eB2 eB3 eB4
    s1 s2 s3 s4 hC0 ⟨mono_prod dA0 dB0 hA0.1 hB0.1, epi_prod dA0 dB0 hA0.2 hB0.2⟩ hC1 (mono_prod dA1 dB1 hA1 hB1)

end PDFive

#print axioms PDFive.prodK
#print axioms PDFive.sqProd
#print axioms PDFive.homProd
#print axioms PDFive.mono_prod
#print axioms PDFive.epi_prod
#print axioms PDFive.five_iso
#print axioms PDFive.pd_mv
