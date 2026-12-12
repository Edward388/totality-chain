/-
  T209 (Lawvere–Mitchell), direction A, part 2. found/EtZ2 — finite limits
  in the category of sets of a model of ZF:
  * a terminal object (a singleton): every set has exactly one function to
    it (up to coextension);
  * products: A × B with its projections, pairing and uniqueness;
  * equalizers: {a ∈ A | f(a) = g(a)} with its inclusion, the lift and its
    uniqueness.
  Composites are stated relationally (h ; f relates c to b when some a has
  h(c) = a and f(a) = b).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.EtZ1

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

/-- a function into a singleton -/
theorem terminal : ∃ T, (∃ e, ∀ s, In M s T ↔ Ceq M.R s e) ∧ ∀ A, (∃ f, IsFn M A T f) ∧
    ∀ f g, IsFn M A T f → IsFn M A T g → Ceq M.R f g :=
  match sing_exists M M.d0 with
  | ⟨T, hT⟩ => ⟨T, ⟨M.d0, hT⟩, fun A =>
    ⟨match prod_ex M A T with
      | ⟨P, hP⟩ => ⟨P, fun p hp => (hP p).1 hp, fun a ha => match op_exists M a M.d0 with
          | ⟨p, hop⟩ => ⟨M.d0, p, (hP p).2 ⟨a, M.d0, ha, (hT M.d0).2 (ceq_refl M.R _), hop⟩, hop⟩,
        fun _ b b' h1 h2 => match h1, h2 with
          | ⟨p, hp, hop⟩, ⟨q, hq, hoq⟩ => match (hP p).1 hp, (hP q).1 hq with
            | ⟨_, b1, _, hb1, hop1⟩, ⟨_, b2, _, hb2, hop2⟩ =>
              have e1 : Ceq M.R b M.d0 := ceq_trans M.R (ceq_symm M.R (op_inj' M hop1 hop).2) ((hT b1).1 hb1)
              have e2 : Ceq M.R b' M.d0 := ceq_trans M.R (ceq_symm M.R (op_inj' M hop2 hoq).2) ((hT b2).1 hb2)
              ceq_trans M.R e1 (ceq_symm M.R e2)⟩,
     fun f g hf hg => fn_ext M hf hg (fun a b =>
       ⟨fun h => match hg.2.1 a (ing_dom M hf h).1 with
          | ⟨b', h'⟩ => ing_resp M (ceq_refl M.R g) (ceq_refl M.R a)
              (ceq_trans M.R ((hT b').1 (ing_dom M hg h').2) (ceq_symm M.R ((hT b).1 (ing_dom M hf h).2))) h',
        fun h => match hf.2.1 a (ing_dom M hg h).1 with
          | ⟨b', h'⟩ => ing_resp M (ceq_refl M.R f) (ceq_refl M.R a)
              (ceq_trans M.R ((hT b').1 (ing_dom M hf h').2) (ceq_symm M.R ((hT b).1 (ing_dom M hg h).2))) h'⟩)⟩⟩

/-! ## products -/

/-- the relational composite h ; f -/
def RC (h f c b : M.D) : Prop := ∃ a, InG M h c a ∧ InG M f a b

/-- the first projection of A × B -/
theorem proj1_ex {A B P : M.D} (hP : ∀ p, In M p P ↔ ∃ a b, In M a A ∧ In M b B ∧ OPs M.R p a b) :
    ∃ q, IsFn M P A q ∧ ∀ p x, InG M q p x ↔ In M p P ∧ ∃ a b, OPs M.R p a b ∧ Ceq M.R a x := by
  let Q : (Nat → M.D) → Prop := fun u => ∃ p a b, OPs M.R (u 0) p a ∧ OPs M.R p a b
  have hQ : Def M Q := def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_ex M (def_and M (def_op M 3 2 1) (def_op M 2 1 0)))))
  match prod_ex M P A with
  | ⟨PA, hPA⟩ => match sep M hQ (fun _ => M.d0) PA with
    | ⟨q, hq⟩ =>
      have ingQ : ∀ p x, InG M q p x ↔ In M p P ∧ ∃ a b, OPs M.R p a b ∧ Ceq M.R a x := fun p x =>
        ⟨fun ⟨r, hr, hop⟩ => match ((hq r).1 hr).2, (hPA r).1 ((hq r).1 hr).1 with
          | ⟨p0, a0, b0, hr0, hp0⟩, ⟨p1, _, hp1, _, hr1⟩ =>
            have e := op_inj' M hr0 hop
            have e1 := op_inj' M hr1 hop
            ⟨mem_ceq_l M e1.1 hp1, a0, b0, op_resp M hp0 e.1 (ceq_refl M.R a0) (ceq_refl M.R b0), e.2⟩,
         fun ⟨hp, a, b, hab, e⟩ => match (hP p).1 hp, op_exists M p x with
          | ⟨a1, b1, ha1, _, h1⟩, ⟨r, hr⟩ =>
            have e1 := op_inj' M h1 hab
            have hx : In M x A := mem_ceq_l M (ceq_trans M.R e1.1 e) ha1
            ⟨r, (hq r).2 ⟨(hPA r).2 ⟨p, x, hp, hx, hr⟩, p, x, b, hr, op_resp M hab (ceq_refl M.R p) e (ceq_refl M.R b)⟩, hr⟩⟩
      refine ⟨q, ⟨fun r hr => (hPA r).1 ((hq r).1 hr).1, fun p hp => match (hP p).1 hp with
        | ⟨a, b, _, _, hab⟩ => ⟨a, (ingQ p a).2 ⟨hp, a, b, hab, ceq_refl M.R a⟩⟩,
        fun p x x' h1 h2 => match (ingQ p x).1 h1, (ingQ p x').1 h2 with
          | ⟨_, a, b, hab, e⟩, ⟨_, a', b', hab', e'⟩ =>
            ceq_trans M.R (ceq_symm M.R e) (ceq_trans M.R (op_inj' M hab hab').1 e')⟩, ingQ⟩

/-- the second projection of A × B -/
theorem proj2_ex {A B P : M.D} (hP : ∀ p, In M p P ↔ ∃ a b, In M a A ∧ In M b B ∧ OPs M.R p a b) :
    ∃ q, IsFn M P B q ∧ ∀ p y, InG M q p y ↔ In M p P ∧ ∃ a b, OPs M.R p a b ∧ Ceq M.R b y := by
  let Q : (Nat → M.D) → Prop := fun u => ∃ p a b, OPs M.R (u 0) p b ∧ OPs M.R p a b
  have hQ : Def M Q := def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_ex M (def_and M (def_op M 3 2 0) (def_op M 2 1 0)))))
  match prod_ex M P B with
  | ⟨PB, hPB⟩ => match sep M hQ (fun _ => M.d0) PB with
    | ⟨q, hq⟩ =>
      have ingQ : ∀ p y, InG M q p y ↔ In M p P ∧ ∃ a b, OPs M.R p a b ∧ Ceq M.R b y := fun p y =>
        ⟨fun ⟨r, hr, hop⟩ => match ((hq r).1 hr).2, (hPB r).1 ((hq r).1 hr).1 with
          | ⟨p0, a0, b0, hr0, hp0⟩, ⟨p1, _, hp1, _, hr1⟩ =>
            have e := op_inj' M hr0 hop
            have e1 := op_inj' M hr1 hop
            ⟨mem_ceq_l M e1.1 hp1, a0, b0, op_resp M hp0 e.1 (ceq_refl M.R a0) (ceq_refl M.R b0), e.2⟩,
         fun ⟨hp, a, b, hab, e⟩ => match (hP p).1 hp, op_exists M p y with
          | ⟨a1, b1, _, hb1, h1⟩, ⟨r, hr⟩ =>
            have e1 := op_inj' M h1 hab
            have hy : In M y B := mem_ceq_l M (ceq_trans M.R e1.2 e) hb1
            ⟨r, (hq r).2 ⟨(hPB r).2 ⟨p, y, hp, hy, hr⟩, p, a, y, hr, op_resp M hab (ceq_refl M.R p) (ceq_refl M.R a) e⟩, hr⟩⟩
      refine ⟨q, ⟨fun r hr => (hPB r).1 ((hq r).1 hr).1, fun p hp => match (hP p).1 hp with
        | ⟨a, b, _, _, hab⟩ => ⟨b, (ingQ p b).2 ⟨hp, a, b, hab, ceq_refl M.R b⟩⟩,
        fun p y y' h1 h2 => match (ingQ p y).1 h1, (ingQ p y').1 h2 with
          | ⟨_, a, b, hab, e⟩, ⟨_, a', b', hab', e'⟩ =>
            ceq_trans M.R (ceq_symm M.R e) (ceq_trans M.R (op_inj' M hab hab').2 e')⟩, ingQ⟩

/-- the pairing of two functions into A × B -/
theorem pair_ex {A B P C f g : M.D} (hP : ∀ p, In M p P ↔ ∃ a b, In M a A ∧ In M b B ∧ OPs M.R p a b)
    (hf : IsFn M C A f) (hg : IsFn M C B g) :
    ∃ h, IsFn M C P h ∧ ∀ c p, InG M h c p ↔ In M c C ∧ ∃ a b, OPs M.R p a b ∧ InG M f c a ∧ InG M g c b := by
  let Q : (Nat → M.D) → Prop := fun u => ∃ c p a b, OPs M.R (u 0) c p ∧ OPs M.R p a b ∧ InG M (u 1) c a ∧ InG M (u 2) c b
  have hQ : Def M Q := def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_ex M (def_ex M (def_and M (def_op M 4 3 2)
    (def_and M (def_op M 2 1 0) (def_and M (def_InG M 5 3 1) (def_InG M 6 3 0))))))))
  match prod_ex M C P with
  | ⟨CP, hCP⟩ => match sep M hQ (fun n => match n with | 0 => f | _ => g) CP with
    | ⟨h, hh⟩ =>
      have ingH : ∀ c p, InG M h c p ↔ In M c C ∧ ∃ a b, OPs M.R p a b ∧ InG M f c a ∧ InG M g c b := fun c p =>
        ⟨fun ⟨r, hr, hop⟩ => match ((hh r).1 hr).2, (hCP r).1 ((hh r).1 hr).1 with
          | ⟨c0, p0, a, b, hr0, hp0, fa, gb⟩, ⟨c1, _, hc1, _, hr1⟩ =>
            have e := op_inj' M hr0 hop
            have e1 := op_inj' M hr1 hop
            ⟨mem_ceq_l M e1.1 hc1, a, b, op_resp M hp0 e.2 (ceq_refl M.R a) (ceq_refl M.R b),
              ing_resp M (ceq_refl M.R f) e.1 (ceq_refl M.R a) fa, ing_resp M (ceq_refl M.R g) e.1 (ceq_refl M.R b) gb⟩,
         fun ⟨hc, a, b, hab, fa, gb⟩ => match op_exists M c p with
          | ⟨r, hr⟩ => ⟨r, (hh r).2 ⟨(hCP r).2 ⟨c, p, hc, (hP p).2 ⟨a, b, (ing_dom M hf fa).2, (ing_dom M hg gb).2, hab⟩, hr⟩,
              c, p, a, b, hr, hab, fa, gb⟩, hr⟩⟩
      refine ⟨h, ⟨fun r hr => (hCP r).1 ((hh r).1 hr).1, fun c hc => ?_, fun c p p' h1 h2 => ?_⟩, ingH⟩
      · match hf.2.1 c hc, hg.2.1 c hc with
        | ⟨a, fa⟩, ⟨b, gb⟩ => match op_exists M a b with
          | ⟨p, hop⟩ => exact ⟨p, (ingH c p).2 ⟨hc, a, b, hop, fa, gb⟩⟩
      · match (ingH c p).1 h1, (ingH c p').1 h2 with
        | ⟨_, a, b, hab, fa, gb⟩, ⟨_, a', b', hab', fa', gb'⟩ =>
          exact op_uniq M hab (op_resp M hab' (ceq_refl M.R p') (ceq_symm M.R (hf.2.2 c a a' fa fa'))
            (ceq_symm M.R (hg.2.2 c b b' gb gb')))

/-- products: projections, pairing, uniqueness -/
theorem products (A B : M.D) : ∃ P p1 p2, IsFn M P A p1 ∧ IsFn M P B p2 ∧
    ∀ C f g, IsFn M C A f → IsFn M C B g →
      ∃ h, IsFn M C P h ∧ (∀ c a, RC M h p1 c a ↔ InG M f c a) ∧ (∀ c b, RC M h p2 c b ↔ InG M g c b) ∧
      ∀ h', IsFn M C P h' → (∀ c a, RC M h' p1 c a ↔ InG M f c a) → (∀ c b, RC M h' p2 c b ↔ InG M g c b) → Ceq M.R h' h :=
  match prod_ex M A B with
  | ⟨P, hP⟩ => match proj1_ex M hP, proj2_ex M hP with
    | ⟨p1, f1, i1⟩, ⟨p2, f2, i2⟩ => ⟨P, p1, p2, f1, f2, fun C f g hf hg => match pair_ex M hP hf hg with
      | ⟨h, hh, ih⟩ =>
        have r1h : ∀ c a, RC M h p1 c a ↔ InG M f c a := fun c a =>
          ⟨fun ⟨p, hcp, hpa⟩ => match (ih c p).1 hcp, (i1 p a).1 hpa with
            | ⟨_, _, _, hab0, fa0, _⟩, ⟨_, _, _, hab1, e1⟩ =>
              ing_resp M (ceq_refl M.R f) (ceq_refl M.R c) (ceq_trans M.R (op_inj' M hab0 hab1).1 e1) fa0,
           fun fa => match hg.2.1 c (ing_dom M hf fa).1 with
            | ⟨b, gb⟩ => match op_exists M a b with
              | ⟨p, hop⟩ => ⟨p, (ih c p).2 ⟨(ing_dom M hf fa).1, a, b, hop, fa, gb⟩,
                  (i1 p a).2 ⟨(hP p).2 ⟨a, b, (ing_dom M hf fa).2, (ing_dom M hg gb).2, hop⟩, a, b, hop, ceq_refl M.R a⟩⟩⟩
        have r2h : ∀ c b, RC M h p2 c b ↔ InG M g c b := fun c b =>
          ⟨fun ⟨p, hcp, hpb⟩ => match (ih c p).1 hcp, (i2 p b).1 hpb with
            | ⟨_, _, _, hab0, _, gb0⟩, ⟨_, _, _, hab1, e1⟩ =>
              ing_resp M (ceq_refl M.R g) (ceq_refl M.R c) (ceq_trans M.R (op_inj' M hab0 hab1).2 e1) gb0,
           fun gb => match hf.2.1 c (ing_dom M hg gb).1 with
            | ⟨a, fa⟩ => match op_exists M a b with
              | ⟨p, hop⟩ => ⟨p, (ih c p).2 ⟨(ing_dom M hg gb).1, a, b, hop, fa, gb⟩,
                  (i2 p b).2 ⟨(hP p).2 ⟨a, b, (ing_dom M hf fa).2, (ing_dom M hg gb).2, hop⟩, a, b, hop, ceq_refl M.R b⟩⟩⟩
        have char : ∀ h', IsFn M C P h' → (∀ c a, RC M h' p1 c a ↔ InG M f c a) → (∀ c b, RC M h' p2 c b ↔ InG M g c b) →
            ∀ c p, InG M h' c p ↔ InG M h c p := fun h' hh' r1 r2 c p =>
          ⟨fun hcp => match (hP p).1 (ing_dom M hh' hcp).2 with
            | ⟨a, b, _, _, hab⟩ =>
              have fa := (r1 c a).1 ⟨p, hcp, (i1 p a).2 ⟨(ing_dom M hh' hcp).2, a, b, hab, ceq_refl M.R a⟩⟩
              have gb := (r2 c b).1 ⟨p, hcp, (i2 p b).2 ⟨(ing_dom M hh' hcp).2, a, b, hab, ceq_refl M.R b⟩⟩
              (ih c p).2 ⟨(ing_dom M hh' hcp).1, a, b, hab, fa, gb⟩,
           fun hcp => match (ih c p).1 hcp with
            | ⟨hc, a, b, hab, fa, gb⟩ => match hh'.2.1 c hc with
              | ⟨p', hp'⟩ => match (hP p').1 (ing_dom M hh' hp').2 with
                | ⟨a', b', _, _, hab'⟩ =>
                  have fa' := (r1 c a').1 ⟨p', hp', (i1 p' a').2 ⟨(ing_dom M hh' hp').2, a', b', hab', ceq_refl M.R a'⟩⟩
                  have gb' := (r2 c b').1 ⟨p', hp', (i2 p' b').2 ⟨(ing_dom M hh' hp').2, a', b', hab', ceq_refl M.R b'⟩⟩
                  have ep : Ceq M.R p' p := op_uniq M hab' (op_resp M hab (ceq_refl M.R p)
                    (hf.2.2 c a a' fa fa') (hg.2.2 c b b' gb gb'))
                  ing_resp M (ceq_refl M.R h') (ceq_refl M.R c) ep hp'⟩
        ⟨h, hh, r1h, r2h, fun h' hh' r1 r2 => fn_ext M hh' hh (char h' hh' r1 r2)⟩⟩

end IZ

end Found

#print axioms Found.IZ.terminal
#print axioms Found.IZ.proj1_ex
#print axioms Found.IZ.proj2_ex
#print axioms Found.IZ.pair_ex
#print axioms Found.IZ.products
