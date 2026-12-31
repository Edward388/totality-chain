/-
  T209 (Lawvere–Mitchell), direction A, part 1. found/EtZ1 — the category of
  sets inside an arbitrary model of ZF:
  * the cartesian product A × B of two sets exists (slices by replacement,
    then union);
  * arrows A → B are set-functions f ⊆ A × B (total, single-valued);
  * composites exist (separation in A × C) and are unique up to
    coextension; identities; unit and associativity laws (up to
    coextension).
  Arrows are compared by coextension: the first-order (relational) form of
  ETCS.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ11

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

/-! ## the product of two sets -/

theorem slice_ex (a B : M.D) : ∃ s, ∀ p, In M p s ↔ ∃ b, In M b B ∧ OPs M.R p a b :=
  match repl M (Θ := fun u => OPs M.R (u 1) (u 2) (u 0)) (def_op M 1 2 0) (fun _ => a) B
      (fun _ _ _ _ h1 h2 => op_uniq M h1 h2) with
  | ⟨w, hw⟩ => ⟨w, fun p => hw p⟩

theorem prod_ex (A B : M.D) : ∃ P, ∀ p, In M p P ↔ ∃ a b, In M a A ∧ In M b B ∧ OPs M.R p a b := by
  let W : (Nat → M.D) → Prop := fun u => ∀ p, In M p (u 1) ↔ ∃ b, In M b (u 2) ∧ OPs M.R p (u 0) b
  have hW : Def M W := def_congr M (fun _ => Iff.rfl) (def_all M (def_iff M (def_mem M 0 2)
    (def_ex M (def_and M (def_mem M 0 4) (def_op M 1 2 0)))))
  match repl M hW (fun _ => B) A (fun _ _ z z' h1 h2 p => (h1 p).trans (h2 p).symm) with
  | ⟨F, hF⟩ => match union_ex M F with
    | ⟨P, hP⟩ => exact ⟨P, fun p => ⟨fun h => match (hP p).1 h with
        | ⟨z, hz, hpz⟩ => match (hF z).1 hz with
          | ⟨a, ha, hw⟩ => match (hw p).1 hpz with
            | ⟨b, hb, hop⟩ => ⟨a, b, ha, hb, hop⟩,
      fun ⟨a, b, ha, hb, hop⟩ => match slice_ex M a B with
        | ⟨s, hs⟩ => (hP p).2 ⟨s, (hF s).2 ⟨a, ha, hs⟩, (hs p).2 ⟨b, hb, hop⟩⟩⟩⟩

/-! ## set-functions -/

/-- f is a function from A to B -/
def IsFn (A B f : M.D) : Prop :=
  (∀ p, In M p f → ∃ a b, In M a A ∧ In M b B ∧ OPs M.R p a b) ∧
  (∀ a, In M a A → ∃ b, InG M f a b) ∧
  (∀ a b b', InG M f a b → InG M f a b' → Ceq M.R b b')

theorem ing_resp {f f' a a' b b' : M.D} (ef : Ceq M.R f f') (ea : Ceq M.R a a') (eb : Ceq M.R b b') (h : InG M f a b) : InG M f' a' b' :=
  match h with
  | ⟨p, hp, hop⟩ => ⟨p, mem_ceq_r M ef hp, op_resp M hop (ceq_refl M.R p) ea eb⟩

/-- the components of a pair in a function lie in its domain and codomain -/
theorem ing_dom {A B f a b : M.D} (hf : IsFn M A B f) (h : InG M f a b) : In M a A ∧ In M b B :=
  match h with
  | ⟨p, hp, hop⟩ => match hf.1 p hp with
    | ⟨_, _, ha', hb', hop'⟩ =>
      have e := op_inj' M hop' hop
      ⟨mem_ceq_l M e.1 ha', mem_ceq_l M e.2 hb'⟩

/-- composite: h relates a to c when f, g relate a to some b and b to c -/
def IsComp (f g h : M.D) : Prop := ∀ a c, InG M h a c ↔ ∃ b, InG M f a b ∧ InG M g b c

theorem comp_ex {A B C f g : M.D} (hf : IsFn M A B f) (hg : IsFn M B C g) : ∃ h, IsFn M A C h ∧ IsComp M f g h := by
  let P : (Nat → M.D) → Prop := fun u => ∃ a c, OPs M.R (u 0) a c ∧ ∃ b, InG M (u 1) a b ∧ InG M (u 2) b c
  have hP : Def M P := def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_op M 2 1 0)
    (def_ex M (def_and M (def_InG M 4 2 0) (def_InG M 5 0 1))))))
  match prod_ex M A C with
  | ⟨AC, hAC⟩ => match sep M hP (fun n => match n with | 0 => f | _ => g) AC with
    | ⟨h, hh⟩ =>
      have ingH : ∀ a c, InG M h a c ↔ ∃ b, InG M f a b ∧ InG M g b c := fun a c =>
        ⟨fun ⟨p, hp, hop⟩ => match ((hh p).1 hp).2 with
          | ⟨a', c', hop', b, h1, h2⟩ =>
            have e := op_inj' M hop' hop
            ⟨b, ing_resp M (ceq_refl M.R f) e.1 (ceq_refl M.R b) h1, ing_resp M (ceq_refl M.R g) (ceq_refl M.R b) e.2 h2⟩,
         fun ⟨b, h1, h2⟩ => match op_exists M a c with
          | ⟨p, hop⟩ => ⟨p, (hh p).2 ⟨(hAC p).2 ⟨a, c, (ing_dom M hf h1).1, (ing_dom M hg h2).2, hop⟩, a, c, hop, b, h1, h2⟩, hop⟩⟩
      refine ⟨h, ⟨fun p hp => ?_, fun a ha => ?_, fun a c c' h1 h2 => ?_⟩, ingH⟩
      · match (hAC p).1 ((hh p).1 hp).1 with
        | ⟨a, c, ha, hc, hop⟩ => exact ⟨a, c, ha, hc, hop⟩
      · match hf.2.1 a ha with
        | ⟨b, hb⟩ => match hg.2.1 b (ing_dom M hf hb).2 with
          | ⟨c, hc⟩ => exact ⟨c, (ingH a c).2 ⟨b, hb, hc⟩⟩
      · match (ingH a c).1 h1, (ingH a c').1 h2 with
        | ⟨b, f1, g1⟩, ⟨b', f2, g2⟩ =>
          exact hg.2.2 b c c' g1 (ing_resp M (ceq_refl M.R g) (ceq_symm M.R (hf.2.2 a b b' f1 f2)) (ceq_refl M.R c') g2)

/-- composites are unique up to coextension -/
theorem comp_uniq {A C f g h h' : M.D} (hh : IsFn M A C h) (hh' : IsFn M A C h') (c1 : IsComp M f g h) (c2 : IsComp M f g h') :
    Ceq M.R h h' := fun p =>
  ⟨fun hp => match hh.1 p hp with
    | ⟨a, c, _, _, hop⟩ => match (c2 a c).2 ((c1 a c).1 ⟨p, hp, hop⟩) with
      | ⟨_, hq, hop'⟩ => mem_ceq_l M (op_uniq M hop' hop) hq,
   fun hp => match hh'.1 p hp with
    | ⟨a, c, _, _, hop⟩ => match (c1 a c).2 ((c2 a c).1 ⟨p, hp, hop⟩) with
      | ⟨_, hq, hop'⟩ => mem_ceq_l M (op_uniq M hop' hop) hq⟩

/-- two sets of pairs with the same pairs are coextensional -/
theorem fn_ext {A B A' B' f g : M.D} (hf : IsFn M A B f) (hg : IsFn M A' B' g) (h : ∀ a b, InG M f a b ↔ InG M g a b) :
    Ceq M.R f g := fun p =>
  ⟨fun hp => match hf.1 p hp with
    | ⟨a, b, _, _, hop⟩ => match (h a b).1 ⟨p, hp, hop⟩ with
      | ⟨_, hq, hop'⟩ => mem_ceq_l M (op_uniq M hop' hop) hq,
   fun hp => match hg.1 p hp with
    | ⟨a, b, _, _, hop⟩ => match (h a b).2 ⟨p, hp, hop⟩ with
      | ⟨_, hq, hop'⟩ => mem_ceq_l M (op_uniq M hop' hop) hq⟩

/-! ## identities -/

theorem id_ex (A : M.D) : ∃ i, IsFn M A A i ∧ ∀ a a', InG M i a a' ↔ In M a A ∧ Ceq M.R a a' := by
  let P : (Nat → M.D) → Prop := fun u => ∃ a, OPs M.R (u 0) a a
  have hP : Def M P := def_congr M (fun _ => Iff.rfl) (def_ex M (def_op M 1 0 0))
  match prod_ex M A A with
  | ⟨AA, hAA⟩ => match sep M hP (fun _ => A) AA with
    | ⟨i, hi⟩ =>
      have ingI : ∀ a a', InG M i a a' ↔ In M a A ∧ Ceq M.R a a' := fun a a' =>
        ⟨fun ⟨p, hp, hop⟩ => match ((hi p).1 hp).2, (hAA p).1 ((hi p).1 hp).1 with
          | ⟨x, hx⟩, ⟨a1, _, ha1, _, hop1⟩ =>
            have e1 := op_inj' M hx hop
            have e2 := op_inj' M hx hop1
            ⟨mem_ceq_l M (ceq_trans M.R (ceq_symm M.R e2.1) e1.1) ha1, ceq_trans M.R (ceq_symm M.R e1.1) e1.2⟩,
         fun ⟨ha, e⟩ => match op_exists M a a with
          | ⟨p, hop⟩ =>
            have hop' : OPs M.R p a a' := op_resp M hop (ceq_refl M.R p) (ceq_refl M.R a) e
            ⟨p, (hi p).2 ⟨(hAA p).2 ⟨a, a, ha, ha, hop⟩, a, hop⟩, hop'⟩⟩
      refine ⟨i, ⟨fun p hp => (hAA p).1 ((hi p).1 hp).1, fun a ha => ⟨a, (ingI a a).2 ⟨ha, ceq_refl M.R a⟩⟩,
        fun a b b' h1 h2 => ceq_trans M.R (ceq_symm M.R ((ingI a b).1 h1).2) ((ingI a b').1 h2).2⟩, ingI⟩

/-! ## the category laws -/

theorem comp_id_l {A B f i : M.D} (hf : IsFn M A B f) (hi : ∀ a a', InG M i a a' ↔ In M a A ∧ Ceq M.R a a') : IsComp M i f f :=
  fun a c => ⟨fun h => ⟨a, (hi a a).2 ⟨(ing_dom M hf h).1, ceq_refl M.R a⟩, h⟩,
    fun ⟨b, h1, h2⟩ => ing_resp M (ceq_refl M.R f) (ceq_symm M.R ((hi a b).1 h1).2) (ceq_refl M.R c) h2⟩

theorem comp_id_r {A B f i : M.D} (hf : IsFn M A B f) (hi : ∀ b b', InG M i b b' ↔ In M b B ∧ Ceq M.R b b') : IsComp M f i f :=
  fun a c => ⟨fun h => ⟨c, h, (hi c c).2 ⟨(ing_dom M hf h).2, ceq_refl M.R c⟩⟩,
    fun ⟨b, h1, h2⟩ => ing_resp M (ceq_refl M.R f) (ceq_refl M.R a) ((hi b c).1 h2).2 h1⟩

theorem comp_assoc {A D f g k h1 h2 h3 h4 : M.D} (hh2 : IsFn M A D h2) (hh4 : IsFn M A D h4)
    (c1 : IsComp M f g h1) (c2 : IsComp M h1 k h2) (c3 : IsComp M g k h3) (c4 : IsComp M f h3 h4) : Ceq M.R h2 h4 :=
  fn_ext M hh2 hh4 (fun a d =>
    ⟨fun h => match (c2 a d).1 h with
      | ⟨c, hac, hcd⟩ => match (c1 a c).1 hac with
        | ⟨b, hab, hbc⟩ => (c4 a d).2 ⟨b, hab, (c3 b d).2 ⟨c, hbc, hcd⟩⟩,
     fun h => match (c4 a d).1 h with
      | ⟨b, hab, hbd⟩ => match (c3 b d).1 hbd with
        | ⟨c, hbc, hcd⟩ => (c2 a d).2 ⟨c, (c1 a c).2 ⟨b, hab, hbc⟩, hcd⟩⟩)

end IZ

end Found

#print axioms Found.IZ.prod_ex
#print axioms Found.IZ.comp_ex
#print axioms Found.IZ.comp_uniq
#print axioms Found.IZ.fn_ext
#print axioms Found.IZ.id_ex
#print axioms Found.IZ.comp_id_l
#print axioms Found.IZ.comp_id_r
#print axioms Found.IZ.comp_assoc
#print axioms Found.IZ.slice_ex
#print axioms Found.IZ.ing_resp
#print axioms Found.IZ.ing_dom
