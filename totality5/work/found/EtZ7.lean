/-
  T209 (Lawvere–Mitchell), direction A, part 7. found/EtZ7 — the category
  of sets of a model of ZF is well-pointed, and in a model of ZFC every
  surjection splits:
  * points: every a ∈ A is a point {⟨t, a⟩} : 1 → A; two functions A → B
    that agree after every point are equal;
  * choice: for a surjective f : A → B there is s : B → A with f ∘ s = id
    (the choice function of found/IZ11 on the set of fibers).

  Lean 4 core only, hand-written proofs, no axioms (classical logic and
  choice only as the parameters K and hac).
-/
import found.EtZ6

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

/-- the point {⟨t, a⟩} : {t} → A -/
theorem point_ex {T A t a : M.D} (hT : ∀ s, In M s T ↔ Ceq M.R s t) (ha : In M a A) :
    ∃ x, IsFn M T A x ∧ InG M x t a :=
  match op_exists M t a with
  | ⟨q, hq⟩ => match sing_exists M q with
    | ⟨x, hx⟩ =>
      have ing : ∀ s b, InG M x s b → Ceq M.R s t ∧ Ceq M.R b a := fun _ _ ⟨p, hp, hop⟩ =>
        have e := op_inj' M (op_resp M hq (ceq_symm M.R ((hx p).1 hp)) (ceq_refl M.R t) (ceq_refl M.R a)) hop
        ⟨ceq_symm M.R e.1, ceq_symm M.R e.2⟩
      ⟨x, ⟨fun p hp => ⟨t, a, (hT t).2 (ceq_refl M.R t), ha,
          op_resp M hq (ceq_symm M.R ((hx p).1 hp)) (ceq_refl M.R t) (ceq_refl M.R a)⟩,
        fun s hs => ⟨a, q, (hx q).2 (ceq_refl M.R q), op_resp M hq (ceq_refl M.R q) (ceq_symm M.R ((hT s).1 hs)) (ceq_refl M.R a)⟩,
        fun s b b' h1 h2 => ceq_trans M.R (ing s b h1).2 (ceq_symm M.R (ing s b' h2).2)⟩,
       q, (hx q).2 (ceq_refl M.R q), hq⟩

/-- well-pointedness: functions agreeing after every point are equal -/
theorem well_pointed {T A B f g t : M.D} (hT : ∀ s, In M s T ↔ Ceq M.R s t) (hf : IsFn M A B f) (hg : IsFn M A B g)
    (h : ∀ x, IsFn M T A x → ∀ s b, RC M x f s b ↔ RC M x g s b) : Ceq M.R f g :=
  fn_ext M hf hg (fun a b =>
    ⟨fun fab => match point_ex M hT (ing_dom M hf fab).1 with
      | ⟨x, hx, xta⟩ => match (h x hx t b).1 ⟨a, xta, fab⟩ with
        | ⟨a', xta', gab⟩ => ing_resp M (ceq_refl M.R g) (hx.2.2 t a' a xta' xta) (ceq_refl M.R b) gab,
     fun gab => match point_ex M hT (ing_dom M hg gab).1 with
      | ⟨x, hx, xta⟩ => match (h x hx t b).2 ⟨a, xta, gab⟩ with
        | ⟨a', xta', fab⟩ => ing_resp M (ceq_refl M.R f) (hx.2.2 t a' a xta' xta) (ceq_refl M.R b) fab⟩)

/-- choice: every surjection has a section -/
theorem section_ex (K : CP.Classical') (hac : ACsem M) {A B f : M.D} (hf : IsFn M A B f)
    (hs : ∀ b, In M b B → ∃ a, InG M f a b) :
    ∃ s, IsFn M B A s ∧ ∀ b a, InG M s b a → InG M f a b := by
  let Fb : (Nat → M.D) → Prop := fun u => ∀ a, In M a (u 1) ↔ In M a (u 2) ∧ InG M (u 3) a (u 0)
  have hFb : Def M Fb := def_congr M (fun _ => Iff.rfl) (def_all M (def_iff M (def_mem M 0 2)
    (def_and M (def_mem M 0 3) (def_InG M 4 0 1))))
  have fib_ex : ∀ b, ∃ φ, ∀ a, In M a φ ↔ In M a A ∧ InG M f a b := fun b =>
    let Q : (Nat → M.D) → Prop := fun u => InG M (u 1) (u 0) (u 2)
    match sep M (P := Q) (def_InG M 1 0 2) (fun n => match n with | 0 => f | _ => b) A with
    | ⟨φ, hφ⟩ => ⟨φ, hφ⟩
  match repl M hFb (fun n => match n with | 0 => A | _ => f) B (fun _ _ z z' h1 h2 a => (h1 a).trans (h2 a).symm) with
  | ⟨Fib, hFib⟩ =>
  match choice_fn M K hac Fib (fun φ hφ => match (hFib φ).1 hφ with
      | ⟨b, hb, hfb⟩ => match hs b hb with
        | ⟨a, fab⟩ => ⟨a, (hfb a).2 ⟨(ing_dom M hf fab).1, fab⟩⟩) with
  | ⟨c, hc1, hc2⟩ =>
  let Qs : (Nat → M.D) → Prop := fun v => ∃ b a, OPs M.R (v 0) b a ∧
    ∃ φ, (∀ t, In M t φ ↔ In M t (v 1) ∧ InG M (v 2) t b) ∧ InG M (v 3) φ a
  have hQs : Def M Qs := def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_op M 2 1 0)
    (def_ex M (def_and M (def_all M (def_iff M (def_mem M 0 1) (def_and M (def_mem M 0 5) (def_InG M 6 0 3))))
      (def_InG M 6 0 1))))))
  match prod_ex M B A with
  | ⟨BA, hBA⟩ => match sep M hQs (fun n => match n with | 0 => A | 1 => f | _ => c) BA with
  | ⟨s, hsS⟩ =>
  have ingS : ∀ b a, InG M s b a ↔ In M b B ∧ ∃ φ, (∀ t, In M t φ ↔ In M t A ∧ InG M f t b) ∧ InG M c φ a := fun b a =>
    ⟨fun ⟨r, hr, hop⟩ => match ((hsS r).1 hr).2, (hBA r).1 ((hsS r).1 hr).1 with
      | ⟨b0, a0, hr0, φ, hφ, cφ⟩, ⟨b1, _, hb1, _, hr1⟩ =>
        have e := op_inj' M hr0 hop
        have e1 := op_inj' M hr1 hop
        ⟨mem_ceq_l M e1.1 hb1, φ, fun t => (hφ t).trans ⟨fun ⟨h1, h2⟩ => ⟨h1, ing_resp M (ceq_refl M.R f) (ceq_refl M.R t) e.1 h2⟩,
            fun ⟨h1, h2⟩ => ⟨h1, ing_resp M (ceq_refl M.R f) (ceq_refl M.R t) (ceq_symm M.R e.1) h2⟩⟩,
          ing_resp M (ceq_refl M.R c) (ceq_refl M.R φ) e.2 cφ⟩,
     fun ⟨hb, φ, hφ, cφ⟩ =>
      have hφF : In M φ Fib := (hFib φ).2 ⟨b, hb, hφ⟩
      have ha : In M a A := match hc1 φ hφF with
        | ⟨t, ht, ct⟩ => ((hφ a).1 (mem_ceq_l M (hc2 φ t a hφF ct cφ) ht)).1
      match op_exists M b a with
      | ⟨r, hr⟩ => ⟨r, (hsS r).2 ⟨(hBA r).2 ⟨b, a, hb, ha, hr⟩, b, a, hr, φ, hφ, cφ⟩, hr⟩⟩
  have sec : ∀ b a, InG M s b a → InG M f a b := fun b a h => match (ingS b a).1 h with
    | ⟨hb, φ, hφ, cφ⟩ =>
      have hφF : In M φ Fib := (hFib φ).2 ⟨b, hb, hφ⟩
      match hc1 φ hφF with
      | ⟨t, ht, ct⟩ => ((hφ a).1 (mem_ceq_l M (hc2 φ t a hφF ct cφ) ht)).2
  refine ⟨s, ⟨fun r hr => (hBA r).1 ((hsS r).1 hr).1, fun b hb => ?_, fun b a a' h1 h2 => ?_⟩, sec⟩
  · match fib_ex b with
    | ⟨φ, hφ⟩ => match hc1 φ ((hFib φ).2 ⟨b, hb, hφ⟩) with
      | ⟨t, _, ct⟩ => exact ⟨t, (ingS b t).2 ⟨hb, φ, hφ, ct⟩⟩
  · match (ingS b a).1 h1, (ingS b a').1 h2 with
    | ⟨hb, φ, hφ, cφ⟩, ⟨_, φ', hφ', cφ'⟩ =>
      have e : Ceq M.R φ' φ := fun t => (hφ' t).trans (hφ t).symm
      exact hc2 φ a a' ((hFib φ).2 ⟨b, hb, hφ⟩) cφ (ing_resp M (ceq_refl M.R c) e (ceq_refl M.R a') cφ')

end IZ

end Found

#print axioms Found.IZ.point_ex
#print axioms Found.IZ.well_pointed
#print axioms Found.IZ.section_ex
