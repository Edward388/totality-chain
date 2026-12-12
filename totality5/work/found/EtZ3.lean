/-
  T209 (Lawvere–Mitchell), direction A, part 3. found/EtZ3 — equalizers in
  the category of sets of a model of ZF: E = {a ∈ A | f(a) = g(a)} with its
  inclusion; an arrow h with h ; f = h ; g factors through E (by h itself)
  and the factorization is unique.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.EtZ2

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

theorem equalizers {A B f g : M.D} (hf : IsFn M A B f) (hg : IsFn M A B g) :
    ∃ E m, IsFn M E A m ∧ (∀ e b, RC M m f e b ↔ RC M m g e b) ∧
      ∀ C h, IsFn M C A h → (∀ c b, RC M h f c b ↔ RC M h g c b) →
        ∃ u, IsFn M C E u ∧ (∀ c a, RC M u m c a ↔ InG M h c a) ∧
        ∀ u', IsFn M C E u' → (∀ c a, RC M u' m c a ↔ InG M h c a) → Ceq M.R u' u := by
  let Q : (Nat → M.D) → Prop := fun u => ∃ b, InG M (u 1) (u 0) b ∧ InG M (u 2) (u 0) b
  have hQ : Def M Q := def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_InG M 2 1 0) (def_InG M 3 1 0)))
  match sep M hQ (fun n => match n with | 0 => f | _ => g) A with
  | ⟨E, hE⟩ => match id_ex M E with
    | ⟨i, hi, ii⟩ =>
      have agree : ∀ a b, In M a E → InG M f a b → InG M g a b := fun a b ha fa => match ((hE a).1 ha).2 with
        | ⟨b0, f0, g0⟩ => ing_resp M (ceq_refl M.R g) (ceq_refl M.R a) (hf.2.2 a b0 b f0 fa) g0
      have agree' : ∀ a b, In M a E → InG M g a b → InG M f a b := fun a b ha ga => match ((hE a).1 ha).2 with
        | ⟨b0, f0, g0⟩ => ing_resp M (ceq_refl M.R f) (ceq_refl M.R a) (hg.2.2 a b0 b g0 ga) f0
      -- the inclusion E → A
      have hm : IsFn M E A i := ⟨fun p hp => match hi.1 p hp with
          | ⟨a, a', ha, ha', hop⟩ => ⟨a, a', ha, ((hE a').1 ha').1, hop⟩, hi.2.1, hi.2.2⟩
      refine ⟨E, i, hm, fun e b => ⟨fun ⟨a, hia, fa⟩ => ⟨a, hia, agree a b (mem_ceq_l M ((ii e a).1 hia).2 ((ii e a).1 hia).1) fa⟩,
        fun ⟨a, hia, ga⟩ => ⟨a, hia, agree' a b (mem_ceq_l M ((ii e a).1 hia).2 ((ii e a).1 hia).1) ga⟩⟩, fun C h hh heq => ?_⟩
      -- the values of h lie in E
      have inE : ∀ c a, InG M h c a → In M a E := fun c a hca => match hf.2.1 a (ing_dom M hh hca).2 with
        | ⟨b, fab⟩ => match (heq c b).1 ⟨a, hca, fab⟩ with
          | ⟨a', hca', gab⟩ => (hE a).2 ⟨(ing_dom M hh hca).2, b, fab,
              ing_resp M (ceq_refl M.R g) (hh.2.2 c a' a hca' hca) (ceq_refl M.R b) gab⟩
      have hu : IsFn M C E h := ⟨fun p hp => match hh.1 p hp with
          | ⟨c, a, hc, _, hop⟩ => ⟨c, a, hc, inE c a ⟨p, hp, hop⟩, hop⟩, hh.2.1, hh.2.2⟩
      have rcm : ∀ (u : M.D) c a, RC M u i c a ↔ ∃ e, InG M u c e ∧ In M e E ∧ Ceq M.R e a := fun u c a =>
        ⟨fun ⟨e, h1, h2⟩ => ⟨e, h1, (ii e a).1 h2⟩, fun ⟨e, h1, h2⟩ => ⟨e, h1, (ii e a).2 h2⟩⟩
      refine ⟨h, hu, fun c a => ⟨fun r => match (rcm h c a).1 r with
          | ⟨e, h1, _, h3⟩ => ing_resp M (ceq_refl M.R h) (ceq_refl M.R c) h3 h1,
        fun hca => (rcm h c a).2 ⟨a, hca, inE c a hca, ceq_refl M.R a⟩⟩, fun u' hu' r => ?_⟩
      exact fn_ext M hu' hu (fun c e => ⟨fun h1 => (r c e).1 ((rcm u' c e).2 ⟨e, h1, (ing_dom M hu' h1).2, ceq_refl M.R e⟩),
        fun h1 => match (rcm u' c e).1 ((r c e).2 h1) with
          | ⟨e', h2, _, h4⟩ => ing_resp M (ceq_refl M.R u') (ceq_refl M.R c) h4 h2⟩)

end IZ

end Found

#print axioms Found.IZ.equalizers
