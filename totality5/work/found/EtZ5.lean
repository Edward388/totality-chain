/-
  T209 (Lawvere–Mitchell), direction A, part 5. found/EtZ5 — the
  subobject classifier of the category of sets of a model of ZF:
  Ω = {0, 1} (0 = ∅, 1 = {∅}), true picks 1; for every injective function
  m : S → A the characteristic function χ (a ↦ 1 on the image, 0 off it —
  by the classical point) satisfies χ ∘ m = true, every arrow h with
  χ ∘ h = true factors uniquely through m, and χ is the only such arrow.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.EtZ4

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

theorem empty_ex' : ∃ e, ∀ s, ¬ In M s e :=
  match sep M (def_false M) (fun _ => M.d0) M.d0 with
  | ⟨e, he⟩ => ⟨e, fun s hs => ((he s).1 hs).2⟩

def Mono (S A m : M.D) : Prop := IsFn M S A m ∧ ∀ s s' a, InG M m s a → InG M m s' a → Ceq M.R s s'

theorem classifier (K : CP.Classical') :
    ∃ Ω z o, (∀ v, In M v Ω ↔ Ceq M.R v z ∨ Ceq M.R v o) ∧ ¬ Ceq M.R z o ∧
    ∀ S A m, Mono M S A m → ∃ χ, IsFn M A Ω χ ∧ (∀ s a, InG M m s a → InG M χ a o) ∧
      (∀ C h, IsFn M C A h → (∀ c a, InG M h c a → InG M χ a o) →
        ∃ k, IsFn M C S k ∧ (∀ c a, RC M k m c a ↔ InG M h c a) ∧
          ∀ k', IsFn M C S k' → (∀ c a, RC M k' m c a ↔ InG M h c a) → Ceq M.R k' k) ∧
      ∀ χ', IsFn M A Ω χ' → (∀ s a, InG M m s a → InG M χ' a o) →
        (∀ C h, IsFn M C A h → (∀ c a, InG M h c a → InG M χ' a o) → ∃ k, IsFn M C S k ∧ ∀ c a, RC M k m c a ↔ InG M h c a) →
        Ceq M.R χ' χ := by
  match empty_ex' M with
  | ⟨z, hz⟩ => match sing_exists M z with
    | ⟨o, ho⟩ => match pairing M z o with
      | ⟨Ω, hΩ⟩ =>
      have zo : ¬ Ceq M.R z o := fun e => hz z ((e z).2 ((ho z).2 (ceq_refl M.R z)))
      refine ⟨Ω, z, o, fun v => hΩ v, zo, fun S A m hm => ?_⟩
      let Im : M.D → Prop := fun a => ∃ s, InG M m s a
      -- the characteristic function
      let Pχ : (Nat → M.D) → Prop := fun u => ∃ a v, OPs M.R (u 0) a v ∧
        ((∃ s, InG M (u 1) s a) ∧ Ceq M.R v (u 2) ∨ ¬ (∃ s, InG M (u 1) s a) ∧ Ceq M.R v (u 3))
      have hPχ : Def M Pχ := def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_op M 2 1 0)
        (def_or M (def_and M (def_ex M (def_InG M 4 0 2)) (def_ceq M 0 4))
          (def_and M (def_not M (def_ex M (def_InG M 4 0 2))) (def_ceq M 0 5))))))
      match prod_ex M A Ω with
      | ⟨AΩ, hAΩ⟩ => match sep M hPχ (fun n => match n with | 0 => m | 1 => o | _ => z) AΩ with
        | ⟨χ, hχ⟩ =>
        have ingχ : ∀ a v, InG M χ a v ↔ In M a A ∧ (Im a ∧ Ceq M.R v o ∨ ¬ Im a ∧ Ceq M.R v z) := fun a v =>
          ⟨fun ⟨r, hr, hop⟩ => match ((hχ r).1 hr).2, (hAΩ r).1 ((hχ r).1 hr).1 with
            | ⟨a0, v0, hr0, hc⟩, ⟨a1, _, ha1, _, hr1⟩ =>
              have e := op_inj' M hr0 hop
              have e1 := op_inj' M hr1 hop
              have tr : Im a0 ↔ Im a := ⟨fun ⟨s, h⟩ => ⟨s, ing_resp M (ceq_refl M.R m) (ceq_refl M.R s) e.1 h⟩,
                fun ⟨s, h⟩ => ⟨s, ing_resp M (ceq_refl M.R m) (ceq_refl M.R s) (ceq_symm M.R e.1) h⟩⟩
              ⟨mem_ceq_l M e1.1 ha1, hc.elim (fun ⟨i, ev⟩ => .inl ⟨tr.1 i, ceq_trans M.R (ceq_symm M.R e.2) ev⟩)
                (fun ⟨ni, ev⟩ => .inr ⟨fun i => ni (tr.2 i), ceq_trans M.R (ceq_symm M.R e.2) ev⟩)⟩,
           fun ⟨ha, hc⟩ => match op_exists M a v with
            | ⟨r, hr⟩ =>
              have hv : In M v Ω := (hΩ v).2 (hc.elim (fun h => .inr h.2) (fun h => .inl h.2))
              ⟨r, (hχ r).2 ⟨(hAΩ r).2 ⟨a, v, ha, hv, hr⟩, a, v, hr, hc⟩, hr⟩⟩
        have hχf : IsFn M A Ω χ := ⟨fun r hr => (hAΩ r).1 ((hχ r).1 hr).1,
          fun a ha => (K.lem (Im a)).elim (fun i => ⟨o, (ingχ a o).2 ⟨ha, .inl ⟨i, ceq_refl M.R o⟩⟩⟩)
            (fun ni => ⟨z, (ingχ a z).2 ⟨ha, .inr ⟨ni, ceq_refl M.R z⟩⟩⟩),
          fun a v v' h1 h2 => match ((ingχ a v).1 h1).2, ((ingχ a v').1 h2).2 with
            | .inl ⟨_, e1⟩, .inl ⟨_, e2⟩ => ceq_trans M.R e1 (ceq_symm M.R e2)
            | .inr ⟨_, e1⟩, .inr ⟨_, e2⟩ => ceq_trans M.R e1 (ceq_symm M.R e2)
            | .inl ⟨i, _⟩, .inr ⟨ni, _⟩ => (ni i).elim
            | .inr ⟨ni, _⟩, .inl ⟨i, _⟩ => (ni i).elim⟩
        have χo : ∀ a, InG M χ a o → Im a := fun a h => match ((ingχ a o).1 h).2 with
          | .inl ⟨i, _⟩ => i
          | .inr ⟨_, e⟩ => (zo (ceq_symm M.R e)).elim
        have χI : ∀ a, In M a A → (InG M χ a o ↔ Im a) := fun a ha =>
          ⟨χo a, fun i => (ingχ a o).2 ⟨ha, .inl ⟨i, ceq_refl M.R o⟩⟩⟩
        -- the pullback property of any χ' with χ' ∘ m = true
        have fact : ∀ χ', IsFn M A Ω χ' → (∀ C h, IsFn M C A h → (∀ c a, InG M h c a → InG M χ' a o) →
            ∃ k, IsFn M C S k ∧ ∀ c a, RC M k m c a ↔ InG M h c a) → ∀ a, InG M χ' a o → Im a := by
          intro χ' _ hpb a hχa
          let Q : (Nat → M.D) → Prop := fun u => InG M (u 1) (u 0) (u 2)
          have hQ : Def M Q := def_InG M 1 0 2
          match sep M hQ (fun n => match n with | 0 => χ' | _ => o) A with
          | ⟨D, hD⟩ => match id_ex M D with
            | ⟨i, hi, ii⟩ =>
              have hiA : IsFn M D A i := ⟨fun p hp => match hi.1 p hp with
                | ⟨x, x', hx, hx', hop⟩ => ⟨x, x', hx, ((hD x').1 hx').1, hop⟩, hi.2.1, hi.2.2⟩
              have hiχ : ∀ c x, InG M i c x → InG M χ' x o := fun c x h =>
                have e := (ii c x).1 h
                ((hD x).1 (mem_ceq_l M e.2 e.1)).2
              have haD : In M a D := (hD a).2 ⟨(ing_dom M ‹IsFn M A Ω χ'› hχa).1, hχa⟩
              match hpb D i hiA hiχ with
              | ⟨_, _, hk⟩ => match (hk a a).2 ((ii a a).2 ⟨haD, ceq_refl M.R a⟩) with
                | ⟨s, _, hsa⟩ => exact ⟨s, hsa⟩
        refine ⟨χ, hχf, fun s a h => (ingχ a o).2 ⟨(ing_dom M hm.1 h).2, .inl ⟨⟨s, h⟩, ceq_refl M.R o⟩⟩, ?_, ?_⟩
        · intro C h hh hχh
          let Pk : (Nat → M.D) → Prop := fun u => ∃ c s, OPs M.R (u 0) c s ∧ ∃ a, InG M (u 1) c a ∧ InG M (u 2) s a
          have hPk : Def M Pk := def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_op M 2 1 0)
            (def_ex M (def_and M (def_InG M 4 2 0) (def_InG M 5 1 0))))))
          match prod_ex M C S with
          | ⟨CS, hCS⟩ => match sep M hPk (fun n => match n with | 0 => h | _ => m) CS with
            | ⟨k, hk⟩ =>
            have ingK : ∀ c s, InG M k c s ↔ In M c C ∧ ∃ a, InG M h c a ∧ InG M m s a := fun c s =>
              ⟨fun ⟨r, hr, hop⟩ => match ((hk r).1 hr).2, (hCS r).1 ((hk r).1 hr).1 with
                | ⟨c0, s0, hr0, a, ha, hsa⟩, ⟨c1, _, hc1, _, hr1⟩ =>
                  have e := op_inj' M hr0 hop
                  have e1 := op_inj' M hr1 hop
                  ⟨mem_ceq_l M e1.1 hc1, a, ing_resp M (ceq_refl M.R h) e.1 (ceq_refl M.R a) ha,
                    ing_resp M (ceq_refl M.R m) e.2 (ceq_refl M.R a) hsa⟩,
               fun ⟨hc, a, ha, hsa⟩ => match op_exists M c s with
                | ⟨r, hr⟩ => ⟨r, (hk r).2 ⟨(hCS r).2 ⟨c, s, hc, (ing_dom M hm.1 hsa).1, hr⟩, c, s, hr, a, ha, hsa⟩, hr⟩⟩
            have hkf : IsFn M C S k := ⟨fun r hr => (hCS r).1 ((hk r).1 hr).1,
              fun c hc => match hh.2.1 c hc with
                | ⟨a, ha⟩ => match χo a (hχh c a ha) with
                  | ⟨s, hsa⟩ => ⟨s, (ingK c s).2 ⟨hc, a, ha, hsa⟩⟩,
              fun c s s' h1 h2 => match (ingK c s).1 h1, (ingK c s').1 h2 with
                | ⟨_, a, ha, hsa⟩, ⟨_, a', ha', hsa'⟩ =>
                  hm.2 s s' a hsa (ing_resp M (ceq_refl M.R m) (ceq_refl M.R s') (ceq_symm M.R (hh.2.2 c a a' ha ha')) hsa')⟩
            have rk : ∀ c a, RC M k m c a ↔ InG M h c a := fun c a =>
              ⟨fun ⟨s, hks, hsa⟩ => match (ingK c s).1 hks with
                | ⟨_, a', ha', hsa'⟩ => ing_resp M (ceq_refl M.R h) (ceq_refl M.R c) (hm.1.2.2 s a' a hsa' hsa) ha',
               fun ha => match χo a (hχh c a ha) with
                | ⟨s, hsa⟩ => ⟨s, (ingK c s).2 ⟨(ing_dom M hh ha).1, a, ha, hsa⟩, hsa⟩⟩
            refine ⟨k, hkf, rk, fun k' hk' rk' => fn_ext M hk' hkf (fun c s => ⟨fun h1 => ?_, fun h1 => ?_⟩)⟩
            · match hm.1.2.1 s (ing_dom M hk' h1).2 with
              | ⟨a, hsa⟩ => exact (ingK c s).2 ⟨(ing_dom M hk' h1).1, a, (rk' c a).1 ⟨s, h1, hsa⟩, hsa⟩
            · match (ingK c s).1 h1 with
              | ⟨hc, a, ha, hsa⟩ => match hk'.2.1 c hc with
                | ⟨s', hs'⟩ => match hm.1.2.1 s' (ing_dom M hk' hs').2 with
                  | ⟨a', hsa'⟩ =>
                    have ha' := (rk' c a').1 ⟨s', hs', hsa'⟩
                    have e : Ceq M.R s' s := hm.2 s' s a' hsa'
                      (ing_resp M (ceq_refl M.R m) (ceq_refl M.R s) (hh.2.2 c a a' ha ha') hsa)
                    exact ing_resp M (ceq_refl M.R k') (ceq_refl M.R c) e hs'
        · intro χ' hχ' htr hpb
          have I' : ∀ a, In M a A → (InG M χ' a o ↔ Im a) := fun a _ =>
            ⟨fact χ' hχ' hpb a, fun ⟨s, hsa⟩ => htr s a hsa⟩
          refine fn_ext M hχ' hχf (fun a v => ⟨fun h1 => ?_, fun h1 => ?_⟩)
          · have ha := (ing_dom M hχ' h1).1
            match (hΩ v).1 (ing_dom M hχ' h1).2 with
            | .inr e =>
              have h2 := (χI a ha).2 ((I' a ha).1 (ing_resp M (ceq_refl M.R χ') (ceq_refl M.R a) e h1))
              exact ing_resp M (ceq_refl M.R χ) (ceq_refl M.R a) (ceq_symm M.R e) h2
            | .inl e => exact (ingχ a v).2 ⟨ha, .inr ⟨fun i => zo (ceq_trans M.R (ceq_symm M.R e)
                (hχ'.2.2 a v o h1 ((I' a ha).2 i))), e⟩⟩
          · have ha := (ing_dom M hχf h1).1
            match ((ingχ a v).1 h1).2 with
            | .inl ⟨i, e⟩ => exact ing_resp M (ceq_refl M.R χ') (ceq_refl M.R a) (ceq_symm M.R e) ((I' a ha).2 i)
            | .inr ⟨ni, e⟩ => match hχ'.2.1 a ha with
              | ⟨w, hw⟩ => match (hΩ w).1 (ing_dom M hχ' hw).2 with
                | .inl ew => exact ing_resp M (ceq_refl M.R χ') (ceq_refl M.R a) (ceq_trans M.R ew (ceq_symm M.R e)) hw
                | .inr ew => exact (ni ((I' a ha).1 (ing_resp M (ceq_refl M.R χ') (ceq_refl M.R a) ew hw))).elim

end IZ

end Found

#print axioms Found.IZ.empty_ex'
#print axioms Found.IZ.classifier
