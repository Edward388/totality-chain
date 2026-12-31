/-
  T165 (general), part G1. found/IZ11 — choice functions inside a model of
  ZFC (the axiom of choice of found/NbgZ6, in its disjoint-family form):
  for every set A of nonempty sets there is a set-function c with a value
  in a for every a ∈ A, single-valued up to coextension. The members of a
  are made disjoint as the pairs ⟨a, t⟩; the choice set of the family
  {⟨a, t⟩ | t ∈ a} (a ∈ A), cut down to such pairs, is the function.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ4p

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

/-- the unfolded choice axiom -/
def ACsem : Prop := ∀ a : M.D, (∀ x, In M x a → ∃ t, In M t x) →
  (∀ x y, In M x a → In M y a → (CeqC M.R x y ∨ ((∃ t, In M t x ∧ In M t y) → False))) →
  ∃ c, ∀ x, In M x a → ∃ u, In M u x ∧ In M u c ∧ ∀ s, In M s x → In M s c → CeqC M.R s u

theorem ac_sem (h : ∀ v : Nat → M.D, Sat M.R acAx v) : ACsem M := h (fun _ => M.d0)

/-- the set {⟨a, t⟩ | t ∈ a} -/
theorem prod1_exists (a : M.D) : ∃ w, ∀ p, In M p w ↔ ∃ t, In M t a ∧ OPs M.R p a t :=
  match repl M (Θ := fun u => OPs M.R (u 1) (u 2) (u 0)) (def_op M 1 2 0) (fun _ => a) a
      (fun _ _ _ _ h1 h2 => op_uniq M h1 h2) with
  | ⟨w, hw⟩ => ⟨w, fun p => hw p⟩

theorem choice_fn (K : CP.Classical') (hac : ACsem M) (A : M.D) (hne : ∀ a, In M a A → ∃ t, In M t a) :
    ∃ c, (∀ a, In M a A → ∃ t, In M t a ∧ InG M c a t) ∧
      (∀ a t t', In M a A → InG M c a t → InG M c a t' → Ceq M.R t t') := by
  -- the family of the sets {⟨a, t⟩ | t ∈ a}
  let W : (Nat → M.D) → Prop := fun u => ∀ p, In M p (u 1) ↔ ∃ t, In M t (u 0) ∧ OPs M.R p (u 0) t
  have hW : Def M W := def_congr M (fun _ => Iff.rfl) (def_all M (def_iff M (def_mem M 0 2)
    (def_ex M (def_and M (def_mem M 0 2) (def_op M 1 2 0)))))
  match repl M hW (fun _ => M.d0) A (fun _ _ z z' h1 h2 p => (h1 p).trans (h2 p).symm) with
  | ⟨F, hF⟩ =>
    -- members of F are nonempty and pairwise disjoint or equal
    have memF : ∀ x, In M x F → ∃ a, In M a A ∧ ∀ p, In M p x ↔ ∃ t, In M t a ∧ OPs M.R p a t := fun x hx =>
      match (hF x).1 hx with
      | ⟨a, ha, hw⟩ => ⟨a, ha, hw⟩
    match hac F
        (fun x hx => match memF x hx with
          | ⟨a, ha, hw⟩ => match hne a ha with
            | ⟨t, ht⟩ => match op_exists M a t with
              | ⟨p, hp⟩ => ⟨p, (hw p).2 ⟨t, ht, hp⟩⟩)
        (fun x y hx hy => match memF x hx, memF y hy with
          | ⟨a, _, hwa⟩, ⟨b, _, hwb⟩ =>
            (K.lem (∃ t, In M t x ∧ In M t y)).elim
              (fun ⟨t, h1, h2⟩ => match (hwa t).1 h1, (hwb t).1 h2 with
                | ⟨s1, _, ho1⟩, ⟨s2, _, ho2⟩ =>
                  have eab : Ceq M.R a b := (op_inj' M ho1 ho2).1
                  .inl (c1 M.R (fun p => (hwa p).trans ((hwb p).trans
                    ⟨fun ⟨s, hs, ho⟩ => ⟨s, (eab s).2 hs, op_resp M ho (ceq_refl M.R p) (ceq_symm M.R eab) (ceq_refl M.R s)⟩,
                     fun ⟨s, hs, ho⟩ => ⟨s, (eab s).1 hs, op_resp M ho (ceq_refl M.R p) eab (ceq_refl M.R s)⟩⟩).symm)))
              (fun hn => .inr hn)) with
    | ⟨c0, hc0⟩ =>
      let P : (Nat → M.D) → Prop := fun u => ∃ a, In M a (u 1) ∧ ∃ t, In M t a ∧ OPs M.R (u 0) a t
      have hP : Def M P := def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 2)
        (def_ex M (def_and M (def_mem M 0 1) (def_op M 2 1 0)))))
      match sep M hP (fun _ => A) c0 with
      | ⟨c, hc⟩ =>
        have Wa : ∀ a, In M a A → ∃ w, In M w F ∧ ∀ p, In M p w ↔ ∃ t, In M t a ∧ OPs M.R p a t := fun a ha =>
          match prod1_exists M a with
          | ⟨w, hw⟩ => ⟨w, (hF w).2 ⟨a, ha, hw⟩, hw⟩
        exact ⟨c, fun a ha => match Wa a ha with
          | ⟨w, hwF, hw⟩ => match hc0 w hwF with
            | ⟨u, huw, huc, _⟩ => match (hw u).1 huw with
              | ⟨t, ht, hop⟩ => ⟨t, ht, u, (hc u).2 ⟨huc, a, ha, t, ht, hop⟩, hop⟩,
          fun a t t' ha ⟨p, hp, hop⟩ ⟨p', hp', hop'⟩ => match Wa a ha with
          | ⟨w, hwF, hw⟩ => match hc0 w hwF with
            | ⟨u, _, _, huniq⟩ =>
              have inw : ∀ q s, In M q c → OPs M.R q a s → In M q w := fun q s hq ho =>
                match (hc q).1 hq with
                | ⟨_, a1, _, t1, ht1, ho1⟩ =>
                  have e := op_inj' M ho1 ho
                  (hw q).2 ⟨s, mem_ceq_l M e.2 (mem_ceq_r M e.1 ht1), ho⟩
              have hpu := c2 M.R (huniq p (inw p t hp hop) ((hc p).1 hp).1)
              have hpu' := c2 M.R (huniq p' (inw p' t' hp' hop') ((hc p').1 hp').1)
              (op_inj' M hop (op_resp M hop' (ceq_trans M.R hpu' (ceq_symm M.R hpu)) (ceq_refl M.R a)
                (ceq_refl M.R t'))).2⟩

end IZ

end Found

#print axioms Found.IZ.prod1_exists
#print axioms Found.IZ.choice_fn
#print axioms Found.IZ.ac_sem
