/-
  T209 (Lawvere–Mitchell), direction A, part 4. found/EtZ4 — exponentials
  in the category of sets of a model of ZF: the set B^A of all functions
  A → B (separation in the power set of A × B), evaluation, and for every
  g : C × A → B the transpose C → B^A (c ↦ the function a ↦ g(c, a), by
  replacement), unique with ev ∘ (ĝ × id) = g (stated pointwise).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.EtZ3

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

theorem def_IsFn (i j k : Nat) : Def M (fun v => IsFn M (v i) (v j) (v k)) :=
  def_and M (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (k + 1))
      (def_ex M (def_ex M (def_and M (def_mem M 1 (i + 3)) (def_and M (def_mem M 0 (j + 3)) (def_op M 2 1 0))))))))
    (def_and M (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (i + 1)) (def_ex M (def_InG M (k + 2) 1 0)))))
      (def_congr M (fun _ => Iff.rfl) (def_all M (def_all M (def_all M (def_imp M (def_InG M (k + 3) 2 1)
        (def_imp M (def_InG M (k + 3) 2 0) (def_ceq M 1 0))))))))

/-- every function A → B is a subset of A × B -/
theorem fn_sub {A B P f : M.D} (hP : ∀ p, In M p P ↔ ∃ a b, In M a A ∧ In M b B ∧ OPs M.R p a b) (hf : IsFn M A B f) :
    ∀ p, In M p f → In M p P := fun p hp => (hP p).2 (hf.1 p hp)

/-- the set of all functions A → B -/
theorem funset_ex (A B : M.D) : ∃ F, ∀ f, In M f F ↔ IsFn M A B f :=
  match prod_ex M A B with
  | ⟨P, hP⟩ => match power_ex M P with
    | ⟨Pw, hPw⟩ => match sep M (def_IsFn M 1 2 0) (fun n => match n with | 0 => A | _ => B) Pw with
      | ⟨F, hF⟩ => ⟨F, fun f => ⟨fun h => ((hF f).1 h).2, fun h => (hF f).2 ⟨(hPw f).2 (fn_sub M hP h), h⟩⟩⟩

/-- evaluation Fun × A → B -/
theorem ev_ex {A B F Q : M.D} (hF : ∀ f, In M f F ↔ IsFn M A B f)
    (hQ : ∀ q, In M q Q ↔ ∃ f a, In M f F ∧ In M a A ∧ OPs M.R q f a) :
    ∃ ev, IsFn M Q B ev ∧ ∀ q b, InG M ev q b ↔ ∃ f a, In M f F ∧ OPs M.R q f a ∧ InG M f a b := by
  let P' : (Nat → M.D) → Prop := fun u => ∃ q b f a, OPs M.R (u 0) q b ∧ OPs M.R q f a ∧ InG M f a b
  have hP' : Def M P' := def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_ex M (def_ex M (def_and M (def_op M 4 3 2)
    (def_and M (def_op M 3 1 0) (def_InG M 1 0 2)))))))
  match prod_ex M Q B with
  | ⟨QB, hQB⟩ => match sep M hP' (fun _ => M.d0) QB with
    | ⟨ev, hev⟩ =>
      have ingE : ∀ q b, InG M ev q b ↔ ∃ f a, In M f F ∧ OPs M.R q f a ∧ InG M f a b := fun q b =>
        ⟨fun ⟨r, hr, hop⟩ => match ((hev r).1 hr).2, (hQB r).1 ((hev r).1 hr).1 with
          | ⟨q0, b0, f, a, hr0, hq0, fab⟩, ⟨q1, _, hq1, _, hr1⟩ =>
            have e := op_inj' M hr0 hop
            have e1 := op_inj' M hr1 hop
            match (hQ q1).1 hq1 with
            | ⟨f', a', hf', _, hq'⟩ =>
              have e2 := op_inj' M hq0 (op_resp M hq' (ceq_trans M.R e1.1 (ceq_symm M.R e.1)) (ceq_refl M.R f') (ceq_refl M.R a'))
              ⟨f, a, mem_ceq_l M (ceq_symm M.R e2.1) hf', op_resp M hq0 e.1 (ceq_refl M.R f) (ceq_refl M.R a),
                ing_resp M (ceq_refl M.R f) (ceq_refl M.R a) e.2 fab⟩,
         fun ⟨f, a, hf, hq, fab⟩ => match op_exists M q b with
          | ⟨r, hr⟩ => ⟨r, (hev r).2 ⟨(hQB r).2 ⟨q, b, (hQ q).2 ⟨f, a, hf, (ing_dom M ((hF f).1 hf) fab).1, hq⟩,
              (ing_dom M ((hF f).1 hf) fab).2, hr⟩, q, b, f, a, hr, hq, fab⟩, hr⟩⟩
      refine ⟨ev, ⟨fun r hr => (hQB r).1 ((hev r).1 hr).1, fun q hq => ?_, fun q b b' h1 h2 => ?_⟩, ingE⟩
      · match (hQ q).1 hq with
        | ⟨f, a, hf, ha, hop⟩ => match ((hF f).1 hf).2.1 a ha with
          | ⟨b, fab⟩ => exact ⟨b, (ingE q b).2 ⟨f, a, hf, hop, fab⟩⟩
      · match (ingE q b).1 h1, (ingE q b').1 h2 with
        | ⟨f, a, hf, hq, fab⟩, ⟨f', a', _, hq', fab'⟩ =>
          have e := op_inj' M hq hq'
          exact ((hF f).1 hf).2.2 a b b' fab (ing_resp M (ceq_symm M.R e.1) (ceq_symm M.R e.2) (ceq_refl M.R b') fab')

/-- the transpose of g : C × A → B -/
theorem transpose_ex {A B C F P g : M.D} (hF : ∀ f, In M f F ↔ IsFn M A B f)
    (hP : ∀ q, In M q P ↔ ∃ c a, In M c C ∧ In M a A ∧ OPs M.R q c a) (hg : IsFn M P B g) :
    ∃ t, IsFn M C F t ∧ (∀ c a b q, In M c C → OPs M.R q c a → (InG M g q b ↔ ∃ φ, InG M t c φ ∧ InG M φ a b)) ∧
      ∀ t', IsFn M C F t' → (∀ c a b q, In M c C → OPs M.R q c a → (InG M g q b ↔ ∃ φ, InG M t' c φ ∧ InG M φ a b)) →
        Ceq M.R t' t := by
  match prod_ex M A B with
  | ⟨AB, hAB⟩ =>
  let ChP : M.D → M.D → Prop := fun c φ => ∀ p, In M p φ ↔ In M p AB ∧ ∃ a b, OPs M.R p a b ∧ ∃ q, OPs M.R q c a ∧ InG M g q b
  -- sections exist
  have sec : ∀ c, ∃ φ, ChP c φ := fun c => by
    let Pφ : (Nat → M.D) → Prop := fun u => ∃ a b, OPs M.R (u 0) a b ∧ ∃ q, OPs M.R q (u 1) a ∧ InG M (u 2) q b
    have hPφ : Def M Pφ := def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_op M 2 1 0)
      (def_ex M (def_and M (def_op M 0 4 2) (def_InG M 5 0 1))))))
    match sep M hPφ (fun n => match n with | 0 => c | _ => g) AB with
    | ⟨φ, hφ⟩ => exact ⟨φ, fun p => hφ p⟩
  -- sections are unique
  have sec_u : ∀ c φ φ', ChP c φ → ChP c φ' → Ceq M.R φ φ' := fun _ _ _ h1 h2 p => (h1 p).trans (h2 p).symm
  -- the graph of c ↦ section
  let Θ : (Nat → M.D) → Prop := fun u => ∃ φ, OPs M.R (u 1) (u 0) φ ∧
    ∀ p, In M p φ ↔ In M p (u 2) ∧ ∃ a b, OPs M.R p a b ∧ ∃ q, OPs M.R q (u 0) a ∧ InG M (u 3) q b
  have hΘ : Def M Θ := def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_op M 2 1 0)
    (def_all M (def_iff M (def_mem M 0 1) (def_and M (def_mem M 0 4) (def_ex M (def_ex M (def_and M (def_op M 2 1 0)
      (def_ex M (def_and M (def_op M 0 5 2) (def_InG M 8 0 1)))))))))))
  match repl M hΘ (fun n => match n with | 0 => AB | _ => g) C (fun c _ z z' ⟨φ, h1, c1⟩ ⟨φ', h2, c2⟩ =>
      op_uniq M h1 (op_resp M h2 (ceq_refl M.R z') (ceq_refl M.R c) (sec_u c φ' φ c2 c1))) with
  | ⟨t, ht⟩ =>
  have ingT : ∀ c φ, InG M t c φ ↔ In M c C ∧ ChP c φ := fun c φ =>
    ⟨fun ⟨z, hz, hop⟩ => match (ht z).1 hz with
      | ⟨c', hc', φ', hop', ch'⟩ =>
        have e := op_inj' M hop' hop
        ⟨mem_ceq_l M e.1 hc', fun p => (e.2 p).symm.trans ((ch' p).trans
          ⟨fun ⟨h1, a, b, hab, q, hq, gq⟩ => ⟨h1, a, b, hab, q, op_resp M hq (ceq_refl M.R q) e.1 (ceq_refl M.R a), gq⟩,
           fun ⟨h1, a, b, hab, q, hq, gq⟩ => ⟨h1, a, b, hab, q, op_resp M hq (ceq_refl M.R q) (ceq_symm M.R e.1) (ceq_refl M.R a), gq⟩⟩)⟩,
     fun ⟨hc, ch⟩ => match op_exists M c φ with
      | ⟨z, hz⟩ => ⟨z, (ht z).2 ⟨c, hc, φ, hz, ch⟩, hz⟩⟩
  -- sections are functions A → B
  have sec_fn : ∀ c φ, In M c C → ChP c φ → IsFn M A B φ := fun c φ hc ch =>
    ⟨fun p hp => (hAB p).1 ((ch p).1 hp).1,
     fun a ha => match op_exists M c a with
      | ⟨q, hq⟩ => match hg.2.1 q ((hP q).2 ⟨c, a, hc, ha, hq⟩) with
        | ⟨b, gq⟩ => match op_exists M a b with
          | ⟨p, hp⟩ => ⟨b, p, (ch p).2 ⟨(hAB p).2 ⟨a, b, ha, (ing_dom M hg gq).2, hp⟩, a, b, hp, q, hq, gq⟩, hp⟩,
     fun a b b' ⟨p, hp, hop⟩ ⟨p', hp', hop'⟩ => match ((ch p).1 hp).2, ((ch p').1 hp').2 with
      | ⟨a1, b1, hab1, q1, hq1, gq1⟩, ⟨a2, b2, hab2, q2, hq2, gq2⟩ =>
        have e1 := op_inj' M hab1 hop
        have e2 := op_inj' M hab2 hop'
        have eq : Ceq M.R q1 q2 := op_uniq M hq1 (op_resp M hq2 (ceq_refl M.R q2) (ceq_refl M.R c) (ceq_trans M.R e2.1 (ceq_symm M.R e1.1)))
        ceq_trans M.R (ceq_symm M.R e1.2) (ceq_trans M.R (hg.2.2 q1 b1 b2 gq1 (ing_resp M (ceq_refl M.R g) (ceq_symm M.R eq) (ceq_refl M.R b2) gq2)) e2.2)⟩
  have ht_fn : IsFn M C F t :=
    ⟨fun z hz => match (ht z).1 hz with
      | ⟨c, hc, φ, hop, ch⟩ => ⟨c, φ, hc, (hF φ).2 (sec_fn c φ hc ch), hop⟩,
     fun c hc => match sec c with
      | ⟨φ, ch⟩ => ⟨φ, (ingT c φ).2 ⟨hc, ch⟩⟩,
     fun c φ φ' h1 h2 => sec_u c φ φ' ((ingT c φ).1 h1).2 ((ingT c φ').1 h2).2⟩
  have beta : ∀ c a b q, In M c C → OPs M.R q c a → (InG M g q b ↔ ∃ φ, InG M t c φ ∧ InG M φ a b) := fun c a b q hc hq =>
    ⟨fun gq => match sec c, op_exists M a b with
      | ⟨φ, ch⟩, ⟨p, hp⟩ => match (hP q).1 (ing_dom M hg gq).1 with
        | ⟨c', a', _, ha', hq'⟩ =>
          have e := op_inj' M hq' hq
          ⟨φ, (ingT c φ).2 ⟨hc, ch⟩, p, (ch p).2 ⟨(hAB p).2 ⟨a, b, mem_ceq_l M e.2 ha', (ing_dom M hg gq).2, hp⟩, a, b, hp, q, hq, gq⟩, hp⟩,
     fun ⟨φ, tcφ, ⟨p, hp, hop⟩⟩ => match ((ingT c φ).1 tcφ).2 p |>.1 hp with
      | ⟨_, a1, b1, hab1, q1, hq1, gq1⟩ =>
        have e := op_inj' M hab1 hop
        have eq : Ceq M.R q1 q := op_uniq M hq1 (op_resp M hq (ceq_refl M.R q) (ceq_refl M.R c) (ceq_symm M.R e.1))
        ing_resp M (ceq_refl M.R g) eq e.2 gq1⟩
  refine ⟨t, ht_fn, beta, fun t' ht' beta' => ?_⟩
  have key : ∀ c φ, InG M t' c φ → ChP c φ := fun c φ h => by
    have hc := (ing_dom M ht' h).1
    have fφ := (hF φ).1 (ing_dom M ht' h).2
    intro p
    constructor
    · intro hp
      match fφ.1 p hp with
      | ⟨a, b, ha, hb, hab⟩ => match op_exists M c a with
        | ⟨q, hq⟩ => exact ⟨(hAB p).2 ⟨a, b, ha, hb, hab⟩, a, b, hab, q, hq, (beta' c a b q hc hq).2 ⟨φ, h, p, hp, hab⟩⟩
    · intro ⟨_, a, b, hab, q, hq, gq⟩
      match (beta' c a b q hc hq).1 gq with
      | ⟨φ', h', ⟨p', hp', hop'⟩⟩ =>
        have e := ht'.2.2 c φ' φ h' h
        exact mem_ceq_l M (op_uniq M hop' hab) (mem_ceq_r M e hp')
  exact fn_ext M ht' ht_fn (fun c φ => ⟨fun h => (ingT c φ).2 ⟨(ing_dom M ht' h).1, key c φ h⟩,
    fun h => match ht'.2.1 c ((ingT c φ).1 h).1 with
      | ⟨φ', h'⟩ => ing_resp M (ceq_refl M.R t') (ceq_refl M.R c) (sec_u c φ' φ (key c φ' h') ((ingT c φ).1 h).2) h'⟩)

end IZ

end Found

#print axioms Found.IZ.def_IsFn
#print axioms Found.IZ.funset_ex
#print axioms Found.IZ.ev_ex
#print axioms Found.IZ.transpose_ex
#print axioms Found.IZ.fn_sub
