/-
  T165 (general), part G5b. found/IZ16 — set-functions from I to Y inside a
  model of ZFC:
  * FnY (total on I, values in Y, single-valued), definable; constants;
  * choice of a function through a definable relation (from the choice
    functions of found/IZ11);
  * the pointwise structure at i ∈ I (f ∈ᵢ g iff f(i) ∈ g(i), quantifiers
    over FnY) satisfies an L0 formula iff Y does at the values at i.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ15

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

def FnY (I Y f : M.D) : Prop :=
  (∀ i, In M i I → ∃ a, In M a Y ∧ InG M f i a) ∧ (∀ i a a', In M i I → InG M f i a → InG M f i a' → Ceq M.R a a')

theorem def_FnY (ii yi fi : Nat) : Def M (fun v => FnY M (v ii) (v yi) (v fi)) :=
  def_congr M (fun _ => Iff.rfl) (def_and M
    (def_all M (def_imp M (def_mem M 0 (ii + 1)) (def_ex M (def_and M (def_mem M 0 (yi + 2)) (def_InG M (fi + 2) 1 0)))))
    (def_all M (def_all M (def_all M (def_imp M (def_mem M 2 (ii + 3)) (def_imp M (def_InG M (fi + 3) 2 1)
      (def_imp M (def_InG M (fi + 3) 2 0) (def_ceq M 1 0))))))))

theorem const_ex (I Y : M.D) {a : M.D} (ha : In M a Y) : ∃ f, FnY M I Y f ∧ ∀ i, In M i I → InG M f i a :=
  match repl M (Θ := fun u => OPs M.R (u 1) (u 0) (u 2)) (def_op M 1 0 2) (fun _ => a) I
      (fun _ _ _ _ h1 h2 => op_uniq M h1 h2) with
  | ⟨f, hf⟩ =>
    have val : ∀ i b, InG M f i b → Ceq M.R b a := fun _ _ ⟨p, hp, ho⟩ => match (hf p).1 hp with
      | ⟨_, _, ho'⟩ => (op_inj' M ho ho').2
    have tot : ∀ i, In M i I → InG M f i a := fun i hi => match op_exists M i a with
      | ⟨p, hp⟩ => ⟨p, (hf p).2 ⟨i, hi, hp⟩, hp⟩
    ⟨f, ⟨fun i hi => ⟨a, ha, tot i hi⟩,
      fun i b b' _ h1 h2 => ceq_trans M.R (val i b h1) (ceq_symm M.R (val i b' h2))⟩, tot⟩

/-! ## choosing a function through a definable relation -/

section C

variable (P : (Nat → M.D) → M.D → M.D → Prop) (hP : ∀ a b k, Def M (fun u => P (fun n => u (n + k)) (u a) (u b)))

def vecIA (i a : M.D) (τ : Nat → M.D) : Nat → M.D
  | 0 => i
  | 1 => a
  | n + 2 => τ n

include hP in
theorem P_resp {τ : Nat → M.D} {i a i' a' : M.D} (ei : Ceq M.R i i') (ea : Ceq M.R a a') (h : P τ i a) : P τ i' a' :=
  def_resp M (hP 0 1 2) (v := vecIA M i a τ) (w := vecIA M i' a' τ) (fun n => match n with
    | 0 => ei
    | 1 => ea
    | _ + 2 => ceq_refl M.R _) h

def vecYt (Y : M.D) (τ : Nat → M.D) : Nat → M.D
  | 0 => Y
  | n + 1 => τ n

def vecCYt (c Y : M.D) (τ : Nat → M.D) : Nat → M.D
  | 0 => c
  | 1 => Y
  | n + 2 => τ n

include hP in
theorem choice_fam (K : CP.Classical') (hac : ACsem M) (τ : Nat → M.D) (I Y : M.D)
    (h : ∀ i, In M i I → ∃ a, In M a Y ∧ P τ i a) :
    ∃ f, FnY M I Y f ∧ ∀ i a, In M i I → InG M f i a → P τ i a := by
  let Θ : (Nat → M.D) → Prop := fun u => ∀ x, In M x (u 1) ↔ In M x (u 2) ∧ P (fun n => u (n + 3)) (u 0) x
  have hΘ : Def M Θ := def_congr M (fun _ => Iff.rfl)
    (def_all M (def_iff M (def_mem M 0 2) (def_and M (def_mem M 0 3) (hP 1 0 4))))
  have wex : ∀ i, ∃ W, ∀ x, In M x W ↔ In M x Y ∧ P τ i x := fun i =>
    match sep M (hP 1 0 2) (ext τ i) Y with
    | ⟨W, hW⟩ => ⟨W, hW⟩
  match repl M hΘ (vecYt M Y τ) I (fun _ _ z z' h1 h2 x => (h1 x).trans (h2 x).symm) with
  | ⟨F, hF⟩ =>
  match choice_fn M K hac F (fun W hW => match (hF W).1 hW with
      | ⟨i, hi, hsp⟩ => match h i hi with
        | ⟨a, ha, hpa⟩ => ⟨a, (hsp a).2 ⟨ha, hpa⟩⟩) with
  | ⟨c, hc1, hc2⟩ =>
  let Θ2 : (Nat → M.D) → Prop := fun u => ∃ W a, (∀ x, In M x W ↔ In M x (u 3) ∧ P (fun n => u (n + 4)) (u 0) x) ∧
    InG M (u 2) W a ∧ OPs M.R (u 1) (u 0) a
  have hΘ2 : Def M Θ2 := def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M
    (def_all M (def_iff M (def_mem M 0 2) (def_and M (def_mem M 0 6) (hP 3 0 7))))
    (def_and M (def_InG M 4 1 0) (def_op M 3 2 0)))))
  have inF : ∀ i W, In M i I → (∀ x, In M x W ↔ In M x Y ∧ P τ i x) → In M W F :=
    fun i W hi hW => (hF W).2 ⟨i, hi, hW⟩
  have cval : ∀ i W W' a a', In M i I → (∀ x, In M x W ↔ In M x Y ∧ P τ i x) →
      (∀ x, In M x W' ↔ In M x Y ∧ P τ i x) → InG M c W a → InG M c W' a' → Ceq M.R a a' :=
    fun i W W' a a' hi hW hW' h1 h2 =>
      have e : Ceq M.R W' W := fun x => (hW' x).trans (hW x).symm
      hc2 W a a' (inF i W hi hW) h1 (InG_resp M (ceq_refl M.R c) e (ceq_refl M.R a') h2)
  match repl M hΘ2 (vecCYt M c Y τ) I (fun i hi p p' ⟨W, a, hW, hca, ho⟩ ⟨W', a', hW', hca', ho'⟩ =>
      op_uniq M ho (op_resp M ho' (ceq_refl M.R p') (ceq_refl M.R i) (ceq_symm M.R (cval i W W' a a' hi hW hW' hca hca')))) with
  | ⟨f, hf⟩ =>
  have inv : ∀ i a, In M i I → InG M f i a → ∃ W a', (∀ x, In M x W ↔ In M x Y ∧ P τ i x) ∧ InG M c W a' ∧ Ceq M.R a' a :=
    fun i a _ ⟨p, hp, ho⟩ => match (hf p).1 hp with
    | ⟨i', _, W, a', hW, hca, ho'⟩ =>
      have q := op_inj' M ho' ho
      ⟨W, a', fun x => (hW x).trans ⟨fun ⟨h1, h2⟩ => ⟨h1, P_resp M P hP q.1 (ceq_refl M.R x) h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, P_resp M P hP (ceq_symm M.R q.1) (ceq_refl M.R x) h2⟩⟩, hca, q.2⟩
  have inW : ∀ i W a, In M i I → (∀ x, In M x W ↔ In M x Y ∧ P τ i x) → InG M c W a → In M a W :=
    fun i W a hi hW hca => match hc1 W (inF i W hi hW) with
    | ⟨t, ht, hct⟩ => mem_ceq_l M (hc2 W t a (inF i W hi hW) hct hca) ht
  exact ⟨f, ⟨fun i hi => match wex i with
      | ⟨W, hW⟩ => match hc1 W (inF i W hi hW) with
        | ⟨t, ht, hct⟩ => match op_exists M i t with
          | ⟨p, hp⟩ => ⟨t, ((hW t).1 ht).1, p, (hf p).2 ⟨i, hi, W, t, hW, hct, hp⟩, hp⟩,
     fun i a a' hi h1 h2 => match inv i a hi h1, inv i a' hi h2 with
      | ⟨W, b, hW, hcb, eb⟩, ⟨W', b', hW', hcb', eb'⟩ =>
        ceq_trans M.R (ceq_symm M.R eb) (ceq_trans M.R (cval i W W' b b' hi hW hW' hcb hcb') eb')⟩,
    fun i a hi h1 => match inv i a hi h1 with
    | ⟨W, b, hW, hcb, eb⟩ => P_resp M P hP (ceq_refl M.R i) eb ((hW b).1 (inW i W b hi hW hcb)).2⟩

end C

/-! ## the pointwise structure -/

/-- f(i) ∈ g(i) -/
def Ept (i f g : M.D) : Prop := ∀ a b, InG M f i a → InG M g i b → In M a b

theorem def_Ept (ii fi gi : Nat) : Def M (fun v => Ept M (v ii) (v fi) (v gi)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_all M (def_imp M (def_InG M (fi + 2) (ii + 2) 1)
    (def_imp M (def_InG M (gi + 2) (ii + 2) 0) (def_mem M 1 0)))))

/-- the pointwise structure at τ 0 = i, with τ 1 = I, τ 2 = Y -/
def RP (τ : Nat → M.D) : Nat → List M.D → Prop := RI (Ept M (τ 0)) (fun _ => False)

def CP' (τ : Nat → M.D) : M.D → Prop := FnY M (τ 1) (τ 2)

theorem def_PSG (φ : Fm) (σ : Nat → Nat) (k : Nat) :
    Def M (fun u => SatG (RP M (fun n => u (n + k))) (CP' M (fun n => u (n + k))) φ (fun n => u (σ n))) :=
  def_interp M (fun τ => Ept M (τ 0)) (fun _ _ => False) (fun τ => FnY M (τ 1) (τ 2))
    (fun a b k => def_Ept M (0 + k) a b) (fun _ _ => def_false M) (fun a k => def_FnY M (1 + k) (2 + k) a) φ σ k

def YC (Y : M.D) : M.D → Prop := fun x => In M x Y

/-- the pointwise structure at i satisfies an L0 formula iff Y does at the values -/
theorem pt_val {τ : Nat → M.D} (hi : In M (τ 0) (τ 1)) : (φ : Fm) → L0 φ → (fs : Nat → M.D) →
    (∀ n, FnY M (τ 1) (τ 2) (fs n)) → (v : Nat → M.D) → (∀ n, InG M (fs n) (τ 0) (v n)) →
    (SatG (RP M τ) (CP' M τ) φ fs ↔ SatG M.R (YC M (τ 2)) φ v)
  | .atom r l, hl, fs, hf, v, hv => by
    match r, l, hl with
    | 0, [a, b], _ =>
      exact ⟨fun h => h (v a) (v b) (hv a) (hv b),
        fun h a' b' ha hb => mem_ceq_r M ((hf b).2 _ _ _ hi (hv b) hb) (mem_ceq_l M ((hf a).2 _ _ _ hi (hv a) ha) h)⟩
  | .bot, _, _, _, _, _ => Iff.rfl
  | .conj a b, hl, fs, hf, v, hv => ⟨fun ⟨x, y⟩ => ⟨(pt_val hi a hl.1 fs hf v hv).1 x, (pt_val hi b hl.2 fs hf v hv).1 y⟩,
      fun ⟨x, y⟩ => ⟨(pt_val hi a hl.1 fs hf v hv).2 x, (pt_val hi b hl.2 fs hf v hv).2 y⟩⟩
  | .disj a b, hl, fs, hf, v, hv => ⟨fun x => x.elim (fun x => .inl ((pt_val hi a hl.1 fs hf v hv).1 x))
        (fun y => .inr ((pt_val hi b hl.2 fs hf v hv).1 y)),
      fun x => x.elim (fun x => .inl ((pt_val hi a hl.1 fs hf v hv).2 x)) (fun y => .inr ((pt_val hi b hl.2 fs hf v hv).2 y))⟩
  | .imp a b, hl, fs, hf, v, hv => ⟨fun f x => (pt_val hi b hl.2 fs hf v hv).1 (f ((pt_val hi a hl.1 fs hf v hv).2 x)),
      fun f x => (pt_val hi b hl.2 fs hf v hv).2 (f ((pt_val hi a hl.1 fs hf v hv).1 x))⟩
  | .all a, hl, fs, hf, v, hv =>
    ⟨fun f x hx => match const_ex M (τ 1) (τ 2) hx with
      | ⟨g, hg, hgi⟩ => (pt_val hi a hl (ext fs g) (fun n => match n with
          | 0 => hg
          | n + 1 => hf n) (ext v x) (fun n => match n with
          | 0 => hgi (τ 0) hi
          | n + 1 => hv n)).1 (f g hg),
     fun f g hg => match hg.1 (τ 0) hi with
      | ⟨x, hx, hgx⟩ => (pt_val hi a hl (ext fs g) (fun n => match n with
          | 0 => hg
          | n + 1 => hf n) (ext v x) (fun n => match n with
          | 0 => hgx
          | n + 1 => hv n)).2 (f x hx)⟩
  | .ex a, hl, fs, hf, v, hv =>
    ⟨fun ⟨g, hg, s⟩ => match hg.1 (τ 0) hi with
      | ⟨x, hx, hgx⟩ => ⟨x, hx, (pt_val hi a hl (ext fs g) (fun n => match n with
          | 0 => hg
          | n + 1 => hf n) (ext v x) (fun n => match n with
          | 0 => hgx
          | n + 1 => hv n)).1 s⟩,
     fun ⟨x, hx, s⟩ => match const_ex M (τ 1) (τ 2) hx with
      | ⟨g, hg, hgi⟩ => ⟨g, hg, (pt_val hi a hl (ext fs g) (fun n => match n with
          | 0 => hg
          | n + 1 => hf n) (ext v x) (fun n => match n with
          | 0 => hgi (τ 0) hi
          | n + 1 => hv n)).2 s⟩⟩

end IZ

end Found

#print axioms Found.IZ.def_FnY
#print axioms Found.IZ.const_ex
#print axioms Found.IZ.choice_fam
#print axioms Found.IZ.def_PSG
#print axioms Found.IZ.pt_val
#print axioms Found.IZ.P_resp
#print axioms Found.IZ.def_Ept
