/-
  Shared tool R3, part 3. found/IZ3 — pairs and ordinal arithmetic inside a
  model of ZF:
  * the Kuratowski pair is definable, respects coextension, exists, and is
    determined by its components (up to coextension);
  * singletons, binary unions, successors x ∪ {x};
  * the successor of an ordinal and the union of a set of ordinals are
    ordinals; for ordinals, inclusion is membership or coextension.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ2

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

/-! ## pairs -/

theorem def_op (i j k : Nat) : Def M (fun v => OPs M.R (v i) (v j) (v k)) :=
  ⟨ren (opσ i j k) OPz, l0_ren _ OPz l0_OPz, fun v => (sat_ren M.R OPz _ v).trans
    (sat_ext M.R OPz (fun n => match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl))⟩

theorem op_resp {p a b p' a' b' : M.D} (h : OPs M.R p a b) (ep : Ceq M.R p p') (ea : Ceq M.R a a')
    (eb : Ceq M.R b b') : OPs M.R p' a' b' :=
  def_resp M (def_op M 0 1 2) (v := tri p a b) (w := tri p' a' b') (fun n => match n with
    | 0 => ep
    | 1 => ea
    | 2 => eb
    | _ + 3 => ep) h

theorem op_uniq {p p' a b : M.D} (h1 : OPs M.R p a b) (h2 : OPs M.R p' a b) : Ceq M.R p p' := fun u =>
  ((op_sem M.R p a b).1 h1 u).trans ((op_sem M.R p' a b).1 h2 u).symm

theorem op_exists (a b : M.D) : ∃ p, OPs M.R p a b := op_ex M.R (pairing M) a b

theorem op_inj' {p a b a' b' : M.D} (h1 : OPs M.R p a b) (h2 : OPs M.R p a' b') :
    Ceq M.R a a' ∧ Ceq M.R b b' := op_inj M.R (pairing M) h1 h2

/-! ## small sets -/

theorem sing_exists (a : M.D) : ∃ c, ∀ s, In M s c ↔ Ceq M.R s a :=
  match pairing M a a with
  | ⟨c, hc⟩ => ⟨c, fun s => ⟨fun h => ((hc s).1 h).elim id id, fun h => (hc s).2 (.inl h)⟩⟩

theorem union2_exists (a b : M.D) : ∃ c, ∀ s, In M s c ↔ (In M s a ∨ In M s b) :=
  match pairing M a b with
  | ⟨p, hp⟩ => match union_ex M p with
    | ⟨c, hc⟩ => ⟨c, fun s =>
      ⟨fun h => match (hc s).1 h with
        | ⟨t, ht, hst⟩ => ((hp t).1 ht).elim (fun e => .inl ((e s).1 hst)) (fun e => .inr ((e s).1 hst)),
       fun h => h.elim (fun ha => (hc s).2 ⟨a, (hp a).2 (.inl (ceq_refl M.R a)), ha⟩)
          (fun hb => (hc s).2 ⟨b, (hp b).2 (.inr (ceq_refl M.R b)), hb⟩)⟩⟩

theorem succ_exists (x : M.D) : ∃ c, ∀ s, In M s c ↔ (In M s x ∨ Ceq M.R s x) :=
  match sing_exists M x with
  | ⟨sx, hsx⟩ => match union2_exists M x sx with
    | ⟨c, hc⟩ => ⟨c, fun s => (hc s).trans ⟨fun h => h.elim .inl (fun h' => .inr ((hsx s).1 h')),
        fun h => h.elim .inl (fun h' => .inr ((hsx s).2 h'))⟩⟩

/-! ## ordinals -/

theorem ord_succ {x c : M.D} (hx : Ord M x) (hc : ∀ s, In M s c ↔ (In M s x ∨ Ceq M.R s x)) : Ord M c :=
  ⟨fun y z hy hz => (hc z).2 (.inl (((hc y).1 hy).elim (fun h => hx.1 y z h hz)
      (fun e => mem_ceq_r M e hz))),
   fun y hy => ((hc y).1 hy).elim (fun h => hx.2 y h) (fun e => trans_resp M (ceq_symm M.R e) hx.1)⟩

theorem ord_union {A U : M.D} (hA : ∀ y, In M y A → Ord M y) (hU : ∀ s, In M s U ↔ ∃ t, In M t A ∧ In M s t) :
    Ord M U :=
  ⟨fun y z hy hz => match (hU y).1 hy with
    | ⟨t, ht, hyt⟩ => (hU z).2 ⟨t, ht, (hA t ht).1 y z hyt hz⟩,
   fun y hy => match (hU y).1 hy with
    | ⟨t, ht, hyt⟩ => (hA t ht).2 y hyt⟩

/-- for ordinals, inclusion is membership or coextension -/
theorem ord_sub (K : CP.Classical') {a b : M.D} (ha : Ord M a) (hb : Ord M b) (hs : ∀ s, In M s a → In M s b) :
    In M a b ∨ Ceq M.R a b :=
  match ord_cmp M K ha hb with
  | .inl h => .inl h
  | .inr (.inl e) => .inr e
  | .inr (.inr h) => (not_mem_self M b (hs b h)).elim

/-- membership in an ordinal gives inclusion -/
theorem ord_mem_sub {a b : M.D} (hb : Ord M b) (h : In M a b) : ∀ s, In M s a → In M s b :=
  fun s hs => hb.1 a s h hs

end IZ

end Found

#print axioms Found.IZ.def_op
#print axioms Found.IZ.op_resp
#print axioms Found.IZ.op_uniq
#print axioms Found.IZ.union2_exists
#print axioms Found.IZ.succ_exists
#print axioms Found.IZ.ord_succ
#print axioms Found.IZ.ord_union
#print axioms Found.IZ.ord_sub
#print axioms Found.IZ.op_exists
#print axioms Found.IZ.op_inj'
#print axioms Found.IZ.sing_exists
#print axioms Found.IZ.ord_mem_sub
