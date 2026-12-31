/-
  T89 (Friedman), part 7. found/Fz2 — codes in a model of ZF without
  extensionality, up to coextension Co (same members):
  * singleton, doubleton and ordered-pair codes (every member is of the
    right kind and each kind occurs); they exist, respect Co, and pair codes
    determine their components up to Co;
  * every set is included in a transitive set (∈-induction + collection +
    union);
  * for sets A, B a set of pair codes of all (a, b) with a ∈ A, b ∈ B and
    nothing else.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K).
-/
import found.Fz1

namespace Found

namespace FZ

open FO FOCT NBGc DN

variable (M : EM)

def Co (x y : M.D) : Prop := ∀ z, In M z x ↔ In M z y

theorem co_refl (x : M.D) : Co M x x := fun _ => Iff.rfl
theorem co_symm {x y : M.D} (h : Co M x y) : Co M y x := fun z => (h z).symm
theorem co_trans {x y w : M.D} (h1 : Co M x y) (h2 : Co M y w) : Co M x w := fun z => (h1 z).trans (h2 z)

theorem def_co (i j : Nat) : Def M (fun v => Co M (v i) (v j)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_iff M (def_mem M 0 (i + 1)) (def_mem M 0 (j + 1))))

def Sing (s a : M.D) : Prop := (∀ x, In M x s → Co M x a) ∧ ∃ x, In M x s ∧ Co M x a
def Dbl (s a b : M.D) : Prop := (∀ x, In M x s → Co M x a ∨ Co M x b) ∧ (∃ x, In M x s ∧ Co M x a) ∧ ∃ x, In M x s ∧ Co M x b
def OPc (p a b : M.D) : Prop := (∀ z, In M z p → Sing M z a ∨ Dbl M z a b) ∧ (∃ z, In M z p ∧ Sing M z a) ∧ ∃ z, In M z p ∧ Dbl M z a b

theorem def_sing (i j : Nat) : Def M (fun v => Sing M (v i) (v j)) :=
  def_and M (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (i + 1)) (def_co M 0 (j + 1)))))
    (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 (i + 1)) (def_co M 0 (j + 1)))))

theorem def_dbl (i j k : Nat) : Def M (fun v => Dbl M (v i) (v j) (v k)) :=
  def_and M (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (i + 1))
      (def_or M (def_co M 0 (j + 1)) (def_co M 0 (k + 1))))))
    (def_and M (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 (i + 1)) (def_co M 0 (j + 1)))))
      (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 (i + 1)) (def_co M 0 (k + 1))))))

theorem def_opc (i j k : Nat) : Def M (fun v => OPc M (v i) (v j) (v k)) :=
  def_and M (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (i + 1))
      (def_or M (def_sing M 0 (j + 1)) (def_dbl M 0 (j + 1) (k + 1))))))
    (def_and M (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 (i + 1)) (def_sing M 0 (j + 1)))))
      (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 (i + 1)) (def_dbl M 0 (j + 1) (k + 1))))))

/-- separation with a fixed list of parameters -/
theorem sep2 {P : M.D → Prop} (hP : Def M (fun v => P (v 0))) (a : M.D) : ∃ b, ∀ x, In M x b ↔ In M x a ∧ P x :=
  match sepE M hP (fun _ => M.d0) a with
  | ⟨b, hb⟩ => ⟨b, fun x => hb x⟩

theorem sing_ex (a : M.D) : ∃ s, Sing M s a :=
  match pairE M a a with
  | ⟨c, hc, _⟩ =>
  match sepE M (P := fun v => Co M (v 0) (v 1)) (def_co M 0 1) (fun _ => a) c with
  | ⟨s, hs⟩ => ⟨s, fun x h => ((hs x).1 h).2, a, (hs a).2 ⟨hc, co_refl M a⟩, co_refl M a⟩

theorem dbl_ex (a b : M.D) : ∃ s, Dbl M s a b :=
  match pairE M a b with
  | ⟨c, ha, hb⟩ =>
  match sepE M (P := fun v => Co M (v 0) (v 1) ∨ Co M (v 0) (v 2)) (def_or M (def_co M 0 1) (def_co M 0 2))
      (fun n => match n with | 0 => a | _ => b) c with
  | ⟨s, hs⟩ => ⟨s, fun x h => ((hs x).1 h).2, ⟨a, (hs a).2 ⟨ha, .inl (co_refl M a)⟩, co_refl M a⟩,
      b, (hs b).2 ⟨hb, .inr (co_refl M b)⟩, co_refl M b⟩

theorem opc_ex (a b : M.D) : ∃ p, OPc M p a b :=
  match sing_ex M a, dbl_ex M a b with
  | ⟨s, hs⟩, ⟨d, hd⟩ =>
  match pairE M s d with
  | ⟨c, h1, h2⟩ =>
  match sepE M (P := fun v => Sing M (v 0) (v 1) ∨ Dbl M (v 0) (v 1) (v 2))
      (def_or M (def_sing M 0 1) (def_dbl M 0 1 2)) (fun n => match n with | 0 => a | _ => b) c with
  | ⟨p, hp⟩ => ⟨p, fun z h => ((hp z).1 h).2, ⟨s, (hp s).2 ⟨h1, .inl hs⟩, hs⟩, d, (hp d).2 ⟨h2, .inr hd⟩, hd⟩

theorem sing_uniq {s a a' : M.D} (h1 : Sing M s a) (h2 : Sing M s a') : Co M a a' :=
  match h1.2 with
  | ⟨x, hx, ex⟩ => co_trans M (co_symm M ex) (h2.1 x hx)

/-- pair codes determine their components -/
theorem opc_inj {p a b a' b' : M.D} (h1 : OPc M p a b) (h2 : OPc M p a' b') :
    Co M a a' ∧ Co M b b' := by
  have ea : Co M a a' := match h1.2.1 with
    | ⟨z, hz, sz⟩ => (h2.1 z hz).elim (fun s' => sing_uniq M sz s')
      (fun d' => match d'.2.1 with
        | ⟨x, hx, ex⟩ => co_trans M (co_symm M (sz.1 x hx)) ex)
  refine ⟨ea, ?_⟩
  match h1.2.2, h2.2.2 with
  | ⟨w, hw, dw⟩, ⟨w', hw', dw'⟩ =>
  -- b' is coextensive with a or b (a member of w')
  have hb'w' : Co M b' a ∨ Co M b' b := match dw'.2.2 with
    | ⟨x, hx, ex⟩ => (h1.1 w' hw').elim (fun s => .inl (co_trans M (co_symm M ex) (s.1 x hx)))
      (fun d => (d.1 x hx).elim (fun e => .inl (co_trans M (co_symm M ex) e)) (fun e => .inr (co_trans M (co_symm M ex) e)))
  refine hb'w'.elim (fun e => ?_) (fun e => co_symm M e)
  -- b' ~ a: every member of w is ~ a, and w has a member ~ b
  have allA : ∀ x, In M x w → Co M x a := fun x hx => (h2.1 w hw).elim
    (fun s => co_trans M (s.1 x hx) (co_symm M ea))
    (fun d => (d.1 x hx).elim (fun e1 => co_trans M e1 (co_symm M ea)) (fun e1 => co_trans M e1 e))
  match dw.2.2 with
  | ⟨x, hx, ex⟩ => exact co_trans M (co_trans M (co_symm M ex) (allA x hx)) (co_symm M e)

theorem opc_resp {p a b a' b' : M.D} (h : OPc M p a b) (ea : Co M a a') (eb : Co M b b') : OPc M p a' b' :=
  have sr : ∀ z, Sing M z a → Sing M z a' := fun _ s => ⟨fun x hx => co_trans M (s.1 x hx) ea,
    match s.2 with | ⟨x, hx, e⟩ => ⟨x, hx, co_trans M e ea⟩⟩
  have dr : ∀ z, Dbl M z a b → Dbl M z a' b' := fun _ d => ⟨fun x hx => (d.1 x hx).elim
      (fun e => .inl (co_trans M e ea)) (fun e => .inr (co_trans M e eb)),
    match d.2.1 with | ⟨x, hx, e⟩ => ⟨x, hx, co_trans M e ea⟩,
    match d.2.2 with | ⟨x, hx, e⟩ => ⟨x, hx, co_trans M e eb⟩⟩
  ⟨fun z hz => (h.1 z hz).elim (fun s => .inl (sr z s)) (fun d => .inr (dr z d)),
   match h.2.1 with | ⟨z, hz, s⟩ => ⟨z, hz, sr z s⟩,
   match h.2.2 with | ⟨z, hz, d⟩ => ⟨z, hz, dr z d⟩⟩

/-! ## transitive supersets -/

def Trans (t : M.D) : Prop := ∀ u, In M u t → ∀ w, In M w u → In M w t

theorem def_trans (i : Nat) : Def M (fun v => Trans M (v i)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (i + 1))
    (def_all M (def_imp M (def_mem M 0 1) (def_mem M 0 (i + 2))))))

theorem tsup (x : M.D) : ∃ t, Trans M t ∧ ∀ y, In M y x → In M y t := by
  let P : (Nat → M.D) → Prop := fun v => ∃ t, Trans M t ∧ ∀ y, In M y (v 0) → In M y t
  have hP : Def M P := def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_trans M 0)
    (def_all M (def_imp M (def_mem M 0 2) (def_mem M 0 1)))))
  refine indE M hP (fun _ => M.d0) (fun x ih => ?_) x
  -- collect transitive supersets of the members
  let Q : (Nat → M.D) → Prop := fun v => Trans M (v 0) ∧ ∀ w, In M w (v 1) → In M w (v 0)
  have hQ : Def M Q := def_and M (def_trans M 0) (def_congr M (fun _ => Iff.rfl)
    (def_all M (def_imp M (def_mem M 0 2) (def_mem M 0 1))))
  match collE M hQ (fun _ => M.d0) x with
  | ⟨b, hb⟩ =>
  match sepE M (P := fun v => Trans M (v 0)) (def_trans M 0) (fun _ => M.d0) b with
  | ⟨b', hb'⟩ =>
  match unionE M b' with
  | ⟨U, hU⟩ =>
  match pairE M U x with
  | ⟨c, hUc, hxc⟩ =>
  match unionE M c with
  | ⟨W, hW⟩ =>
  match sepE M (P := fun v => (∃ t, In M t (v 1) ∧ In M (v 0) t) ∨ In M (v 0) (v 2))
      (def_or M (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 2) (def_mem M 1 0)))) (def_mem M 0 2))
      (fun n => match n with | 0 => b' | _ => x) W with
  | ⟨T, hT⟩ =>
  have memb : ∀ y, In M y x → ∃ t, In M t b' ∧ ∀ w, In M w y → In M w t := fun y hy =>
    match ih y hy with
    | ⟨t0, ht0, sub0⟩ => match hb y hy ⟨t0, ht0, sub0⟩ with
      | ⟨t, htb, htr, sub⟩ => ⟨t, (hb' t).2 ⟨htb, htr⟩, sub⟩
  have inT : ∀ t w, In M t b' → In M w t → In M w T := fun t w ht hw =>
    (hT w).2 ⟨hW U hUc w (hU t ht w hw), .inl ⟨t, ht, hw⟩⟩
  refine ⟨T, fun u hu w hw => ?_, fun y hy => (hT y).2 ⟨hW x hxc y hy, .inr hy⟩⟩
  match ((hT u).1 hu).2 with
  | .inl ⟨t, ht, hut⟩ => exact inT t w ht (((hb' t).1 ht).2 u hut w hw)
  | .inr hux => match memb u hux with
    | ⟨t, ht, sub⟩ => exact inT t w ht (sub w hw)

/-! ## sets of pair codes -/

theorem prod_codes (A B : M.D) : ∃ C, (∀ a, In M a A → ∀ b, In M b B → ∃ p, In M p C ∧ OPc M p a b) ∧
    ∀ p, In M p C → ∃ a b, In M a A ∧ In M b B ∧ OPc M p a b := by
  -- for each a ∈ A a set of codes of (a, b), b ∈ B
  let Q : (Nat → M.D) → Prop := fun v => ∀ b, In M b (v 2) → ∃ p, In M p (v 0) ∧ OPc M p (v 1) b
  have hQ : Def M Q := def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 3)
    (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 2) (def_opc M 0 3 1))))))
  have row : ∀ a, ∃ c, ∀ b, In M b B → ∃ p, In M p c ∧ OPc M p a b := fun a =>
    match collE M (P := fun v => OPc M (v 0) (v 2) (v 1)) (def_opc M 0 2 1) (fun _ => a) B with
    | ⟨c, hc⟩ => ⟨c, fun b hb => hc b hb (opc_ex M a b)⟩
  match collE M hQ (fun _ => B) A with
  | ⟨K0, hK0⟩ =>
  match unionE M K0 with
  | ⟨C0, hC0⟩ =>
  match sepE M (P := fun v => ∃ a b, In M a (v 1) ∧ In M b (v 2) ∧ OPc M (v 0) a b)
      (def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_mem M 1 3)
        (def_and M (def_mem M 0 4) (def_opc M 2 1 0))))))
      (fun n => match n with | 0 => A | _ => B) C0 with
  | ⟨C, hC⟩ =>
  refine ⟨C, fun a ha b hb => ?_, fun p hp => ((hC p).1 hp).2⟩
  match hK0 a ha (row a) with
  | ⟨c, hcK, hc⟩ => match hc b hb with
    | ⟨p, hpc, hp⟩ => exact ⟨p, (hC p).2 ⟨hC0 c hcK p hpc, a, b, ha, hb, hp⟩, hp⟩

end FZ

end Found

#print axioms Found.FZ.def_opc
#print axioms Found.FZ.sing_ex
#print axioms Found.FZ.dbl_ex
#print axioms Found.FZ.opc_ex
#print axioms Found.FZ.opc_inj
#print axioms Found.FZ.opc_resp
#print axioms Found.FZ.tsup
#print axioms Found.FZ.prod_codes
#print axioms Found.FZ.co_refl
#print axioms Found.FZ.co_symm
#print axioms Found.FZ.co_trans
#print axioms Found.FZ.def_co
#print axioms Found.FZ.def_sing
#print axioms Found.FZ.def_dbl
#print axioms Found.FZ.sep2
#print axioms Found.FZ.sing_uniq
#print axioms Found.FZ.def_trans
