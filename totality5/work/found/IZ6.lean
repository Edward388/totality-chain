/-
  Shared tool R5, part 1. found/IZ6 — ingredients of reflection inside a
  model of ZF:
  * relativised satisfaction to a class C of an arbitrary structure and the
    Tarski–Vaught criterion (generic in the structure);
  * ω inside the model: the members of an inductive set lying in every
    inductive set; ω is an ordinal containing ∅-like elements and closed
    under successors;
  * witness bounds: for an L0 formula ψ and an ordinal β there is an
    ordinal γ such that whenever parameters from V_β have a witness, they
    have one in V_γ (by meta induction on the number of parameters, each
    step a replacement and a union).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ5

namespace Found

namespace IZ

open FO FOCT NBGc

/-! ## Tarski–Vaught for any structure -/

section TV

variable {D : Type} (R : Nat → List D → Prop) (C : D → Prop)

def SatG : Fm → (Nat → D) → Prop
  | .atom r l, v => R r (mapD v l)
  | .bot, _ => False
  | .conj a b, v => SatG a v ∧ SatG b v
  | .disj a b, v => SatG a v ∨ SatG b v
  | .imp a b, v => SatG a v → SatG b v
  | .all a, v => ∀ d, C d → SatG a (ext v d)
  | .ex a, v => ∃ d, C d ∧ SatG a (ext v d)

def HasWG (b : Fm) : Prop :=
  ∀ v : Nat → D, (∀ n, C (v n)) → (∃ d, Sat R b (ext v d)) → ∃ d, C d ∧ Sat R b (ext v d)

def WitG : Fm → Prop
  | .atom _ _ => True
  | .bot => True
  | .conj a b => WitG a ∧ WitG b
  | .disj a b => WitG a ∧ WitG b
  | .imp a b => WitG a ∧ WitG b
  | .all a => WitG a ∧ HasWG R C (neg a)
  | .ex a => WitG a ∧ HasWG R C a

theorem CG_ext {v : Nat → D} (h : ∀ n, C (v n)) {d : D} (hd : C d) : ∀ n, C (ext v d n)
  | 0 => hd
  | n + 1 => h n

theorem tvG (K : CP.Classical') : (φ : Fm) → WitG R C φ → ∀ v, (∀ n, C (v n)) → (SatG R C φ v ↔ Sat R φ v)
  | .atom _ _, _, _, _ => Iff.rfl
  | .bot, _, _, _ => Iff.rfl
  | .conj a b, w, v, h => ⟨fun s => ⟨(tvG K a w.1 v h).1 s.1, (tvG K b w.2 v h).1 s.2⟩,
      fun s => ⟨(tvG K a w.1 v h).2 s.1, (tvG K b w.2 v h).2 s.2⟩⟩
  | .disj a b, w, v, h => ⟨fun s => s.elim (fun x => Or.inl ((tvG K a w.1 v h).1 x)) (fun y => Or.inr ((tvG K b w.2 v h).1 y)),
      fun s => s.elim (fun x => Or.inl ((tvG K a w.1 v h).2 x)) (fun y => Or.inr ((tvG K b w.2 v h).2 y))⟩
  | .imp a b, w, v, h => ⟨fun s x => (tvG K b w.2 v h).1 (s ((tvG K a w.1 v h).2 x)),
      fun s x => (tvG K b w.2 v h).2 (s ((tvG K a w.1 v h).1 x))⟩
  | .all a, w, v, h =>
    ⟨fun s d => CP.dne K _ (fun hn => match w.2 v h ⟨d, hn⟩ with
        | ⟨d', hd', hn'⟩ => hn' ((tvG K a w.1 (ext v d') (CG_ext C h hd')).1 (s d' hd'))),
     fun s d hd => (tvG K a w.1 (ext v d) (CG_ext C h hd)).2 (s d)⟩
  | .ex a, w, v, h =>
    ⟨fun ⟨d, hd, s⟩ => ⟨d, (tvG K a w.1 (ext v d) (CG_ext C h hd)).1 s⟩,
     fun s => match w.2 v h s with
      | ⟨d, hd, s'⟩ => ⟨d, hd, (tvG K a w.1 (ext v d) (CG_ext C h hd)).2 s'⟩⟩

end TV

/-! ## ω inside the model -/

variable (M : ZM)

def Ind (c : M.D) : Prop :=
  (∃ e, In M e c ∧ ∀ s, ¬ In M s e) ∧ ∀ x, In M x c → ∃ y, In M y c ∧ ∀ s, In M s y ↔ (In M s x ∨ Ceq M.R s x)

theorem def_Ind (i : Nat) : Def M (fun v => Ind M (v i)) :=
  def_and M (def_congr M (fun _ => Iff.rfl) (def_ex M (def_and M (def_mem M 0 (i + 1))
      (def_all M (def_not M (def_mem M 0 1))))))
    (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (i + 1))
      (def_ex M (def_and M (def_mem M 0 (i + 2)) (def_all M (def_iff M (def_mem M 0 1)
        (def_or M (def_mem M 0 2) (def_ceq M 0 2)))))))))

/-- ω: the members of an inductive set lying in every inductive set -/
theorem omega_exists : ∃ w, Ind M w ∧ (∀ n, In M n w → ∀ c, Ind M c → In M n c) :=
  match inf_ex M with
  | ⟨c0, hc0⟩ =>
    let P : (Nat → M.D) → Prop := fun v => ∀ c, Ind M c → In M (v 0) c
    have hP : Def M P := def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_Ind M 0) (def_mem M 1 0)))
    match sep M hP (fun _ => M.d0) c0 with
    | ⟨w, hw⟩ => ⟨w, ⟨match hc0.1 with
        | ⟨e, he, hne⟩ => ⟨e, (hw e).2 ⟨he, fun _ hc => match hc.1 with
            | ⟨_, he', hne'⟩ => mem_ceq_l M (fun s => ⟨fun h => (hne' s h).elim, fun h => (hne s h).elim⟩) he'⟩, hne⟩,
      fun x hx => match (hw x).1 hx with
        | ⟨hxc, hxall⟩ => match hc0.2 x hxc with
          | ⟨y, hy, hys⟩ => ⟨y, (hw y).2 ⟨hy, fun c hc => match hc.2 x (hxall c hc) with
              | ⟨_, hy', hys'⟩ => mem_ceq_l M (fun s => (hys' s).trans (hys s).symm) hy'⟩, hys⟩⟩,
      fun n hn c hc => ((hw n).1 hn).2 c hc⟩

/-- ω is an ordinal -/
theorem omega_ord {w : M.D} (hw : Ind M w) (hmin : ∀ n, In M n w → ∀ c, Ind M c → In M n c) : Ord M w :=
  let P : (Nat → M.D) → Prop := fun v => Ord M (v 0) ∧ ∀ m, In M m (v 0) → In M m (v 1)
  have hP : Def M P := def_and M (def_Ord M 0) (def_congr M (fun _ => Iff.rfl)
    (def_all M (def_imp M (def_mem M 0 1) (def_mem M 0 2))))
  match sep M hP (fun _ => w) w with
  | ⟨T, hT⟩ =>
    have h0 : ∃ e, In M e T ∧ ∀ s, ¬ In M s e := match hw.1 with
      | ⟨e, he, hne⟩ =>
        have hord : Ord M e := ⟨fun y _ hy => (hne y hy).elim, fun y hy => (hne y hy).elim⟩
        ⟨e, (hT e).2 ⟨he, hord, fun m hm => (hne m hm).elim⟩, hne⟩
    have hind : Ind M T :=
      ⟨h0,
       fun x hx => match (hT x).1 hx with
        | ⟨hxw, hxo, hxs⟩ => match hw.2 x hxw with
          | ⟨y, hy, hys⟩ => ⟨y, (hT y).2 ⟨hy, ord_succ M hxo hys, fun m hm => ((hys m).1 hm).elim (hxs m)
              (fun e => mem_ceq_l M (ceq_symm M.R e) hxw)⟩, hys⟩⟩
    have allT : ∀ n, In M n w → Ord M n ∧ ∀ m, In M m n → In M m w := fun n hn =>
      ((hT n).1 (hmin n hn T hind)).2
    ⟨fun y z hy hz => (allT y hy).2 z hz, fun y hy => (allT y hy).1.1⟩

end IZ

end Found

#print axioms Found.IZ.tvG
#print axioms Found.IZ.def_Ind
#print axioms Found.IZ.omega_exists
#print axioms Found.IZ.omega_ord
#print axioms Found.IZ.CG_ext
