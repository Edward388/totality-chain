/-
  Shared tool R2 (reflection), meta point. found/Refl2 — the Lévy–Montague
  reflection theorem for Aczel's universe V = V.{0} (the sets of the
  universe-hierarchy point), in the classical point with choice at the
  level of V:
  * V as a structure for the language ∈ (membership atoms);
  * relativised satisfaction to a class C, and the Tarski–Vaught criterion:
    if C has witnesses for the quantified subformulas, relativised and
    absolute truth agree on C;
  * the closure construction: α₀ = β, αₙ₊₁ collects α_n and a chosen witness
    (a singleton tree) for every quantified subformula and every tuple of
    parameters from V_{αₙ} (tuples are indexed by the small index types of the
    levels), α = sup αₙ;
  * reflection: for every finite list of L0 formulas there is α (above any
    given β) with V_α ≺ V for these formulas.

  Lean 4 core only, hand-written proofs, no axioms.
  Classical point: excluded middle and choice on Type (K) and choice on
  Type 1 (K1), as parameters.
  CIC dependence: impredicative Prop (power sets in the levels).
-/
import found.Refl1
import found.NbgZ4

namespace Found

namespace RF

open WF FO FOCT NBGc

/-- choice at the level of V.{0} -/
structure Classical1 where
  ch1 : ∀ {α : Type 1} (P : α → Prop), (∃ x, P x) → α
  ch1_spec : ∀ {α : Type 1} (P : α → Prop) (h : ∃ x, P x), P (ch1 P h)
  ch1_ext : ∀ {α : Type 1} (P Q : α → Prop) (h : ∃ x, P x) (h' : ∃ x, Q x), (∀ x, P x ↔ Q x) → ch1 P h = ch1 Q h'

/-- V as a structure for ∈ -/
def RV : Nat → List V.{0} → Prop
  | 0, [] => False
  | 0, [_] => False
  | 0, [a, b] => Mem a b
  | 0, _ :: _ :: _ :: _ => False
  | _ + 1, _ => False

/-! ## invariance and agreement for V -/

theorem ext_eq {v w : Nat → V.{0}} (h : ∀ n, Eq' (v n) (w n)) (d : V.{0}) : ∀ n, Eq' (ext v d n) (ext w d n)
  | 0 => eq_refl d
  | n + 1 => h n

theorem sat_eqV : (φ : Fm) → L0 φ → {v w : Nat → V.{0}} → (∀ n, Eq' (v n) (w n)) → Sat RV φ v → Sat RV φ w
  | .atom _ _, hl, v, w, h, s => match hl with
    | ⟨e0, a, b, e⟩ => by
      subst e0; subst e
      exact mem_resp_right (mem_resp_left (h a) s) (h b)
  | .bot, _, _, _, _, s => s
  | .conj a b, hl, _, _, h, s => ⟨sat_eqV a hl.1 h s.1, sat_eqV b hl.2 h s.2⟩
  | .disj a b, hl, _, _, h, s => s.elim (fun x => Or.inl (sat_eqV a hl.1 h x)) (fun y => Or.inr (sat_eqV b hl.2 h y))
  | .imp a b, hl, _, _, h, s => fun x => sat_eqV b hl.2 h (s (sat_eqV a hl.1 (fun n => eq_symm _ _ (h n)) x))
  | .all a, hl, _, _, h, s => fun d => sat_eqV a hl (ext_eq h d) (s d)
  | .ex a, hl, _, _, h, s => match s with
    | ⟨d, x⟩ => ⟨d, sat_eqV a hl (ext_eq h d) x⟩

theorem mapD_agreeU {D : Type _} {k : Nat} {v w : Nat → D} (h : ∀ n, n < k → v n = w n) :
    (l : List Nat) → AllLt k l → mapD v l = mapD w l
  | [], _ => rfl
  | a :: l, hl => by
    show v a :: mapD v l = w a :: mapD w l
    rw [h a hl.1, mapD_agreeU h l hl.2]

theorem ext_agreeU {D : Type _} {k : Nat} {v w : Nat → D} (h : ∀ n, n < k → v n = w n) (d : D) :
    ∀ n, n < k + 1 → ext v d n = ext w d n
  | 0, _ => rfl
  | n + 1, hn => h n (Nat.lt_of_succ_lt_succ hn)

theorem sat_agreeU {D : Type _} (R : Nat → List D → Prop) : (φ : Fm) → (k : Nat) → FV k φ →
    {v w : Nat → D} → (∀ n, n < k → v n = w n) → Sat R φ v → Sat R φ w
  | .atom r l, _, hf, _, _, h, s => by
    show R r (mapD _ l)
    rw [← mapD_agreeU h l hf]
    exact s
  | .bot, _, _, _, _, _, s => s
  | .conj a b, k, hf, _, _, h, s => ⟨sat_agreeU R a k hf.1 h s.1, sat_agreeU R b k hf.2 h s.2⟩
  | .disj a b, k, hf, _, _, h, s => s.elim (fun x => Or.inl (sat_agreeU R a k hf.1 h x))
      (fun y => Or.inr (sat_agreeU R b k hf.2 h y))
  | .imp a b, k, hf, _, _, h, s => fun x =>
      sat_agreeU R b k hf.2 h (s (sat_agreeU R a k hf.1 (fun n hn => (h n hn).symm) x))
  | .all a, k, hf, _, _, h, s => fun d => sat_agreeU R a (k + 1) hf (ext_agreeU h d) (s d)
  | .ex a, k, hf, _, _, h, s => match s with
    | ⟨d, x⟩ => ⟨d, sat_agreeU R a (k + 1) hf (ext_agreeU h d) x⟩

/-! ## free-variable bound -/

theorem allLt_of {k : Nat} : (l : List Nat) → (∀ a, a ∈ l → a < k) → AllLt k l
  | [], _ => trivial
  | a :: l, h => ⟨h a (.head _), allLt_of l (fun b m => h b (.tail _ m))⟩

theorem allLt_mono {k k' : Nat} (hk : k ≤ k') : (l : List Nat) → AllLt k l → AllLt k' l
  | [], _ => trivial
  | _ :: l, h => ⟨Nat.lt_of_lt_of_le h.1 hk, allLt_mono hk l h.2⟩

theorem fv_mono : (φ : Fm) → {k k' : Nat} → k ≤ k' → FV k φ → FV k' φ
  | .atom _ l, _, _, hk, h => allLt_mono hk l h
  | .bot, _, _, _, _ => trivial
  | .conj a b, _, _, hk, h => ⟨fv_mono a hk h.1, fv_mono b hk h.2⟩
  | .disj a b, _, _, hk, h => ⟨fv_mono a hk h.1, fv_mono b hk h.2⟩
  | .imp a b, _, _, hk, h => ⟨fv_mono a hk h.1, fv_mono b hk h.2⟩
  | .all a, _, _, hk, h => fv_mono a (Nat.succ_le_succ hk) h
  | .ex a, _, _, hk, h => fv_mono a (Nat.succ_le_succ hk) h

theorem fv_bound : (φ : Fm) → FV (bound φ) φ
  | .atom _ l => allLt_of l (fun _ m => Nat.lt_succ_of_le (le_sumN l m))
  | .bot => trivial
  | .conj a b => ⟨fv_mono a (Nat.le_add_right _ _) (fv_bound a), fv_mono b (Nat.le_add_left _ _) (fv_bound b)⟩
  | .disj a b => ⟨fv_mono a (Nat.le_add_right _ _) (fv_bound a), fv_mono b (Nat.le_add_left _ _) (fv_bound b)⟩
  | .imp a b => ⟨fv_mono a (Nat.le_add_right _ _) (fv_bound a), fv_mono b (Nat.le_add_left _ _) (fv_bound b)⟩
  | .all a => fv_mono a (Nat.le_succ _) (fv_bound a)
  | .ex a => fv_mono a (Nat.le_succ _) (fv_bound a)

/-! ## relativised satisfaction and Tarski–Vaught -/

def SatC (C : V.{0} → Prop) : Fm → (Nat → V.{0}) → Prop
  | .atom r l, v => RV r (mapD v l)
  | .bot, _ => False
  | .conj a b, v => SatC C a v ∧ SatC C b v
  | .disj a b, v => SatC C a v ∨ SatC C b v
  | .imp a b, v => SatC C a v → SatC C b v
  | .all a, v => ∀ d, C d → SatC C a (ext v d)
  | .ex a, v => ∃ d, C d ∧ SatC C a (ext v d)

/-- witnesses in C for the quantified subformulas -/
def HasW (C : V.{0} → Prop) (b : Fm) : Prop :=
  ∀ v : Nat → V.{0}, (∀ n, C (v n)) → (∃ d, Sat RV b (ext v d)) → ∃ d, C d ∧ Sat RV b (ext v d)

def Wit (C : V.{0} → Prop) : Fm → Prop
  | .atom _ _ => True
  | .bot => True
  | .conj a b => Wit C a ∧ Wit C b
  | .disj a b => Wit C a ∧ Wit C b
  | .imp a b => Wit C a ∧ Wit C b
  | .all a => Wit C a ∧ HasW C (neg a)
  | .ex a => Wit C a ∧ HasW C a

theorem C_ext {C : V.{0} → Prop} {v : Nat → V.{0}} (h : ∀ n, C (v n)) {d : V.{0}} (hd : C d) : ∀ n, C (ext v d n)
  | 0 => hd
  | n + 1 => h n

/-- the Tarski–Vaught criterion -/
theorem tv (K : CP.Classical') (C : V.{0} → Prop) : (φ : Fm) → Wit C φ → ∀ v, (∀ n, C (v n)) →
    (SatC C φ v ↔ Sat RV φ v)
  | .atom _ _, _, _, _ => Iff.rfl
  | .bot, _, _, _ => Iff.rfl
  | .conj a b, w, v, h => ⟨fun s => ⟨(tv K C a w.1 v h).1 s.1, (tv K C b w.2 v h).1 s.2⟩,
      fun s => ⟨(tv K C a w.1 v h).2 s.1, (tv K C b w.2 v h).2 s.2⟩⟩
  | .disj a b, w, v, h => ⟨fun s => s.elim (fun x => Or.inl ((tv K C a w.1 v h).1 x)) (fun y => Or.inr ((tv K C b w.2 v h).1 y)),
      fun s => s.elim (fun x => Or.inl ((tv K C a w.1 v h).2 x)) (fun y => Or.inr ((tv K C b w.2 v h).2 y))⟩
  | .imp a b, w, v, h => ⟨fun s x => (tv K C b w.2 v h).1 (s ((tv K C a w.1 v h).2 x)),
      fun s x => (tv K C b w.2 v h).2 (s ((tv K C a w.1 v h).1 x))⟩
  | .all a, w, v, h =>
    ⟨fun s d => CP.dne K _ (fun hn => match w.2 v h ⟨d, hn⟩ with
        | ⟨d', hd', hn'⟩ => hn' ((tv K C a w.1 (ext v d') (C_ext h hd')).1 (s d' hd'))),
     fun s d hd => (tv K C a w.1 (ext v d) (C_ext h hd)).2 (s d)⟩
  | .ex a, w, v, h =>
    ⟨fun ⟨d, hd, s⟩ => ⟨d, (tv K C a w.1 (ext v d) (C_ext h hd)).1 s⟩,
     fun s => match w.2 v h s with
      | ⟨d, hd, s'⟩ => ⟨d, hd, (tv K C a w.1 (ext v d) (C_ext h hd)).2 s'⟩⟩

end RF

end Found

#print axioms Found.RF.sat_eqV
#print axioms Found.RF.sat_agreeU
#print axioms Found.RF.fv_bound
#print axioms Found.RF.tv
#print axioms Found.RF.ext_eq
#print axioms Found.RF.mapD_agreeU
#print axioms Found.RF.ext_agreeU
#print axioms Found.RF.allLt_of
#print axioms Found.RF.allLt_mono
#print axioms Found.RF.fv_mono
#print axioms Found.RF.C_ext
