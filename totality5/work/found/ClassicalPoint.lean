/-
  T106 (b), slice 1. found/ClassicalPoint — the classical point of the
  truth-value coordinate (Boolean + choice), taken as hypotheses, never as
  Lean's built-in axioms: excluded middle `lem` and a choice operator
  `ch` with its specification.  Inside this point:
  * every proposition gets a Boolean decision (via ch), double-negation
    elimination;
  * Cantor–Schröder–Bernstein: injections both ways give a bijection
    (the first cardinal tool needed for Holmes' NF model).
  #print axioms stays empty: lem and ch are ordinary variables.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace CP

structure Classical' where
  lem : ∀ p : Prop, p ∨ ¬ p
  ch : ∀ {α : Type} (P : α → Prop), (∃ x, P x) → α
  ch_spec : ∀ {α : Type} (P : α → Prop) (h : ∃ x, P x), P (ch P h)
  /-- the choice operator is extensional (Hilbert's ε with extensionality) -/
  ch_ext : ∀ {α : Type} (P Q : α → Prop) (h : ∃ x, P x) (h' : ∃ x, Q x), (∀ x, P x ↔ Q x) → ch P h = ch Q h'

variable (K : Classical')

include K in
theorem dne (p : Prop) (h : ¬ ¬ p) : p := (K.lem p).elim id (fun n => (h n).elim)

/-- a Boolean decision for every proposition -/
def dec (p : Prop) : Bool :=
  K.ch (fun b : Bool => (b = true ↔ p))
    ((K.lem p).elim (fun hp => ⟨true, ⟨fun _ => hp, fun _ => rfl⟩⟩)
      (fun hn => ⟨false, ⟨fun e => Bool.noConfusion e, fun hp => (hn hp).elim⟩⟩))

theorem dec_spec (p : Prop) : dec K p = true ↔ p :=
  K.ch_spec (fun b : Bool => (b = true ↔ p)) _

/-! ## Cantor–Schröder–Bernstein -/

variable {α β : Type} (f : α → β) (g : β → α)
  (hf : ∀ x y, f x = f y → x = y) (hg : ∀ x y, g x = g y → x = y)

def iter (n : Nat) (a : α) : α := match n with
  | 0 => a
  | k + 1 => g (f (iter k a))

/-- the classical CSB set C = ⋃ₙ (g∘f)ⁿ (α ∖ g(β)) -/
def InC (a : α) : Prop := ∃ n a0, (¬ ∃ b, g b = a0) ∧ iter f g n a0 = a

include K in
theorem not_inC_range (a : α) (h : ¬ InC f g a) : ∃ b, g b = a :=
  dne K _ (fun hn => h ⟨0, a, hn, rfl⟩)

def Pcsb (a : α) (b : β) : Prop := (InC f g a ∧ b = f a) ∨ (¬ InC f g a ∧ g b = a)

include K in
theorem pcsb_ex (a : α) : ∃ b, Pcsb f g a b :=
  (K.lem (InC f g a)).elim (fun hc => ⟨f a, Or.inl ⟨hc, rfl⟩⟩)
    (fun hn => match not_inC_range K f g a hn with
      | ⟨b, hb⟩ => ⟨b, Or.inr ⟨hn, hb⟩⟩)

/-- the Cantor–Schröder–Bernstein map: f on C, g⁻¹ outside C -/
def csb (a : α) : β := K.ch (Pcsb f g a) (pcsb_ex K f g a)

theorem csb_spec (a : α) : Pcsb f g a (csb K f g a) := K.ch_spec (Pcsb f g a) _

include hf in
theorem csb_inj (a a' : α) (h : csb K f g a = csb K f g a') : a = a' := by
  rcases csb_spec K f g a with ⟨c, e⟩ | ⟨c, e⟩ <;> rcases csb_spec K f g a' with ⟨c', e'⟩ | ⟨c', e'⟩
  · exact hf _ _ (e.symm.trans (h.trans e'))
  · exfalso
    apply c'
    match c with
    | ⟨n, a0, hr, hi⟩ => exact ⟨n + 1, a0, hr, by
        show g (f (iter f g n a0)) = a'
        rw [hi, ← e, h, e']⟩
  · exfalso
    apply c
    match c' with
    | ⟨n, a0, hr, hi⟩ => exact ⟨n + 1, a0, hr, by
        show g (f (iter f g n a0)) = a
        rw [hi, ← e', ← h, e]⟩
  · rw [← e, ← e', h]

include hg in
theorem csb_surj (b : β) : ∃ a, csb K f g a = b := by
  rcases csb_spec K f g (g b) with ⟨c, e⟩ | ⟨c, e⟩
  · match c with
    | ⟨0, a0, hr, hi⟩ => exact (hr ⟨b, hi.symm ▸ rfl⟩).elim
    | ⟨k + 1, a0, hr, hi⟩ =>
      have hb : f (iter f g k a0) = b := hg _ _ hi
      refine ⟨iter f g k a0, ?_⟩
      rcases csb_spec K f g (iter f g k a0) with ⟨_, e'⟩ | ⟨c', _⟩
      · rw [e', hb]
      · exact (c' ⟨k, a0, hr, rfl⟩).elim
  · exact ⟨g b, hg _ _ e⟩

/-- a two-sided inverse, so the two types are in bijection -/
def csbInv (b : β) : α := K.ch (fun a => csb K f g a = b) (csb_surj K f g hg b)

theorem csb_inv_right (b : β) : csb K f g (csbInv K f g hg b) = b :=
  K.ch_spec (fun a => csb K f g a = b) (csb_surj K f g hg b)

include hf in
theorem csb_inv_left (a : α) : csbInv K f g hg (csb K f g a) = a :=
  csb_inj K f g hf _ _ (csb_inv_right K f g hg _)

end CP

end Found

#print axioms Found.CP.dec_spec
#print axioms Found.CP.csb_inj
#print axioms Found.CP.csb_surj
#print axioms Found.CP.csb_inv_left
#print axioms Found.CP.csb_inv_right
#print axioms Found.CP.dne
#print axioms Found.CP.not_inC_range
#print axioms Found.CP.pcsb_ex
#print axioms Found.CP.csb_spec
