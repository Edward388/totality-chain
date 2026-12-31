/-
  lib/AHoleGen.lean — T46 shared library (generic exhaustive certificates with holes):
    Data       a box type β with membership inB : X → β → Prop, a property P of points,
               leaves  leafOK b a = true  ⇒  no point of b has P            (leaf_sound)
               splits  split b d = some (b₁, b₂)  ⇒  b ⊆ b₁ ∪ b₂ on P        (split_sound)
               steps   step b e = some b′  ⇒  b ⊆ b′ on P                     (step_sound)
               holes   a Boolean box equality, sound                          (eqB_sound)
    GCert      leaf / hole / split / step trees
    checkG     the Boolean check against a hole list Hs
    checkG_sound   checkG Hs b c = true, P x, x ∈ b  ⇒  x lies in a box of Hs
    none_of_check  with Hs = []: no point of b has P
    split_ok, step_ok, leaf_ok, hole_ok   composition (children checked in separate modules)
  Example: no natural number x ≤ 100 has x * x = 50 (intervals, split at midpoints).
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibAHoleGen

theorem and_split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x with
  | true => exact ⟨rfl, h⟩
  | false => exact Bool.noConfusion h

theorem or_split {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

/-- The data of a certificate system. -/
structure Sys (X β α σ τ : Type) where
  inB : X → β → Prop
  P : X → Prop
  leafOK : β → α → Bool
  split : β → σ → Option (β × β)
  step : β → τ → Option β
  eqB : β → β → Bool
  leaf_sound : ∀ b a x, leafOK b a = true → P x → inB x b → False
  split_sound : ∀ b d b₁ b₂ x, split b d = some (b₁, b₂) → P x → inB x b → inB x b₁ ∨ inB x b₂
  step_sound : ∀ b e b' x, step b e = some b' → P x → inB x b → inB x b'
  eqB_sound : ∀ a b, eqB a b = true → a = b

inductive GCert (α σ τ : Type) where
  | leaf (a : α)
  | hole
  | split (d : σ) (l r : GCert α σ τ)
  | step (e : τ) (c : GCert α σ τ)

variable {X β α σ τ : Type}

def memB (S : Sys X β α σ τ) (b : β) : List β → Bool
  | [] => false
  | h :: Hs => S.eqB b h || memB S b Hs

def anyB (S : Sys X β α σ τ) (x : X) : List β → Prop
  | [] => False
  | h :: Hs => S.inB x h ∨ anyB S x Hs

def splitC (S : Sys X β α σ τ) (_Hs : List β) (b : β) (d : σ) (fl fr : β → Bool) : Bool :=
  match S.split b d with
  | some (b₁, b₂) => fl b₁ && fr b₂
  | none => false

def stepC (S : Sys X β α σ τ) (b : β) (e : τ) (f : β → Bool) : Bool :=
  match S.step b e with
  | some b' => f b'
  | none => false

def checkG (S : Sys X β α σ τ) (Hs : List β) : β → GCert α σ τ → Bool
  | b, GCert.leaf a => S.leafOK b a
  | b, GCert.hole => memB S b Hs
  | b, GCert.split d l r => splitC S Hs b d (fun b₁ => checkG S Hs b₁ l) (fun b₂ => checkG S Hs b₂ r)
  | b, GCert.step e c => stepC S b e (fun b' => checkG S Hs b' c)

theorem memB_any (S : Sys X β α σ τ) (x : X) (b : β) (hb : S.inB x b) : ∀ Hs, memB S b Hs = true → anyB S x Hs
  | [], h => Bool.noConfusion h
  | H :: Hs, h => by
    cases or_split h with
    | inl e => rw [← S.eqB_sound b H e]; exact Or.inl hb
    | inr e => exact Or.inr (memB_any S x b hb Hs e)

theorem splitC_spec (S : Sys X β α σ τ) (Hs : List β) (b : β) (d : σ) (fl fr : β → Bool)
    (h : splitC S Hs b d fl fr = true) : ∃ b₁ b₂, S.split b d = some (b₁, b₂) ∧ fl b₁ = true ∧ fr b₂ = true := by
  unfold splitC at h
  cases hs : S.split b d with
  | none => rw [hs] at h; exact Bool.noConfusion h
  | some p =>
    cases p with
    | mk b₁ b₂ =>
      rw [hs] at h
      obtain ⟨h1, h2⟩ := and_split h
      exact ⟨b₁, b₂, rfl, h1, h2⟩

theorem stepC_spec (S : Sys X β α σ τ) (b : β) (e : τ) (f : β → Bool)
    (h : stepC S b e f = true) : ∃ b', S.step b e = some b' ∧ f b' = true := by
  unfold stepC at h
  cases hs : S.step b e with
  | none => rw [hs] at h; exact Bool.noConfusion h
  | some b' => rw [hs] at h; exact ⟨b', rfl, h⟩

/-- **Soundness: a checked certificate puts every point of the box with property P into a hole box.** -/
theorem checkG_sound (S : Sys X β α σ τ) (Hs : List β) (x : X) (hP : S.P x) :
    ∀ (c : GCert α σ τ) (b : β), checkG S Hs b c = true → S.inB x b → anyB S x Hs := by
  intro c
  induction c with
  | leaf a => intro b h hb; exact (S.leaf_sound b a x h hP hb).elim
  | hole => intro b h hb; exact memB_any S x b hb Hs h
  | split d l r ihl ihr =>
    intro b h hb
    obtain ⟨b₁, b₂, hs, h1, h2⟩ := splitC_spec S Hs b d _ _ h
    cases S.split_sound b d b₁ b₂ x hs hP hb with
    | inl e => exact ihl b₁ h1 e
    | inr e => exact ihr b₂ h2 e
  | step e c ih =>
    intro b h hb
    obtain ⟨b', hs, h1⟩ := stepC_spec S b e _ h
    exact ih b' h1 (S.step_sound b e b' x hs hP hb)

/-- **Without holes: no point of the box has property P.** -/
theorem none_of_check (S : Sys X β α σ τ) (b : β) (c : GCert α σ τ) (h : checkG S [] b c = true)
    (x : X) (hb : S.inB x b) (hP : S.P x) : False :=
  checkG_sound S [] x hP c b h hb

/-! ### Composition (each child checked in its own module) -/

theorem leaf_ok {S : Sys X β α σ τ} {Hs : List β} {b : β} {a : α} (h : S.leafOK b a = true) :
    checkG S Hs b (GCert.leaf a) = true := h

theorem hole_ok {S : Sys X β α σ τ} {Hs : List β} {b : β} (h : memB S b Hs = true) :
    checkG S Hs b GCert.hole = true := h

theorem split_ok {S : Sys X β α σ τ} {Hs : List β} {b b₁ b₂ : β} {d : σ} {l r : GCert α σ τ}
    (hs : S.split b d = some (b₁, b₂)) (h1 : checkG S Hs b₁ l = true) (h2 : checkG S Hs b₂ r = true) :
    checkG S Hs b (GCert.split d l r) = true := by
  show splitC S Hs b d (fun b₁ => checkG S Hs b₁ l) (fun b₂ => checkG S Hs b₂ r) = true
  unfold splitC
  rw [hs]
  show (checkG S Hs b₁ l && checkG S Hs b₂ r) = true
  rw [h1, h2]; rfl

theorem step_ok {S : Sys X β α σ τ} {Hs : List β} {b b' : β} {e : τ} {c : GCert α σ τ}
    (hs : S.step b e = some b') (h1 : checkG S Hs b' c = true) :
    checkG S Hs b (GCert.step e c) = true := by
  show stepC S b e (fun b' => checkG S Hs b' c) = true
  unfold stepC
  rw [hs]
  exact h1

/-! ### Example: intervals of naturals, P x := x * x = 50 -/

/-- Leaves: 0 = singleton with lo·lo ≠ 50; 1 = lo·lo > 50 (squares only grow); 2 = hi·hi < 50. -/
def ivLeaf (b : Nat × Nat) (a : Nat) : Bool :=
  match a with
  | 0 => Nat.beq b.1 b.2 && !(Nat.beq (b.1 * b.1) 50)
  | 1 => Nat.blt 50 (b.1 * b.1)
  | _ => Nat.blt (b.2 * b.2) 50

def ivSplit (b : Nat × Nat) (m : Nat) : Option ((Nat × Nat) × (Nat × Nat)) := some ((b.1, m), (m + 1, b.2))

def ivStep (b : Nat × Nat) (_ : Unit) : Option (Nat × Nat) := some b

def ivEq (a b : Nat × Nat) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2 b.2

theorem ivEq_sound (a b : Nat × Nat) (h : ivEq a b = true) : a = b := by
  obtain ⟨h1, h2⟩ := and_split h
  cases a with
  | mk a1 a2 => cases b with
    | mk b1 b2 =>
      have e1 : a1 = b1 := Nat.eq_of_beq_eq_true h1
      have e2 : a2 = b2 := Nat.eq_of_beq_eq_true h2
      rw [e1, e2]

theorem sq_le {a b : Nat} (h : a ≤ b) : a * a ≤ b * b := Nat.mul_le_mul h h

theorem ivLeaf_sound (b : Nat × Nat) (a x : Nat) (h : ivLeaf b a = true) (hP : x * x = 50)
    (hb : b.1 ≤ x ∧ x ≤ b.2) : False := by
  match a, h with
  | 0, h =>
    obtain ⟨h1, h2⟩ := and_split h
    have e : b.1 = b.2 := Nat.eq_of_beq_eq_true h1
    have ex : x = b.1 := Nat.le_antisymm (e ▸ hb.2) hb.1
    have hne : Nat.beq (b.1 * b.1) 50 = false := by
      cases hq : Nat.beq (b.1 * b.1) 50 with
      | false => rfl
      | true => rw [hq] at h2; exact Bool.noConfusion h2
    rw [ex] at hP
    exact Nat.ne_of_beq_eq_false hne hP
  | 1, h =>
    have hl : 50 < b.1 * b.1 := Nat.le_of_ble_eq_true h
    have := sq_le hb.1
    rw [hP] at this
    exact Nat.lt_irrefl 50 (Nat.lt_of_lt_of_le hl this)
  | k + 2, h =>
    have hl : b.2 * b.2 < 50 := Nat.le_of_ble_eq_true h
    have := sq_le hb.2
    rw [hP] at this
    exact Nat.lt_irrefl 50 (Nat.lt_of_le_of_lt this hl)

def ivSys : Sys Nat (Nat × Nat) Nat Nat Unit where
  inB x b := b.1 ≤ x ∧ x ≤ b.2
  P x := x * x = 50
  leafOK := ivLeaf
  split := ivSplit
  step := ivStep
  eqB := ivEq
  leaf_sound := ivLeaf_sound
  split_sound := by
    intro b d b₁ b₂ x hs _ hb
    cases hs
    cases Nat.lt_or_ge d x with
    | inl h => exact Or.inr ⟨h, hb.2⟩
    | inr h => exact Or.inl ⟨hb.1, h⟩
  step_sound := by
    intro b e b' x hs _ hb
    cases hs
    exact hb
  eqB_sound := ivEq_sound

/-- [0, 100]: below 7 (hi² < 50), the singleton 7 (49 ≠ 50), from 8 on (lo² > 50). -/
def ivCert : GCert Nat Nat Unit :=
  GCert.split 6 (GCert.leaf 2) (GCert.split 7 (GCert.leaf 0) (GCert.step () (GCert.leaf 1)))

theorem ivCert_ok : checkG ivSys [] (0, 100) ivCert = true := by decide

theorem no_sqrt50 (x : Nat) (hx : x ≤ 100) (h : x * x = 50) : False :=
  none_of_check ivSys (0, 100) ivCert ivCert_ok x ⟨Nat.zero_le x, hx⟩ h

/-- With a hole: everything in [0, 100] with x² = 50 lies in [7, 7] (the hole), checked without leaf 0. -/
theorem iv_hole : checkG ivSys [(7, 7)] (0, 100)
    (GCert.split 6 (GCert.leaf 2) (GCert.split 7 GCert.hole (GCert.leaf 1))) = true := by decide

end LibAHoleGen

#print axioms LibAHoleGen.memB_any
#print axioms LibAHoleGen.splitC_spec
#print axioms LibAHoleGen.stepC_spec
#print axioms LibAHoleGen.checkG_sound
#print axioms LibAHoleGen.none_of_check
#print axioms LibAHoleGen.leaf_ok
#print axioms LibAHoleGen.hole_ok
#print axioms LibAHoleGen.split_ok
#print axioms LibAHoleGen.step_ok
#print axioms LibAHoleGen.ivEq_sound
#print axioms LibAHoleGen.ivLeaf_sound
#print axioms LibAHoleGen.ivCert_ok
#print axioms LibAHoleGen.no_sqrt50
#print axioms LibAHoleGen.iv_hole

#print axioms LibAHoleGen.and_split
#print axioms LibAHoleGen.or_split
#print axioms LibAHoleGen.sq_le
