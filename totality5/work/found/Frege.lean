/-
  T211. found/Frege — Frege and neo-logicism as a point of the chart: a
  domain D (a type), concepts D → Prop (the power/Ω operation), and an
  abstraction operator (concepts → objects) constrained by
  * Basic Law V: ext F = ext G ↔ ∀ x, F x ↔ G x — inconsistent (Russell's
    paradox), equivalently: ext would invert the map D → Ω^D, against
    Cantor's diagonal (the line to Lawvere's fixed-point theorem);
  * Hume's principle: # F = # G ↔ F and G are equinumerous (a bijective
    relation between them) — the neo-logicist base.  From HP: 0 := #(empty)
    is not a successor, numbers of equinumerous concepts agree, and the
    predecessor relation of Frege's definition is stated.  Frege's theorem
    (all Peano axioms from HP in second-order logic) is a theorem inside this
    point (out of scope).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Frege

/-! ## Basic Law V -/

/-- an extension operator satisfying Basic Law V -/
structure BLV (D : Type) where
  ext : (D → Prop) → D
  law : ∀ F G : D → Prop, ext F = ext G ↔ ∀ x, (F x ↔ G x)

/-- Russell's paradox: Basic Law V is inconsistent -/
theorem russell {D : Type} (B : BLV D) : False :=
  let R : D → Prop := fun x => ∃ F : D → Prop, x = B.ext F ∧ ¬ F x
  have nR : ¬ R (B.ext R) := fun ⟨F, e, nF⟩ => nF (((B.law R F).1 e (B.ext R)).1 ⟨F, e, nF⟩)
  nR ⟨R, rfl, nR⟩

/-- Cantor's diagonal: no map D → (D → Prop) is onto up to ↔ -/
theorem cantor {D : Type} (r : D → D → Prop) : ¬ ∀ F : D → Prop, ∃ d, ∀ x, (r d x ↔ F x) :=
  fun h => match h (fun x => ¬ r x x) with
  | ⟨d, hd⟩ =>
    have n : ¬ r d d := fun hr => (hd d).1 hr hr
    n ((hd d).2 n)

/-- the line to Cantor (and Lawvere's fixed-point theorem): Basic Law V makes
  membership in extensions onto -/
theorem blv_onto {D : Type} (B : BLV D) : ∀ F : D → Prop, ∃ d, ∀ x,
    ((∃ G : D → Prop, d = B.ext G ∧ G x) ↔ F x) :=
  fun F => ⟨B.ext F, fun x =>
    ⟨fun ⟨G, e, hG⟩ => ((B.law F G).1 e x).2 hG, fun hF => ⟨F, rfl, hF⟩⟩⟩

theorem russell' {D : Type} (B : BLV D) : False :=
  cantor (fun d x => ∃ G : D → Prop, d = B.ext G ∧ G x) (blv_onto B)

/-! ## Hume's principle -/

/-- equinumerosity: a relation that is a bijection between F and G -/
def Eqn {D : Type} (F G : D → Prop) : Prop :=
  ∃ R : D → D → Prop,
    (∀ x, F x → ∃ y, G y ∧ R x y) ∧ (∀ y, G y → ∃ x, F x ∧ R x y) ∧
    (∀ x y y', F x → R x y → R x y' → y = y') ∧ (∀ x x' y, G y → R x y → R x' y → x = x') ∧
    (∀ x y, R x y → F x ∧ G y)

theorem eqn_refl {D : Type} (F : D → Prop) : Eqn F F :=
  ⟨fun x y => F x ∧ x = y, fun x hx => ⟨x, hx, hx, rfl⟩, fun y hy => ⟨y, hy, hy, rfl⟩,
    fun _ _ _ _ h h' => h.2.symm.trans h'.2, fun _ _ _ _ h h' => h.2.trans h'.2.symm,
    fun _ _ h => ⟨h.1, h.2 ▸ h.1⟩⟩

theorem eqn_symm {D : Type} {F G : D → Prop} (h : Eqn F G) : Eqn G F :=
  match h with
  | ⟨R, t, s, f, i, d⟩ => ⟨fun y x => R x y, s, t, fun y x x' hy h1 h2 => i x x' y hy h1 h2,
      fun y y' x hx h1 h2 => f x y y' hx h1 h2, fun y x h => ⟨(d x y h).2, (d x y h).1⟩⟩

/-- a number operator satisfying Hume's principle -/
structure HP (D : Type) where
  num : (D → Prop) → D
  law : ∀ F G : D → Prop, num F = num G ↔ Eqn F G

variable {D : Type} (H : HP D)

/-- zero: the number of the empty concept -/
def zero : D := H.num (fun _ => False)

/-- Frege's predecessor: m immediately precedes n -/
def Pred (m n : D) : Prop :=
  ∃ (F : D → Prop) (y : D), F y ∧ n = H.num F ∧ m = H.num (fun x => F x ∧ x ≠ y)

/-- natural numbers: zero and its successors under the ancestral -/
def IsNat (n : D) : Prop :=
  ∀ P : D → Prop, P (zero H) → (∀ a b, P a → Pred H a b → P b) → P n

/-- zero is not a successor -/
theorem zero_not_succ (m : D) : ¬ Pred H m (zero H) :=
  fun ⟨F, y, hy, e, _⟩ => match (H.law F (fun _ => False)).1 e.symm with
    | ⟨_, t, _, _, _, _⟩ => match t y hy with
      | ⟨_, f, _⟩ => f

theorem zero_nat : IsNat H (zero H) := fun _ h0 _ => h0

/-- the successor of a natural number is natural -/
theorem nat_succ {m n : D} (hm : IsNat H m) (hp : Pred H m n) : IsNat H n :=
  fun P h0 hs => hs m n (hm P h0 hs) hp

/-- induction over the natural numbers -/
theorem nat_ind (P : D → Prop) (h0 : P (zero H)) (hs : ∀ a b, IsNat H a → P a → Pred H a b → P b) :
    ∀ n, IsNat H n → P n :=
  fun _ hn => (hn (fun x => IsNat H x ∧ P x) ⟨zero_nat H, h0⟩
    (fun a b ⟨na, pa⟩ hp => ⟨nat_succ H na hp, hs a b na pa hp⟩)).2

/-- equinumerous concepts have the same number -/
theorem num_eq {F G : D → Prop} (h : Eqn F G) : H.num F = H.num G := (H.law F G).2 h

/-- the number of a concept that holds of something is not zero -/
theorem num_ne_zero {F : D → Prop} {y : D} (hy : F y) : H.num F ≠ zero H :=
  fun e => match (H.law F (fun _ => False)).1 e with
    | ⟨_, t, _, _, _, _⟩ => match t y hy with
      | ⟨_, f, _⟩ => f

end Frege

end Found

#print axioms Found.Frege.russell
#print axioms Found.Frege.cantor
#print axioms Found.Frege.blv_onto
#print axioms Found.Frege.russell'
#print axioms Found.Frege.eqn_refl
#print axioms Found.Frege.eqn_symm
#print axioms Found.Frege.zero_not_succ
#print axioms Found.Frege.nat_succ
#print axioms Found.Frege.nat_ind
#print axioms Found.Frege.num_eq
#print axioms Found.Frege.num_ne_zero
#print axioms Found.Frege.zero_nat
