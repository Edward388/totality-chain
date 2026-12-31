/-
  T106 (a), first half. found/NFJensen — the parameter route to NFU/NF
  (Specker, Jensen): a model of typed set theory TST (levels as predicates on
  one carrier, typed comprehension with quantifiers relativized to levels)
  together with a type-raising automorphism σ (σ maps level n onto level
  n+1, injective, preserves membership) yields, on level 0 with
  x ∈' y := x ∈ σ y, stratified comprehension (NFU / NF comprehension).
  The existence of such a value (Jensen: via a model of Mac Lane set theory
  with an automorphism) is not proved here.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.NF

namespace Found

namespace NFJ

open NF

/-- typed satisfaction: quantified variable n ranges over level t n -/
def satT {M : Type} (E : M → M → Prop) (L : Nat → M → Prop) (t : Nat → Nat) : (Nat → M) → Fm → Prop
  | ρ, .mem i j => E (ρ i) (ρ j)
  | ρ, .eq i j => ρ i = ρ j
  | ρ, .neg a => ¬ satT E L t ρ a
  | ρ, .and a b => satT E L t ρ a ∧ satT E L t ρ b
  | ρ, .all n a => ∀ m, L (t n) m → satT E L t (upd ρ n m) a

structure TSTA where
  M : Type
  E : M → M → Prop
  L : Nat → M → Prop
  σ : M → M
  σL : ∀ n x, L n x → L (n + 1) (σ x)
  σonto : ∀ n y, L (n + 1) y → ∃ x, L n x ∧ σ x = y
  σE : ∀ x y, E x y ↔ E (σ x) (σ y)
  σinj : ∀ x y, σ x = σ y → x = y
  /-- typed comprehension: quantifiers range over the level of their variable -/
  comp : ∀ (φ : Fm) (t : Nat → Nat), Strat t φ → ∀ ρ : Nat → M, (∀ v, L (t v) (ρ v)) →
    ∃ z, L (t 0 + 1) z ∧ ∀ x, L (t 0) x → (E x z ↔ satT E L t (upd ρ 0 x) φ)

theorem ite_t {α : Type} {c : Prop} [inst : Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem ite_f {α : Type} {c : Prop} [inst : Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  cases inst with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

variable (T : TSTA)

def pw (σ : T.M → T.M) : Nat → T.M → T.M
  | 0, x => x
  | k + 1, x => σ (pw σ k x)

theorem pw_L : (k : Nat) → (x : T.M) → T.L 0 x → T.L k (pw T T.σ k x)
  | 0, _, h => h
  | k + 1, x, h => T.σL k _ (pw_L k x h)

theorem pw_onto : (k : Nat) → (y : T.M) → T.L k y → ∃ x, T.L 0 x ∧ pw T T.σ k x = y
  | 0, y, h => ⟨y, h, rfl⟩
  | k + 1, y, h => match T.σonto k y h with
    | ⟨y', hy', e⟩ => match pw_onto k y' hy' with
      | ⟨x, hx, e'⟩ => ⟨x, hx, by show T.σ (pw T T.σ k x) = y; rw [e', e]⟩

theorem pw_E : (k : Nat) → (x y : T.M) → (T.E x y ↔ T.E (pw T T.σ k x) (pw T T.σ k y))
  | 0, _, _ => Iff.rfl
  | k + 1, x, y => (pw_E k x y).trans (T.σE _ _)

theorem pw_shift : (k : Nat) → (y : T.M) → pw T T.σ k (T.σ y) = pw T T.σ (k + 1) y
  | 0, _ => rfl
  | k + 1, y => congrArg T.σ (pw_shift k y)

theorem pw_inj : (k : Nat) → (x y : T.M) → pw T T.σ k x = pw T T.σ k y → x = y
  | 0, _, _, h => h
  | k + 1, x, y, h => pw_inj k x y (T.σinj _ _ h)

/-- the NFU structure on level 0: x ∈' y iff x ∈ σ y, quantifiers over level 0 -/
def satN : (Nat → T.M) → Fm → Prop
  | ρ, .mem i j => T.E (ρ i) (T.σ (ρ j))
  | ρ, .eq i j => ρ i = ρ j
  | ρ, .neg a => ¬ satN ρ a
  | ρ, .and a b => satN ρ a ∧ satN ρ b
  | ρ, .all n a => ∀ m, T.L 0 m → satN (upd ρ n m) a

theorem satT_ext {t : Nat → Nat} : (φ : Fm) → {ρ ρ' : Nat → T.M} → (∀ v, ρ v = ρ' v) →
    (satT T.E T.L t ρ φ ↔ satT T.E T.L t ρ' φ)
  | .mem i j, _, _, h => by show T.E _ _ ↔ T.E _ _; rw [h i, h j]
  | .eq i j, _, _, h => by show _ = _ ↔ _ = _; rw [h i, h j]
  | .neg a, _, _, h => not_congr' (satT_ext a h)
  | .and a b, _, _, h => and_congr' (satT_ext a h) (satT_ext b h)
  | .all n a, ρ, ρ', h => ⟨fun k m hm => (satT_ext a (upd_ext h n m)).mp (k m hm),
      fun k m hm => (satT_ext a (upd_ext h n m)).mpr (k m hm)⟩
where
  not_congr' {p q : Prop} (h : p ↔ q) : ¬ p ↔ ¬ q := ⟨fun np x => np (h.mpr x), fun nq x => nq (h.mp x)⟩
  and_congr' {p q r s : Prop} (h1 : p ↔ q) (h2 : r ↔ s) : p ∧ r ↔ q ∧ s :=
    ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩
  upd_ext {ρ ρ' : Nat → T.M} (h : ∀ v, ρ v = ρ' v) (n : Nat) (m : T.M) : ∀ v, upd ρ n m v = upd ρ' n m v :=
    fun v => by
      unfold upd
      cases Nat.decEq v n with
      | isTrue e => rw [ite_t e, ite_t e]
      | isFalse e => rw [ite_f e, ite_f e, h v]

/-- the transformed valuation: variable v of type t v goes to σ^(t v) -/
def tr (t : Nat → Nat) (ρ : Nat → T.M) : Nat → T.M := fun v => pw T T.σ (t v) (ρ v)

theorem tr_upd (t : Nat → Nat) (ρ : Nat → T.M) (n : Nat) (m : T.M) :
    ∀ v, tr T t (upd ρ n m) v = upd (tr T t ρ) n (pw T T.σ (t n) m) v := fun v => by
  unfold tr upd
  cases Nat.decEq v n with
  | isTrue e => rw [ite_t e, ite_t e, e]
  | isFalse e => rw [ite_f e, ite_f e]

/-- transfer: a stratified formula holds in the NFU structure iff it holds in
  TST at the σ-shifted valuation -/
theorem transfer (t : Nat → Nat) : (φ : Fm) → Strat t φ → (ρ : Nat → T.M) → (∀ v, T.L 0 (ρ v)) →
    (satN T ρ φ ↔ satT T.E T.L t (tr T t ρ) φ)
  | .mem i j, h, ρ, _ => by
    show T.E (ρ i) (T.σ (ρ j)) ↔ T.E (pw T T.σ (t i) (ρ i)) (pw T T.σ (t j) (ρ j))
    have hj : t j = t i + 1 := h
    rw [hj, ← pw_shift]
    exact pw_E T (t i) _ _
  | .eq i j, h, ρ, _ => by
    show ρ i = ρ j ↔ pw T T.σ (t i) (ρ i) = pw T T.σ (t j) (ρ j)
    have hij : t i = t j := h
    rw [hij]
    exact ⟨fun e => by rw [e], pw_inj T (t j) _ _⟩
  | .neg a, h, ρ, hρ => satT_ext.not_congr' (transfer t a h ρ hρ)
  | .and a b, h, ρ, hρ => satT_ext.and_congr' (transfer t a h.1 ρ hρ) (transfer t b h.2 ρ hρ)
  | .all n a, h, ρ, hρ => by
    have hup : ∀ m, T.L 0 m → ∀ v, T.L 0 (upd ρ n m v) := fun m hm v => by
      unfold upd
      cases Nat.decEq v n with
      | isTrue e => rw [ite_t e]; exact hm
      | isFalse e => rw [ite_f e]; exact hρ v
    constructor
    · intro k m' hm'
      match pw_onto T (t n) m' hm' with
      | ⟨m, hm, e⟩ =>
        have := (transfer t a h (upd ρ n m) (hup m hm)).mp (k m hm)
        rw [← e]
        exact (satT_ext T a (tr_upd T t ρ n m)).mp this
    · intro k m hm
      exact (transfer t a h (upd ρ n m) (hup m hm)).mpr
        ((satT_ext T a (tr_upd T t ρ n m)).mpr (k _ (pw_L T (t n) m hm)))

/-- stratified comprehension in the NFU structure on level 0 -/
theorem nfu_comp (φ : Fm) (t : Nat → Nat) (h : Strat t φ) (ρ : Nat → T.M) (hρ : ∀ v, T.L 0 (ρ v)) :
    ∃ y, T.L 0 y ∧ ∀ x, T.L 0 x → (T.E x (T.σ y) ↔ satN T (upd ρ 0 x) φ) :=
  match T.comp φ t h (tr T t ρ) (fun v => pw_L T (t v) (ρ v) (hρ v)) with
  | ⟨z, hz, hcomp⟩ => match pw_onto T (t 0 + 1) z hz with
    | ⟨y, hy, ey⟩ => ⟨y, hy, fun x hx => by
        have hup : ∀ v, T.L 0 (upd ρ 0 x v) := fun v => by
          unfold upd
          cases Nat.decEq v 0 with
          | isTrue e => rw [ite_t e]; exact hx
          | isFalse e => rw [ite_f e]; exact hρ v
        refine (pw_E T (t 0) x (T.σ y)).trans ?_
        rw [pw_shift, ey]
        refine (hcomp _ (pw_L T (t 0) x hx)).trans ?_
        refine (satT_ext T φ (fun v => (tr_upd T t ρ 0 x v).symm)).trans ?_
        exact (transfer T t φ h (upd ρ 0 x) hup).symm⟩

/-- extensionality at level 1 of TST gives extensionality of ∈' on level 0:
  with it the level-0 structure is an NF model (Specker), without it NFU -/
theorem nf_ext (hext : ∀ a b, T.L 1 a → T.L 1 b → (∀ x, T.L 0 x → (T.E x a ↔ T.E x b)) → a = b)
    (a b : T.M) (ha : T.L 0 a) (hb : T.L 0 b) (h : ∀ x, T.L 0 x → (T.E x (T.σ a) ↔ T.E x (T.σ b))) : a = b :=
  T.σinj _ _ (hext _ _ (T.σL 0 a ha) (T.σL 0 b hb) h)

/-! ## Holmes' tangled type theory as a parameter

  A TTT model has levels indexed by ℕ and a membership E α β for every α < β,
  with typed comprehension for every strictly increasing assignment of levels.
  Given a uniform shift σ (level n onto n+1, preserving every E α β), its
  restriction to the chain 0 < 1 < 2 < … is a TST model with a type-raising
  automorphism, so the theorems above give NF / NFU on level 0.  (Holmes'
  general route, TTT ⟹ NF without a given shift, is the classical-point
  construction of part (b).) -/
structure TTTShift where
  M : Type
  E : Nat → Nat → M → M → Prop
  L : Nat → M → Prop
  σ : M → M
  σL : ∀ n x, L n x → L (n + 1) (σ x)
  σonto : ∀ n y, L (n + 1) y → ∃ x, L n x ∧ σ x = y
  σE : ∀ α β x y, E α β x y ↔ E (α + 1) (β + 1) (σ x) (σ y)
  σinj : ∀ x y, σ x = σ y → x = y
  /-- consecutive levels: the memberships along the chain agree with E 0 1 after shifting -/
  chain : ∀ x y, E 0 1 x y ↔ E 0 1 (σ x) (σ y)
  comp01 : ∀ (φ : Fm) (t : Nat → Nat), Strat t φ → ∀ ρ : Nat → M, (∀ v, L (t v) (ρ v)) →
    ∃ z, L (t 0 + 1) z ∧ ∀ x, L (t 0) x → (E 0 1 x z ↔ satT (E 0 1) L t (upd ρ 0 x) φ)

def TTTShift.toTSTA (S : TTTShift) : TSTA where
  M := S.M
  E := S.E 0 1
  L := S.L
  σ := S.σ
  σL := S.σL
  σonto := S.σonto
  σE := S.chain
  σinj := S.σinj
  comp := S.comp01

theorem ttt_nfu_comp (S : TTTShift) (φ : Fm) (t : Nat → Nat) (h : Strat t φ) (ρ : Nat → S.M)
    (hρ : ∀ v, S.L 0 (ρ v)) :
    ∃ y, S.L 0 y ∧ ∀ x, S.L 0 x → (S.E 0 1 x (S.σ y) ↔ satN S.toTSTA (upd ρ 0 x) φ) :=
  nfu_comp S.toTSTA φ t h ρ hρ

end NFJ

end Found

#print axioms Found.NFJ.transfer
#print axioms Found.NFJ.nfu_comp
#print axioms Found.NFJ.nf_ext
#print axioms Found.NFJ.ttt_nfu_comp
#print axioms Found.NFJ.ite_t
#print axioms Found.NFJ.ite_f
#print axioms Found.NFJ.pw_L
#print axioms Found.NFJ.pw_onto
#print axioms Found.NFJ.pw_E
#print axioms Found.NFJ.pw_shift
#print axioms Found.NFJ.pw_inj
#print axioms Found.NFJ.satT_ext
#print axioms Found.NFJ.tr_upd
