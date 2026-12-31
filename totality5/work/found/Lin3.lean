/-
  T190 (Lindström), part 3. found/Lin3 — Hintikka formulas for a finite
  relational vocabulary τ: a finite list H n k of formulas of quantifier
  rank ≤ n on k variables such that every valuation satisfies one of them,
  and two valuations satisfying the same one are n-equivalent. Hence a
  class of structures closed under n-equivalence (on sentences) is defined
  by the disjunction of the Hintikka sentences it realizes.

  Lean 4 core only, hand-written proofs, no axioms (classical logic only as
  the parameter K, for choosing the realized formulas).
-/
import found.Lin2

namespace Found

namespace Lind

open FO FOCT

/-! ## finite lists -/

def bindL {X Y : Type} (f : X → List Y) : List X → List Y
  | [] => []
  | x :: l => f x ++ bindL f l

theorem mem_appL {X : Type} {y : X} : (l k : List X) → y ∈ l ++ k → y ∈ l ∨ y ∈ k
  | [], _, h => .inr h
  | _ :: l, k, h => by
    cases h with
    | head => exact .inl (.head _)
    | tail _ m => exact (mem_appL l k m).elim (fun m' => .inl (.tail _ m')) .inr

theorem mem_appL_l {X : Type} {y : X} : (l k : List X) → y ∈ l → y ∈ l ++ k
  | _ :: _, _, .head _ => .head _
  | _ :: l, k, .tail _ m => .tail _ (mem_appL_l l k m)

theorem mem_appL_r {X : Type} {y : X} : (l k : List X) → y ∈ k → y ∈ l ++ k
  | [], _, h => h
  | _ :: l, k, h => .tail _ (mem_appL_r l k h)

theorem mem_bind {X Y : Type} {f : X → List Y} {y : Y} : (l : List X) → y ∈ bindL f l → ∃ x, x ∈ l ∧ y ∈ f x
  | [], h => nomatch h
  | x :: l, h => (mem_appL _ _ h).elim (fun m => ⟨x, .head _, m⟩)
      (fun m => match mem_bind l m with | ⟨x', hx, hy⟩ => ⟨x', .tail _ hx, hy⟩)

theorem bind_mem {X Y : Type} {f : X → List Y} {y : Y} {x : X} : (l : List X) → x ∈ l → y ∈ f x → y ∈ bindL f l
  | _ :: _, .head _, h => mem_appL_l _ _ h
  | _ :: l, .tail _ m, h => mem_appL_r _ _ (bind_mem l m h)

theorem mem_lmap {X Y : Type} {f : X → Y} {y : Y} : (l : List X) → y ∈ lmap f l → ∃ x, x ∈ l ∧ y = f x
  | [], h => nomatch h
  | x :: l, h => by
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ m => match mem_lmap l m with | ⟨x', hx, e⟩ => exact ⟨x', .tail _ hx, e⟩

theorem lmap_mem {X Y : Type} (f : X → Y) {x : X} : (l : List X) → x ∈ l → f x ∈ lmap f l
  | _ :: _, .head _ => .head _
  | _ :: l, .tail _ m => .tail _ (lmap_mem f l m)

def rangeL : Nat → List Nat
  | 0 => []
  | k + 1 => k :: rangeL k

theorem range_mem : (k : Nat) → ∀ i, i < k → i ∈ rangeL k
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, i, h => match Nat.decEq i k with
    | isTrue e => by rw [e]; exact .head _
    | isFalse ne => .tail _ (range_mem k i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne))

def tuples (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => bindL (fun i => lmap (List.cons i) (tuples k m)) (rangeL k)

theorem tuples_mem (k : Nat) : (l : List Nat) → (∀ i, i ∈ l → i < k) → l ∈ tuples k (lenN l)
  | [], _ => .head _
  | i :: l, h => bind_mem (rangeL k) (range_mem k i (h i (.head _)))
      (lmap_mem (List.cons i) _ (tuples_mem k l (fun j m => h j (.tail _ m))))

variable (τ : List (Nat × Nat))

def atomsK (k : Nat) : List (Nat × List Nat) :=
  bindL (fun p => lmap (fun l => (p.1, l)) (tuples k p.2)) τ

theorem atoms_mem {k r : Nat} {l : List Nat} (h : AtOK τ k r l) : (r, l) ∈ atomsK τ k :=
  bind_mem τ h.1 (lmap_mem (fun l => (r, l)) _ (tuples_mem k l h.2))

/-! ## formulas -/

def negF (a : Fm) : Fm := .imp a .bot
def topF : Fm := .imp .bot .bot

def conjL : List Fm → Fm
  | [] => topF
  | a :: l => .conj a (conjL l)

def disjL : List Fm → Fm
  | [] => .bot
  | a :: l => .disj a (disjL l)

section Sat

variable {A : Type} (RA : Nat → List A → Prop)

theorem sat_conjL : (l : List Fm) → (v : Nat → A) → (Sat RA (conjL l) v ↔ ∀ x, x ∈ l → Sat RA x v)
  | [], _ => ⟨(fun _ _ m => nomatch m), (fun _ h => h)⟩
  | a :: l, v => ⟨fun ⟨h1, h2⟩ x m => by
      cases m with
      | head => exact h1
      | tail _ m' => exact (sat_conjL l v).1 h2 x m',
    fun h => ⟨h a (.head _), (sat_conjL l v).2 (fun x m => h x (.tail _ m))⟩⟩

theorem sat_disjL : (l : List Fm) → (v : Nat → A) → (Sat RA (disjL l) v ↔ ∃ x, x ∈ l ∧ Sat RA x v)
  | [], _ => ⟨fun h => h.elim, fun ⟨_, m, _⟩ => nomatch m⟩
  | a :: l, v => ⟨fun h => h.elim (fun s => ⟨a, .head _, s⟩)
      (fun s => match (sat_disjL l v).1 s with | ⟨x, m, sx⟩ => ⟨x, .tail _ m, sx⟩),
    fun ⟨x, m, sx⟩ => by
      cases m with
      | head => exact .inl sx
      | tail _ m' => exact .inr ((sat_disjL l v).2 ⟨x, m', sx⟩)⟩

end Sat

def lit (p : Nat × List Nat) : Bool → Fm
  | true => .atom p.1 p.2
  | false => negF (.atom p.1 p.2)

def diag : List (Nat × List Nat) → List Bool → List Fm
  | a :: as, b :: bs => lit a b :: diag as bs
  | [], _ => []
  | _ :: _, [] => []

def lenB {X : Type} : List X → Nat
  | [] => 0
  | _ :: l => lenB l + 1

def bits : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => lmap (List.cons true) (bits m) ++ lmap (List.cons false) (bits m)

theorem bits_mem : (bs : List Bool) → bs ∈ bits (lenB bs)
  | [] => .head _
  | true :: bs => mem_appL_l _ _ (lmap_mem _ _ (bits_mem bs))
  | false :: bs => mem_appL_r _ _ (lmap_mem _ _ (bits_mem bs))

def sublists {X : Type} : List X → List (List X)
  | [] => [[]]
  | a :: l => sublists l ++ lmap (List.cons a) (sublists l)

theorem sublists_sub {X : Type} : (l : List X) → ∀ S, S ∈ sublists l → ∀ x, x ∈ S → x ∈ l
  | [], S, h, x, m => by
    cases h with
    | head => exact nomatch m
    | tail _ h' => exact nomatch h'
  | a :: l, S, h, x, m => (mem_appL _ _ h).elim (fun h1 => .tail _ (sublists_sub l S h1 x m))
      (fun h2 => match mem_lmap _ h2 with
        | ⟨S', hS', e⟩ => by
          rw [e] at m
          cases m with
          | head => exact .head _
          | tail _ m' => exact .tail _ (sublists_sub l S' hS' x m'))

/-- the Hintikka formulas -/
def H0 (k : Nat) : List Fm := lmap (fun bs => conjL (diag (atomsK τ k) bs)) (bits (lenB (atomsK τ k)))

def H : Nat → Nat → List Fm
  | 0, k => H0 τ k
  | n + 1, k => bindL (fun d => lmap (fun S => Fm.conj d (Fm.conj (conjL (lmap Fm.ex S)) (Fm.all (disjL S))))
      (sublists (H n (k + 1)))) (H0 τ k)

/-! ## classical choices -/

def bdec (K : CP.Classical') (p : Prop) : Bool :=
  K.ch (fun b : Bool => (b = true ↔ p)) (match K.lem p with
    | .inl h => ⟨true, fun _ => h, fun _ => rfl⟩
    | .inr h => ⟨false, fun e => Bool.noConfusion e, fun x => (h x).elim⟩)

theorem bdec_spec (K : CP.Classical') (p : Prop) : bdec K p = true ↔ p :=
  K.ch_spec (fun b : Bool => (b = true ↔ p)) (match K.lem p with
    | .inl h => ⟨true, fun _ => h, fun _ => rfl⟩
    | .inr h => ⟨false, fun e => Bool.noConfusion e, fun x => (h x).elim⟩)

def filt (K : CP.Classical') {X : Type} (P : X → Prop) : List X → List X
  | [] => []
  | x :: l => match bdec K (P x) with
    | true => x :: filt K P l
    | false => filt K P l

theorem filt_spec (K : CP.Classical') {X : Type} (P : X → Prop) : (l : List X) → ∀ x, x ∈ filt K P l → x ∈ l ∧ P x
  | [], _, m => nomatch m
  | y :: l, x, m => by
    unfold filt at m
    cases h : bdec K (P y) with
    | true =>
      rw [h] at m
      cases m with
      | head => exact ⟨.head _, (bdec_spec K _).1 h⟩
      | tail _ m' => match filt_spec K P l x m' with | ⟨a, b⟩ => exact ⟨.tail _ a, b⟩
    | false =>
      rw [h] at m
      match filt_spec K P l x m with | ⟨a, b⟩ => exact ⟨.tail _ a, b⟩

theorem filt_mem (K : CP.Classical') {X : Type} (P : X → Prop) : (l : List X) → ∀ x, x ∈ l → P x → x ∈ filt K P l
  | y :: l, x, m, hp => by
    unfold filt
    cases h : bdec K (P y) with
    | true =>
      cases m with
      | head => exact .head _
      | tail _ m' => exact .tail _ (filt_mem K P l x m' hp)
    | false =>
      cases m with
      | head => exact (Bool.noConfusion (h.symm.trans ((bdec_spec K _).2 hp)))
      | tail _ m' => exact filt_mem K P l x m' hp

theorem filt_sub (K : CP.Classical') {X : Type} (P : X → Prop) : (l : List X) → filt K P l ∈ sublists l
  | [] => .head _
  | y :: l => by
    unfold filt
    cases bdec K (P y) with
    | true => exact mem_appL_r _ _ (lmap_mem _ _ (filt_sub K P l))
    | false => exact mem_appL_l _ _ (filt_sub K P l)

/-! ## the base level -/

theorem diag_lit : (as : List (Nat × List Nat)) → (f : Nat × List Nat → Bool) → ∀ x, x ∈ diag as (lmap f as) →
    ∃ q, q ∈ as ∧ x = lit q (f q)
  | [], _, _, m => nomatch m
  | a :: as, f, x, m => by
    cases m with
    | head => exact ⟨a, .head _, rfl⟩
    | tail _ m' => match diag_lit as f x m' with | ⟨q, hq, e⟩ => exact ⟨q, .tail _ hq, e⟩

theorem diag_has : (as : List (Nat × List Nat)) → (bs : List Bool) → lenB bs = lenB as → ∀ q, q ∈ as →
    ∃ b, lit q b ∈ diag as bs
  | [], _, _, _, m => nomatch m
  | a :: as, [], e, _, _ => Nat.noConfusion e
  | a :: as, b :: bs, e, q, m => by
    cases m with
    | head => exact ⟨b, .head _⟩
    | tail _ m' => match diag_has as bs (Nat.succ.inj e) q m' with | ⟨b', h⟩ => exact ⟨b', .tail _ h⟩

theorem len_lmap {X Y : Type} (f : X → Y) : (l : List X) → lenB (lmap f l) = lenB l
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_lmap f l)

theorem bits_len : (m : Nat) → ∀ bs, bs ∈ bits m → lenB bs = m
  | 0, bs, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact nomatch h'
  | m + 1, bs, h => (mem_appL _ _ h).elim
      (fun h1 => match mem_lmap _ h1 with | ⟨c, hc, e⟩ => by rw [e]; exact congrArg (· + 1) (bits_len m c hc))
      (fun h2 => match mem_lmap _ h2 with | ⟨c, hc, e⟩ => by rw [e]; exact congrArg (· + 1) (bits_len m c hc))

theorem base_ex (K : CP.Classical') (k : Nat) {A : Type} (RA : Nat → List A → Prop) (v : Nat → A) :
    ∃ χ, χ ∈ H τ 0 k ∧ Sat RA χ v := by
  let f : Nat × List Nat → Bool := fun q => bdec K (RA q.1 (mapD v q.2))
  refine ⟨conjL (diag (atomsK τ k) (lmap f (atomsK τ k))), ?_, ?_⟩
  · have hb := bits_mem (lmap f (atomsK τ k))
    rw [len_lmap] at hb
    exact lmap_mem (fun bs => conjL (diag (atomsK τ k) bs)) _ hb
  · refine (sat_conjL RA _ v).2 (fun x m => ?_)
    match diag_lit _ f x m with
    | ⟨q, _, e⟩ =>
      rw [e]
      cases h : f q with
      | true => exact (bdec_spec K _).1 h
      | false => exact fun hq => Bool.noConfusion (h.symm.trans ((bdec_spec K _).2 hq))

theorem base_char (k : Nat) : ∀ χ, χ ∈ H τ 0 k → ∀ {A B : Type} (RA : Nat → List A → Prop) (RB : Nat → List B → Prop)
    (v : Nat → A) (w : Nat → B), Sat RA χ v → Sat RB χ w → EQ RA RB τ 0 k v w := fun χ hχ _ _ RA RB v w s1 s2 =>
  match mem_lmap _ hχ with
  | ⟨bs, hbs, e⟩ => fun r l hok =>
    have hlen := bits_len _ bs hbs
    match diag_has (atomsK τ k) bs hlen (r, l) (atoms_mem τ hok) with
    | ⟨b, hb⟩ =>
      have h1 := (sat_conjL RA _ v).1 (by rw [← e]; exact s1) _ hb
      have h2 := (sat_conjL RB _ w).1 (by rw [← e]; exact s2) _ hb
      match b, h1, h2 with
      | true, h1, h2 => ⟨fun _ => h2, fun _ => h1⟩
      | false, h1, h2 => ⟨fun x => (h1 x).elim, fun y => (h2 y).elim⟩

/-! ## all levels -/

theorem hint (K : CP.Classical') : (n k : Nat) →
    (∀ {A : Type} (RA : Nat → List A → Prop) (v : Nat → A), ∃ χ, χ ∈ H τ n k ∧ Sat RA χ v) ∧
    (∀ χ, χ ∈ H τ n k → ∀ {A B : Type} (RA : Nat → List A → Prop) (RB : Nat → List B → Prop)
      (v : Nat → A) (w : Nat → B), Sat RA χ v → Sat RB χ w → EQ RA RB τ n k v w)
  | 0, k => ⟨fun RA v => base_ex τ K k RA v, base_char τ k⟩
  | n + 1, k =>
    have ih := hint K n (k + 1)
    ⟨fun RA v => by
      match base_ex τ K k RA v with
      | ⟨d, hd, sd⟩ =>
      let S := filt K (fun χ => ∃ a, Sat RA χ (ext v a)) (H τ n (k + 1))
      refine ⟨Fm.conj d (Fm.conj (conjL (lmap Fm.ex S)) (Fm.all (disjL S))),
        bind_mem _ hd (lmap_mem _ _ (filt_sub K _ _)), sd, (sat_conjL RA _ v).2 (fun x m => ?_), fun a => ?_⟩
      · match mem_lmap _ m with
        | ⟨χ', hχ', e⟩ => rw [e]; exact (filt_spec K _ _ χ' hχ').2
      · match ih.1 RA (ext v a) with
        | ⟨χ', hχ', s'⟩ => exact (sat_disjL RA _ _).2 ⟨χ', filt_mem K _ _ χ' hχ' ⟨a, s'⟩, s'⟩,
     fun χ hχ _ _ RA RB v w s1 s2 => by
      match mem_bind _ hχ with
      | ⟨d, hd, hχ2⟩ =>
      match mem_lmap _ hχ2 with
      | ⟨S, hS, e⟩ =>
      rw [e] at s1 s2
      refine ⟨base_char τ k d hd RA RB v w s1.1 s2.1, fun a => ?_, fun b => ?_⟩
      · match (sat_disjL RA _ _).1 (s1.2.2 a) with
        | ⟨χ', hχ', s'⟩ =>
          match (sat_conjL RB _ w).1 s2.2.1 (Fm.ex χ') (lmap_mem _ _ hχ') with
          | ⟨b, sb⟩ => exact ⟨b, ih.2 χ' (sublists_sub _ S hS χ' hχ') RA RB _ _ s' sb⟩
      · match (sat_disjL RB _ _).1 (s2.2.2 b) with
        | ⟨χ', hχ', s'⟩ =>
          match (sat_conjL RA _ v).1 s1.2.1 (Fm.ex χ') (lmap_mem _ _ hχ') with
          | ⟨a, sa⟩ => exact ⟨a, ih.2 χ' (sublists_sub _ S hS χ' hχ') RA RB _ _ sa s'⟩⟩

/-- a class closed under n-equivalence is defined by a disjunction of Hintikka sentences -/
theorem closed_def (K : CP.Classical') (n : Nat) (Q : (A : Type) → (Nat → List A → Prop) → Prop)
    (cl : ∀ (A B : Type) (RA : Nat → List A → Prop) (RB : Nat → List B → Prop) (v : Nat → A) (w : Nat → B),
      EQ RA RB τ n 0 v w → Q A RA → Q B RB) :
    ∃ φ, (∀ χ, χ ∈ φ → χ ∈ H τ n 0) ∧ ∀ (A : Type) (RA : Nat → List A → Prop) (v : Nat → A), Q A RA ↔ Sat RA (disjL φ) v :=
  ⟨filt K (fun χ => ∃ (A : Type) (RA : Nat → List A → Prop) (v : Nat → A), Q A RA ∧ Sat RA χ v) (H τ n 0),
   fun χ m => (filt_spec K _ _ χ m).1,
   fun A RA v => ⟨fun q => match (hint τ K n 0).1 RA v with
      | ⟨χ, hχ, s⟩ => (sat_disjL RA _ v).2 ⟨χ, filt_mem K _ _ χ hχ ⟨A, RA, v, q, s⟩, s⟩,
    fun s => match (sat_disjL RA _ v).1 s with
      | ⟨χ, m, sχ⟩ => match filt_spec K _ _ χ m with
        | ⟨hχ, A', RA', v', q', s'⟩ => cl A' A RA' RA v' v ((hint τ K n 0).2 χ hχ RA' RA v' v s' sχ) q'⟩⟩

end Lind

end Found

#print axioms Found.Lind.tuples_mem
#print axioms Found.Lind.atoms_mem
#print axioms Found.Lind.sat_conjL
#print axioms Found.Lind.sat_disjL
#print axioms Found.Lind.bits_mem
#print axioms Found.Lind.sublists_sub
#print axioms Found.Lind.bdec_spec
#print axioms Found.Lind.filt_spec
#print axioms Found.Lind.filt_mem
#print axioms Found.Lind.filt_sub
#print axioms Found.Lind.base_ex
#print axioms Found.Lind.base_char
#print axioms Found.Lind.hint
#print axioms Found.Lind.closed_def
#print axioms Found.Lind.mem_appL
#print axioms Found.Lind.mem_appL_l
#print axioms Found.Lind.mem_appL_r
#print axioms Found.Lind.mem_bind
#print axioms Found.Lind.bind_mem
#print axioms Found.Lind.mem_lmap
#print axioms Found.Lind.lmap_mem
#print axioms Found.Lind.range_mem
#print axioms Found.Lind.diag_lit
#print axioms Found.Lind.diag_has
#print axioms Found.Lind.len_lmap
#print axioms Found.Lind.bits_len
