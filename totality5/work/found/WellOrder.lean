/-
  T106 (b), slice N2. found/WellOrder — Zermelo's well-ordering theorem in
  the classical point (found/ClassicalPoint), by towers:
  the tower T is the least family of subsets closed under unions and under
  nxt A = A plus one chosen new element.  Every tower set is "extreme",
  so the tower is a chain; x ≼ y iff Below x ⊆ Below y, where Below x is the
  union of the tower sets missing x.  This order is total, antisymmetric,
  and every nonempty set has a least element.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ClassicalPoint

namespace Found

namespace WO

open CP

variable (K : Classical') {α : Type}

def Sub (A B : α → Prop) : Prop := ∀ x, A x → B x

/-- A plus the chosen element of its complement (if any) -/
def nxt (A : α → Prop) : α → Prop := fun x => A x ∨ ∃ h : ∃ y, ¬ A y, x = K.ch (fun y => ¬ A y) h

def U (S : (α → Prop) → Prop) : α → Prop := fun x => ∃ A, S A ∧ A x

def Closed (F : (α → Prop) → Prop) : Prop :=
  (∀ S, (∀ A, S A → F A) → F (U S)) ∧ (∀ A, F A → F (nxt K A))

def T (A : α → Prop) : Prop := ∀ F, Closed K F → F A

theorem T_closed : Closed K (T K (α := α)) :=
  ⟨fun S hS F hF => hF.1 S (fun A hA => hS A hA F hF), fun A hA F hF => hF.2 A (hA F hF)⟩

/-- induction over the tower -/
theorem T_ind (P : (α → Prop) → Prop) (hU : ∀ S, (∀ A, S A → T K A ∧ P A) → P (U S))
    (hN : ∀ A, T K A → P A → P (nxt K A)) : ∀ A, T K A → P A := fun _ hA =>
  (hA (fun B => T K B ∧ P B) ⟨fun S hS => ⟨(T_closed K).1 S (fun B hB => (hS B hB).1), hU S hS⟩,
    fun B hB => ⟨(T_closed K).2 B hB.1, hN B hB.1 hB.2⟩⟩).2

theorem sub_nxt (A : α → Prop) : Sub A (nxt K A) := fun _ h => Or.inl h

def Ssub (A B : α → Prop) : Prop := Sub A B ∧ ¬ Sub B A

/-- extensionally equal sets have extensionally equal successors -/
theorem nxt_ext {A B : α → Prop} (h1 : Sub A B) (h2 : Sub B A) : Sub (nxt K A) (nxt K B) := fun x hx =>
  hx.elim (fun ha => Or.inl (h1 x ha)) (fun ⟨h, e⟩ =>
    have hB : ∃ y, ¬ B y := match h with | ⟨y, hy⟩ => ⟨y, fun b => hy (h2 y b)⟩
    Or.inr ⟨hB, e.trans (K.ch_ext _ _ h hB (fun y => ⟨fun na b => na (h2 y b), fun nb a => nb (h1 y a)⟩))⟩)

def Extreme (C : α → Prop) : Prop := ∀ A, T K A → Ssub A C → Sub (nxt K A) C

/-- Lemma 1: an extreme C is comparable with every tower set in the strong form -/
theorem lemma1 (C : α → Prop) (hE : Extreme K C) :
    ∀ A, T K A → Sub A C ∨ Sub (nxt K C) A :=
  T_ind K (fun A => Sub A C ∨ Sub (nxt K C) A)
    (fun S hS => (K.lem (∀ A, S A → Sub A C)).elim
      (fun hall => Or.inl (fun x ⟨A, hA, hx⟩ => hall A hA x hx))
      (fun hn => Or.inr (by
        have : ∃ A, S A ∧ ¬ Sub A C := dne K _ (fun hne => hn (fun A hA => dne K _ (fun hs => hne ⟨A, hA, hs⟩)))
        match this with
        | ⟨A, hA, hns⟩ => exact fun x hx => match (hS A hA).2 with
          | Or.inl hs => (hns hs).elim
          | Or.inr hs => ⟨A, hA, hs x hx⟩)))
    (fun A hA ih => ih.elim
      (fun hs => (K.lem (Sub C A)).elim
        (fun hca => Or.inr (nxt_ext K hca hs))
        (fun hnca => Or.inl (hE A hA ⟨hs, hnca⟩)))
      (fun hs => Or.inr (fun x hx => sub_nxt K A x (hs x hx))))

/-- Lemma 2: every tower set is extreme -/
theorem lemma2 : ∀ C, T K C → Extreme K (α := α) C :=
  T_ind K (fun C => Extreme K C)
    (fun S hS A hA hss => by
      -- some member of S is not contained in A
      have hex : ∃ C, S C ∧ ¬ Sub C A := dne K _ (fun hne => hss.2 (fun x ⟨C, hC, hx⟩ =>
        dne K _ (fun hxa => hne ⟨C, hC, fun hca => hxa (hca x hx)⟩)))
      match hex with
      | ⟨C, hCS, hnca⟩ =>
        have hTC := (hS C hCS).1
        have hEC := (hS C hCS).2
        cases lemma1 K C hEC A hA with
        | inr h => exact ((hnca (fun x hx => h x (sub_nxt K C x hx))).elim)
        | inl hac =>
          exact (K.lem (Sub C A)).elim
            (fun hca => (hnca hca).elim)
            (fun hnca' => fun x hx => ⟨C, hCS, hEC A hA ⟨hac, hnca'⟩ x hx⟩))
    (fun C hC hE A hA hss => by
      cases lemma1 K C hE A hA with
      | inr h => exact (hss.2 h).elim
      | inl hac =>
        exact (K.lem (Sub C A)).elim
          (fun hca => nxt_ext K hac hca)
          (fun hnca => fun x hx => sub_nxt K C x (hE A hA ⟨hac, hnca⟩ x hx)))

/-- the tower is a chain -/
theorem chain (A B : α → Prop) (hA : T K A) (hB : T K B) : Sub A B ∨ Sub B A :=
  (lemma1 K B (lemma2 K B hB) A hA).elim Or.inl (fun h => Or.inr (fun x hx => h x (sub_nxt K B x hx)))

/-! ## the well-order -/

def Below (x : α) : α → Prop := U (fun A => T K A ∧ ¬ A x)

theorem below_T (x : α) : T K (Below K x) := (T_closed K).1 _ (fun _ h => h.1)

theorem below_not (x : α) : ¬ Below K x x := fun ⟨_, ⟨_, hn⟩, hx⟩ => hn hx

/-- a tower set whose successor adds nothing is everything -/
theorem nxt_new (A : α → Prop) (h : ∃ y, ¬ A y) : nxt K A (K.ch (fun y => ¬ A y) h) ∧ ¬ A (K.ch (fun y => ¬ A y) h) :=
  ⟨Or.inr ⟨h, rfl⟩, K.ch_spec (fun y => ¬ A y) h⟩

/-- x is the element added after Below x -/
theorem below_succ (x : α) : x = K.ch (fun y => ¬ Below K x y) ⟨x, below_not K x⟩ := by
  have hn : nxt K (Below K x) x := dne K _ (fun hnx => by
    have hsub : Sub (nxt K (Below K x)) (Below K x) := fun z hz => ⟨_, ⟨(T_closed K).2 _ (below_T K x), hnx⟩, hz⟩
    have := nxt_new K (Below K x) ⟨x, below_not K x⟩
    exact this.2 (hsub _ this.1))
  exact hn.elim (fun hb => (below_not K x hb).elim) (fun ⟨h, e⟩ => e)

def Le (x y : α) : Prop := Sub (Below K x) (Below K y)

theorem le_total (x y : α) : Le K x y ∨ Le K y x := chain K _ _ (below_T K x) (below_T K y)

theorem le_antisymm (x y : α) (h1 : Le K x y) (h2 : Le K y x) : x = y :=
  (below_succ K x).trans ((K.ch_ext _ _ _ _ (fun z => ⟨fun n b => n (h2 z b), fun n b => n (h1 z b)⟩)).trans
    (below_succ K y).symm)

theorem le_trans {x y z : α} (h1 : Le K x y) (h2 : Le K y z) : Le K x z := fun w hw => h2 w (h1 w hw)

/-- every nonempty set has a least element -/
theorem least (S : α → Prop) (hS : ∃ s, S s) : ∃ m, S m ∧ ∀ s, S s → Le K m s := by
  let D : α → Prop := U (fun A => T K A ∧ ∀ s, S s → ¬ A s)
  have hDT : T K D := (T_closed K).1 _ (fun _ h => h.1)
  have hDS : ∀ s, S s → ¬ D s := fun s hs ⟨_, ⟨_, hA⟩, h⟩ => hA s hs h
  have hne : ∃ y, ¬ D y := match hS with | ⟨s, hs⟩ => ⟨s, hDS s hs⟩
  let m := K.ch (fun y => ¬ D y) hne
  have hm : nxt K D m := (nxt_new K D hne).1
  have hmD : ¬ D m := (nxt_new K D hne).2
  -- nxt D meets S, at m
  have hmeet : ∃ s, S s ∧ nxt K D s := dne K _ (fun hno => hmD
    (⟨_, ⟨(T_closed K).2 _ hDT, fun s hs hn => hno ⟨s, hs, hn⟩⟩, hm⟩ : D m))
  have hSm : S m := match hmeet with
    | ⟨s, hs, hn⟩ => hn.elim (fun hd => (hDS s hs hd).elim) (fun ⟨h, e⟩ => by
        have : s = m := e.trans (K.ch_ext _ _ h hne (fun _ => Iff.rfl))
        rw [← this]; exact hs)
  refine ⟨m, hSm, fun s hs => ?_⟩
  -- Below m ⊆ D ⊆ Below s
  have h1 : Sub (Below K m) D := by
    cases chain K _ _ (below_T K m) ((T_closed K).2 _ hDT) with
    | inr h => exact ((below_not K m) (h m hm)).elim
    | inl h => exact fun z hz => (h z hz).elim id (fun ⟨h', e⟩ => by
        have : z = m := e.trans (K.ch_ext _ _ h' hne (fun _ => Iff.rfl))
        rw [this] at hz
        exact (below_not K m hz).elim)
  have h2 : Sub D (Below K s) := fun z hz => ⟨D, ⟨hDT, hDS s hs⟩, hz⟩
  exact fun z hz => h2 z (h1 z hz)

end WO

end Found

#print axioms Found.WO.lemma1
#print axioms Found.WO.lemma2
#print axioms Found.WO.chain
#print axioms Found.WO.le_antisymm
#print axioms Found.WO.le_total
#print axioms Found.WO.least
#print axioms Found.WO.T_closed
#print axioms Found.WO.T_ind
#print axioms Found.WO.sub_nxt
#print axioms Found.WO.nxt_ext
#print axioms Found.WO.below_T
#print axioms Found.WO.below_not
#print axioms Found.WO.nxt_new
#print axioms Found.WO.below_succ
#print axioms Found.WO.le_trans
