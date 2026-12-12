/-
  T330 piece 395. found/Pnp395 -- the number of leaves does not grow under switching and
  collapsing (route W: fifty-third piece, the depth induction for bounded-depth circuits).

  The switching lemma for one layer (Pnp377.good_layer) is paid per leaf DNF, so the next layer
  needs a bound on the number of leaves. NE f says that every gate of f has at least one input
  (layered circuits have it, lay_ne). Then every NE circuit has a leaf (lv_pos), switching keeps
  the leaves one for one (lv_sw), and collapsing merges some of them (lv_col: never more).
    * NE, NEL, len_app, nel_of, lay_ne, lv_pos, lvL_pos, lv_sw, lvL_sw, ne_sw, neL_sw, lv_mergeA, lv_mergeO,
      ne_mergeA, ne_mergeO, lv_col, lvL_col, ne_col, neL_col, len_colL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp393

namespace Found.Pnp395

open Found.Pnp337 (DNF)
open Found.Pnp383 (LC sw swL allCnf allDnf mergeA mergeO col colL)
open Found.Pnp384 (Lay mergeA_none mergeO_none mergeA_some mergeO_some)
open Found.Pnp385 (lvD lvDL)

mutual
/-- Every gate has at least one input. -/
def NE : LC -> Prop
  | .dnf _ => True
  | .cnf _ => True
  | .orL l => Not (l = []) /\ NEL l
  | .andL l => Not (l = []) /\ NEL l
def NEL : List LC -> Prop
  | [] => True
  | f :: l => NE f /\ NEL l
end

theorem len_app {α : Type} : forall (A B : List α), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add B.length).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B]
    exact (Nat.succ_add A.length B.length).symm

/-- Members of a list that all satisfy NE give NEL. -/
theorem nel_of (P : LC -> Prop) (hP : forall f, P f -> NE f) :
    forall l : List LC, (forall x, x ∈ l -> P x) -> NEL l
  | [], _ => True.intro
  | f :: l, h => And.intro (hP f (h f (List.Mem.head l)))
      (nel_of P hP l (fun x hx => h x (List.Mem.tail f hx)))

/-- Layered circuits have no empty gate (induction on the depth). -/
theorem lay_ne (t : Nat) : forall (b : Bool) (f : LC), Lay t b f -> NE f := by
  induction t with
  | zero =>
    intro b f h
    cases b with
    | true =>
      have ⟨D, e⟩ := h
      subst e
      exact True.intro
    | false =>
      have ⟨C, e⟩ := h
      subst e
      exact True.intro
  | succ t ih =>
    intro b f h
    cases b with
    | true =>
      have ⟨g, l, e, hl⟩ := h
      subst e
      exact And.intro (fun h' => nomatch h') (nel_of (Lay t false) (ih false) (g :: l) hl)
    | false =>
      have ⟨g, l, e, hl⟩ := h
      subst e
      exact And.intro (fun h' => nomatch h') (nel_of (Lay t true) (ih true) (g :: l) hl)

mutual
theorem lv_pos : forall f : LC, NE f -> 1 <= (lvD f).length
  | .dnf _, _ => Nat.le_refl 1
  | .cnf _, _ => Nat.le_refl 1
  | .orL l, h => lvL_pos l h.1 h.2
  | .andL l, h => lvL_pos l h.1 h.2
theorem lvL_pos : forall l : List LC, Not (l = []) -> NEL l -> 1 <= (lvDL l).length
  | [], hn, _ => False.elim (hn rfl)
  | f :: l, _, h => by
    show 1 <= (lvD f ++ lvDL l).length
    rw [len_app]
    exact Nat.le_trans (lv_pos f h.1) (Nat.le_add_right _ _)
end

mutual
theorem lv_sw (rho : Nat -> Option Bool) : forall f : LC, (lvD (sw rho f)).length = (lvD f).length
  | .dnf _ => rfl
  | .cnf _ => rfl
  | .orL l => lvL_sw rho l
  | .andL l => lvL_sw rho l
theorem lvL_sw (rho : Nat -> Option Bool) : forall l : List LC, (lvDL (swL rho l)).length = (lvDL l).length
  | [] => rfl
  | f :: l => by
    show (lvD (sw rho f) ++ lvDL (swL rho l)).length = (lvD f ++ lvDL l).length
    rw [len_app, len_app, lv_sw rho f, lvL_sw rho l]
end

mutual
theorem ne_sw (rho : Nat -> Option Bool) : forall f : LC, NE f -> NE (sw rho f)
  | .dnf _, _ => True.intro
  | .cnf _, _ => True.intro
  | .orL [], h => False.elim (h.1 rfl)
  | .orL (g :: l), h => And.intro (fun e => nomatch e) (neL_sw rho (g :: l) h.2)
  | .andL [], h => False.elim (h.1 rfl)
  | .andL (g :: l), h => And.intro (fun e => nomatch e) (neL_sw rho (g :: l) h.2)
theorem neL_sw (rho : Nat -> Option Bool) : forall l : List LC, NEL l -> NEL (swL rho l)
  | [], _ => True.intro
  | f :: l, h => And.intro (ne_sw rho f h.1) (neL_sw rho l h.2)
end

theorem lv_mergeA (l : List LC) (hn : Not (l = [])) (h : NEL l) : (lvD (mergeA l)).length <= (lvDL l).length := by
  cases e : allCnf l with
  | none => rw [mergeA_none l e]; exact Nat.le_refl _
  | some Cs => rw [mergeA_some l Cs e]; exact lvL_pos l hn h

theorem lv_mergeO (l : List LC) (hn : Not (l = [])) (h : NEL l) : (lvD (mergeO l)).length <= (lvDL l).length := by
  cases e : allDnf l with
  | none => rw [mergeO_none l e]; exact Nat.le_refl _
  | some Ds => rw [mergeO_some l Ds e]; exact lvL_pos l hn h

theorem ne_mergeA (l : List LC) (hn : Not (l = [])) (h : NEL l) : NE (mergeA l) := by
  cases e : allCnf l with
  | none => rw [mergeA_none l e]; exact And.intro hn h
  | some Cs => rw [mergeA_some l Cs e]; exact True.intro

theorem ne_mergeO (l : List LC) (hn : Not (l = [])) (h : NEL l) : NE (mergeO l) := by
  cases e : allDnf l with
  | none => rw [mergeO_none l e]; exact And.intro hn h
  | some Ds => rw [mergeO_some l Ds e]; exact True.intro

theorem len_colL : forall l : List LC, (colL l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_colL l)

theorem colL_ne (l : List LC) (hn : Not (l = [])) : Not (colL l = []) := by
  intro e
  have h := len_colL l
  rw [e] at h
  cases l with
  | nil => exact hn rfl
  | cons _ _ => exact nomatch h

mutual
theorem ne_col : forall f : LC, NE f -> NE (col f)
  | .dnf _, _ => True.intro
  | .cnf _, _ => True.intro
  | .orL l, h => ne_mergeO (colL l) (colL_ne l h.1) (neL_col l h.2)
  | .andL l, h => ne_mergeA (colL l) (colL_ne l h.1) (neL_col l h.2)
theorem neL_col : forall l : List LC, NEL l -> NEL (colL l)
  | [], _ => True.intro
  | f :: l, h => And.intro (ne_col f h.1) (neL_col l h.2)
end

mutual
/-- Collapsing never adds leaves. -/
theorem lv_col : forall f : LC, NE f -> (lvD (col f)).length <= (lvD f).length
  | .dnf _, _ => Nat.le_refl 1
  | .cnf _, _ => Nat.le_refl 1
  | .orL l, h => Nat.le_trans (lv_mergeO (colL l) (colL_ne l h.1) (neL_col l h.2)) (lvL_col l h.2)
  | .andL l, h => Nat.le_trans (lv_mergeA (colL l) (colL_ne l h.1) (neL_col l h.2)) (lvL_col l h.2)
theorem lvL_col : forall l : List LC, NEL l -> (lvDL (colL l)).length <= (lvDL l).length
  | [], _ => Nat.le_refl 0
  | f :: l, h => by
    show (lvD (col f) ++ lvDL (colL l)).length <= (lvD f ++ lvDL l).length
    rw [len_app, len_app]
    exact Nat.add_le_add (lv_col f h.1) (lvL_col l h.2)
end

/-- One switch and collapse: no more leaves than before. -/
theorem lv_step (rho : Nat -> Option Bool) (f : LC) (h : NE f) :
    (lvD (col (sw rho f))).length <= (lvD f).length := by
  have h1 := lv_col (sw rho f) (ne_sw rho f h)
  rw [lv_sw rho f] at h1
  exact h1

end Found.Pnp395

#print axioms Found.Pnp395.len_app
#print axioms Found.Pnp395.nel_of
#print axioms Found.Pnp395.lay_ne
#print axioms Found.Pnp395.lv_pos
#print axioms Found.Pnp395.lvL_pos
#print axioms Found.Pnp395.lv_sw
#print axioms Found.Pnp395.lvL_sw
#print axioms Found.Pnp395.ne_sw
#print axioms Found.Pnp395.neL_sw
#print axioms Found.Pnp395.lv_mergeA
#print axioms Found.Pnp395.lv_mergeO
#print axioms Found.Pnp395.ne_mergeA
#print axioms Found.Pnp395.ne_mergeO
#print axioms Found.Pnp395.len_colL
#print axioms Found.Pnp395.colL_ne
#print axioms Found.Pnp395.ne_col
#print axioms Found.Pnp395.neL_col
#print axioms Found.Pnp395.lv_col
#print axioms Found.Pnp395.lvL_col
#print axioms Found.Pnp395.lv_step
