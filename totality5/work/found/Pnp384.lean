/-
  T330 piece 384. found/Pnp384 -- the layered shape survives one switch-and-collapse with one level
  less (route W: forty-seventh piece, the depth induction for bounded-depth circuits).

  Lay t b f says that f is a layered circuit of t levels above its leaves, alternating, with
  nonempty gates: Lay 0 true is a DNF leaf, Lay 0 false a CNF leaf, Lay (t + 1) true an OR gate of
  circuits Lay t false, and Lay (t + 1) false an AND gate of circuits Lay t true. Then for every
  restriction rho, Lay (t + 1) b f gives Lay t b (col (sw rho f)) (lay_step): at the bottom, the
  DNF leaves under an AND gate become CNF leaves and merge with it into one CNF leaf (dually for
  OR over CNF), and above, no gate merges because its first child is a DNF leaf or an OR gate
  (not a CNF leaf), resp. a CNF leaf or an AND gate. With Pnp383.ev_sw and ev_col the value is kept
  on every assignment consistent with rho.
    * Lay;
    * mem_colsw, cnf_leaves, dnf_leaves, top_not_cnf, top_not_dnf, mergeA_none, mergeO_none,
      lay_step.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp383

namespace Found.Pnp384

open Found.RootComp (CNF)
open Found.Pnp337 (DNF)
open Found.Pnp381 (cnfOf dnfOf catC catD)
open Found.Pnp383 (LC sw swL allCnf allDnf mergeA mergeO col colL)

/-- Layered alternating circuits with nonempty gates, t levels above the leaves. -/
def Lay : Nat -> Bool -> LC -> Prop
  | 0, true, f => Exists fun D : DNF => f = .dnf D
  | 0, false, f => Exists fun C : CNF => f = .cnf C
  | t + 1, true, f => Exists fun g : LC => Exists fun l : List LC =>
      f = .orL (g :: l) /\ forall x, x ∈ g :: l -> Lay t false x
  | t + 1, false, f => Exists fun g : LC => Exists fun l : List LC =>
      f = .andL (g :: l) /\ forall x, x ∈ g :: l -> Lay t true x

/-- Every member of colL (swL rho l) is col (sw rho y) for a member y of l. -/
theorem mem_colsw (rho : Nat -> Option Bool) (P : LC -> Prop) : forall l : List LC,
    (forall y, y ∈ l -> P (col (sw rho y))) -> forall x, x ∈ colL (swL rho l) -> P x
  | [], _, _, hx => nomatch hx
  | y :: l, h, x, hx => by
    cases hx with
    | head => exact h y (List.Mem.head l)
    | tail _ h2 => exact mem_colsw rho P l (fun z hz => h z (List.Mem.tail y hz)) x h2

/-- Switched and collapsed DNF leaves are CNF leaves. -/
theorem cnf_leaves (rho : Nat -> Option Bool) : forall l : List LC,
    (forall x, x ∈ l -> Exists fun D : DNF => x = .dnf D) ->
    Exists fun Cs : List CNF => allCnf (colL (swL rho l)) = some Cs
  | [], _ => Exists.intro [] rfl
  | x :: l, h => by
    have ⟨D, e⟩ := h x (List.Mem.head l)
    subst e
    have ⟨Cs, ec⟩ := cnf_leaves rho l (fun y hy => h y (List.Mem.tail _ hy))
    refine Exists.intro (cnfOf rho D :: Cs) ?_
    show (allCnf (colL (swL rho l))).map (fun Cs => cnfOf rho D :: Cs) = some (cnfOf rho D :: Cs)
    rw [ec]
    try rfl

/-- Switched and collapsed CNF leaves are DNF leaves. -/
theorem dnf_leaves (rho : Nat -> Option Bool) : forall l : List LC,
    (forall x, x ∈ l -> Exists fun C : CNF => x = .cnf C) ->
    Exists fun Ds : List DNF => allDnf (colL (swL rho l)) = some Ds
  | [], _ => Exists.intro [] rfl
  | x :: l, h => by
    have ⟨C, e⟩ := h x (List.Mem.head l)
    subst e
    have ⟨Ds, ed⟩ := dnf_leaves rho l (fun y hy => h y (List.Mem.tail _ hy))
    refine Exists.intro (dnfOf rho C :: Ds) ?_
    show (allDnf (colL (swL rho l))).map (fun Ds => dnfOf rho C :: Ds) = some (dnfOf rho C :: Ds)
    rw [ed]
    try rfl

/-- A circuit Lay t true is not a CNF leaf. -/
theorem top_not_cnf : forall (t : Nat) (x : LC) (r : List LC), Lay t true x -> allCnf (x :: r) = none
  | 0, x, r, h => by
    have ⟨D, e⟩ := h
    subst e
    rfl
  | _ + 1, x, r, h => by
    have ⟨g, l, e, _⟩ := h
    subst e
    rfl

/-- A circuit Lay t false is not a DNF leaf. -/
theorem top_not_dnf : forall (t : Nat) (x : LC) (r : List LC), Lay t false x -> allDnf (x :: r) = none
  | 0, x, r, h => by
    have ⟨C, e⟩ := h
    subst e
    rfl
  | _ + 1, x, r, h => by
    have ⟨g, l, e, _⟩ := h
    subst e
    rfl

theorem mergeA_none (l : List LC) (h : allCnf l = none) : mergeA l = .andL l := by
  unfold mergeA
  rw [h]
  try rfl

theorem mergeO_none (l : List LC) (h : allDnf l = none) : mergeO l = .orL l := by
  unfold mergeO
  rw [h]
  try rfl

theorem mergeA_some (l : List LC) (Cs : List CNF) (h : allCnf l = some Cs) : mergeA l = .cnf (catC Cs) := by
  unfold mergeA
  rw [h]
  try rfl

theorem mergeO_some (l : List LC) (Ds : List DNF) (h : allDnf l = some Ds) : mergeO l = .dnf (catD Ds) := by
  unfold mergeO
  rw [h]
  try rfl

/-- One switch-and-collapse removes one level and keeps the layered shape. -/
theorem lay_step (rho : Nat -> Option Bool) : forall (t : Nat) (b : Bool) (f : LC),
    Lay (t + 1) b f -> Lay t b (col (sw rho f))
  | 0, true, f, h => by
    have ⟨g, l, e, hl⟩ := h
    subst e
    have ⟨Ds, ed⟩ := dnf_leaves rho (g :: l) hl
    refine Exists.intro (catD Ds) ?_
    show mergeO (colL (swL rho (g :: l))) = LC.dnf (catD Ds)
    exact mergeO_some _ Ds ed
  | 0, false, f, h => by
    have ⟨g, l, e, hl⟩ := h
    subst e
    have ⟨Cs, ec⟩ := cnf_leaves rho (g :: l) hl
    refine Exists.intro (catC Cs) ?_
    show mergeA (colL (swL rho (g :: l))) = LC.cnf (catC Cs)
    exact mergeA_some _ Cs ec
  | t + 1, true, f, h => by
    have ⟨g, l, e, hl⟩ := h
    subst e
    have hg : Lay t false (col (sw rho g)) := lay_step rho t false g (hl g (List.Mem.head l))
    have hn : allDnf (col (sw rho g) :: colL (swL rho l)) = none :=
      top_not_dnf t _ _ hg
    refine Exists.intro (col (sw rho g)) (Exists.intro (colL (swL rho l)) (And.intro ?_ ?_))
    · show mergeO (col (sw rho g) :: colL (swL rho l)) = LC.orL (col (sw rho g) :: colL (swL rho l))
      exact mergeO_none _ hn
    · exact mem_colsw rho (Lay t false) (g :: l) (fun y hy => lay_step rho t false y (hl y hy))
  | t + 1, false, f, h => by
    have ⟨g, l, e, hl⟩ := h
    subst e
    have hg : Lay t true (col (sw rho g)) := lay_step rho t true g (hl g (List.Mem.head l))
    have hn : allCnf (col (sw rho g) :: colL (swL rho l)) = none :=
      top_not_cnf t _ _ hg
    refine Exists.intro (col (sw rho g)) (Exists.intro (colL (swL rho l)) (And.intro ?_ ?_))
    · show mergeA (col (sw rho g) :: colL (swL rho l)) = LC.andL (col (sw rho g) :: colL (swL rho l))
      exact mergeA_none _ hn
    · exact mem_colsw rho (Lay t true) (g :: l) (fun y hy => lay_step rho t true y (hl y hy))

end Found.Pnp384

#print axioms Found.Pnp384.mem_colsw
#print axioms Found.Pnp384.cnf_leaves
#print axioms Found.Pnp384.dnf_leaves
#print axioms Found.Pnp384.top_not_cnf
#print axioms Found.Pnp384.top_not_dnf
#print axioms Found.Pnp384.mergeA_none
#print axioms Found.Pnp384.mergeO_none
#print axioms Found.Pnp384.mergeA_some
#print axioms Found.Pnp384.mergeO_some
#print axioms Found.Pnp384.lay_step
