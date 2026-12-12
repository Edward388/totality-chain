/-
  T330 piece 458. found/Pnp458 -- leaf replacement that switches the kind of every leaf removes one
  level after collapse (route W, algorithmic side: the depth reduction of Impagliazzo, Matthews and
  Paturi 2012, Lemma 3.4; the leaf-replacement form of Pnp384.lay_step).

  Rep f g says that g has the gates of f and every DNF leaf of f replaced by some CNF leaf, every
  CNF leaf by some DNF leaf. Then Lay (t + 1) b f gives Lay t b (col g) (lay_rep), with the same
  argument as Pnp384.lay_step. Replacing the leaves of a circuit with DNF leaves only by as many
  CNF leaves (Pnp456.subL) is such a replacement (rep_subL), so the region circuits of Pnp457 have
  one level less after collapse.
    * Rep, RepL;
    * cnf_rep, dnf_rep, mem_colrep, lay_rep, rep_subL, repL_subL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp457
import found.Pnp337
import found.Pnp381
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp456

namespace Found.Pnp458

open Found.RootComp (CNF)
open Found.Pnp337 (DNF)
open Found.Pnp381 (catC catD)
open Found.Pnp383 (LC allCnf allDnf mergeA mergeO col colL)
open Found.Pnp384 (Lay top_not_cnf top_not_dnf mergeA_none mergeO_none mergeA_some mergeO_some)
open Found.Pnp385 (lvD lvDL)
open Found.Pnp456 (AllD AllDL subL subLL split_map app_assoc')

mutual
def Rep : LC -> LC -> Prop
  | .dnf _, g => Exists fun C : CNF => g = .cnf C
  | .cnf _, g => Exists fun D : DNF => g = .dnf D
  | .orL l, g => Exists fun l' => g = .orL l' /\ RepL l l'
  | .andL l, g => Exists fun l' => g = .andL l' /\ RepL l l'
def RepL : List LC -> List LC -> Prop
  | [], l' => l' = []
  | f :: l, l' => Exists fun g => Exists fun r => l' = g :: r /\ Rep f g /\ RepL l r
end

theorem cnf_rep : forall (l l' : List LC), (forall x, x ∈ l -> Exists fun D : DNF => x = .dnf D) -> RepL l l' ->
    Exists fun Cs : List CNF => allCnf (colL l') = some Cs
  | [], l', _, hr => by
    have e : l' = [] := hr
    subst e
    exact ⟨[], rfl⟩
  | x :: l, l', h, hr => by
    obtain ⟨g, r, e, hx, hl⟩ := hr
    subst e
    obtain ⟨D, ex⟩ := h x (List.Mem.head l)
    subst ex
    obtain ⟨C, eg⟩ := hx
    subst eg
    obtain ⟨Cs, ec⟩ := cnf_rep l r (fun y hy => h y (List.Mem.tail _ hy)) hl
    refine ⟨C :: Cs, ?_⟩
    show (allCnf (colL r)).map (fun Cs => C :: Cs) = some (C :: Cs)
    rw [ec]
    try rfl

theorem dnf_rep : forall (l l' : List LC), (forall x, x ∈ l -> Exists fun C : CNF => x = .cnf C) -> RepL l l' ->
    Exists fun Ds : List DNF => allDnf (colL l') = some Ds
  | [], l', _, hr => by
    have e : l' = [] := hr
    subst e
    exact ⟨[], rfl⟩
  | x :: l, l', h, hr => by
    obtain ⟨g, r, e, hx, hl⟩ := hr
    subst e
    obtain ⟨C, ex⟩ := h x (List.Mem.head l)
    subst ex
    obtain ⟨D, eg⟩ := hx
    subst eg
    obtain ⟨Ds, ed⟩ := dnf_rep l r (fun y hy => h y (List.Mem.tail _ hy)) hl
    refine ⟨D :: Ds, ?_⟩
    show (allDnf (colL r)).map (fun Ds => D :: Ds) = some (D :: Ds)
    rw [ed]
    try rfl

theorem mem_colrep (P : LC -> Prop) : forall (l l' : List LC), RepL l l' ->
    (forall y y', y ∈ l -> Rep y y' -> P (col y')) -> forall x, x ∈ colL l' -> P x
  | [], l', hr, _, x, hx => by
    have e : l' = [] := hr
    subst e
    exact nomatch hx
  | y :: l, l', hr, h, x, hx => by
    obtain ⟨g, r, e, hy, hl⟩ := hr
    subst e
    cases hx with
    | head => exact h y g (List.Mem.head l) hy
    | tail _ h2 => exact mem_colrep P l r hl (fun z z' hz hz' => h z z' (List.Mem.tail y hz) hz') x h2

/-- Switching every leaf and collapsing removes one level. -/
theorem lay_rep : forall (t : Nat) (b : Bool) (f g : LC), Lay (t + 1) b f -> Rep f g -> Lay t b (col g)
  | 0, true, f, g, h, hr => by
    obtain ⟨x, l, e, hl⟩ := h
    subst e
    obtain ⟨l', eg, hrl⟩ := hr
    subst eg
    obtain ⟨Ds, ed⟩ := dnf_rep (x :: l) l' hl hrl
    exact ⟨catD Ds, mergeO_some _ Ds ed⟩
  | 0, false, f, g, h, hr => by
    obtain ⟨x, l, e, hl⟩ := h
    subst e
    obtain ⟨l', eg, hrl⟩ := hr
    subst eg
    obtain ⟨Cs, ec⟩ := cnf_rep (x :: l) l' hl hrl
    exact ⟨catC Cs, mergeA_some _ Cs ec⟩
  | t + 1, true, f, g, h, hr => by
    obtain ⟨x, l, e, hl⟩ := h
    subst e
    obtain ⟨l', eg, hrl⟩ := hr
    subst eg
    obtain ⟨x', r, e', hx, hl'⟩ := hrl
    subst e'
    have hg : Lay t false (col x') := lay_rep t false x x' (hl x (List.Mem.head l)) hx
    have hn : allDnf (col x' :: colL r) = none := top_not_dnf t _ _ hg
    refine ⟨col x', colL r, ?_, ?_⟩
    · show mergeO (col x' :: colL r) = LC.orL (col x' :: colL r)
      exact mergeO_none _ hn
    · exact mem_colrep (Lay t false) (x :: l) (x' :: r) ⟨x', r, rfl, hx, hl'⟩
        (fun y y' hy hy' => lay_rep t false y y' (hl y hy) hy')
  | t + 1, false, f, g, h, hr => by
    obtain ⟨x, l, e, hl⟩ := h
    subst e
    obtain ⟨l', eg, hrl⟩ := hr
    subst eg
    obtain ⟨x', r, e', hx, hl'⟩ := hrl
    subst e'
    have hg : Lay t true (col x') := lay_rep t true x x' (hl x (List.Mem.head l)) hx
    have hn : allCnf (col x' :: colL r) = none := top_not_cnf t _ _ hg
    refine ⟨col x', colL r, ?_, ?_⟩
    · show mergeA (col x' :: colL r) = LC.andL (col x' :: colL r)
      exact mergeA_none _ hn
    · exact mem_colrep (Lay t true) (x :: l) (x' :: r) ⟨x', r, rfl, hx, hl'⟩
        (fun y y' hy hy' => lay_rep t true y y' (hl y hy) hy')

mutual
/-- Replacing the DNF leaves by as many CNF leaves is a leaf switch. -/
theorem rep_subL : forall (f : LC) (os rest : List LC), AllD f ->
    os.map (fun _ => ()) = (lvD f).map (fun _ => ()) -> (forall o, o ∈ os -> Exists fun C : CNF => o = .cnf C) ->
    Rep f (subL f (os ++ rest)).1 /\ (subL f (os ++ rest)).2 = rest
  | .dnf _, [], _, _, h, _ => by cases h
  | .dnf _, o :: os, rest, _, h, hc => by
    injection h with _ h2
    cases os with
    | nil => exact ⟨hc o (List.Mem.head _), rfl⟩
    | cons _ _ => cases h2
  | .cnf _, _, _, hd, _, _ => False.elim hd
  | .orL l, os, rest, hd, h, hc => by
    have r := repL_subL l os rest hd h hc
    exact ⟨⟨(subLL l (os ++ rest)).1, rfl, r.1⟩, r.2⟩
  | .andL l, os, rest, hd, h, hc => by
    have r := repL_subL l os rest hd h hc
    exact ⟨⟨(subLL l (os ++ rest)).1, rfl, r.1⟩, r.2⟩
theorem repL_subL : forall (l : List LC) (os rest : List LC), AllDL l ->
    os.map (fun _ => ()) = (lvDL l).map (fun _ => ()) -> (forall o, o ∈ os -> Exists fun C : CNF => o = .cnf C) ->
    RepL l (subLL l (os ++ rest)).1 /\ (subLL l (os ++ rest)).2 = rest
  | [], [], _, _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, _, h, _ => by cases h
  | f :: l, os, rest, hd, h, hc => by
    have h' : os.map (fun _ => ()) = (lvD f).map (fun _ => ()) ++ (lvDL l).map (fun _ => ()) := by
      rw [h]; exact Found.Pnp456.map_app' _ (lvD f) (lvDL l)
    obtain ⟨o1, o2, e, h1, h2⟩ := split_map _ _ _ os h'
    have hc1 : forall o, o ∈ o1 -> Exists fun C : CNF => o = .cnf C := fun o ho => by
      rw [e] at hc; exact hc o (Found.Pnp362.mem_app_l _ _ ho)
    have hc2 : forall o, o ∈ o2 -> Exists fun C : CNF => o = .cnf C := fun o ho => by
      rw [e] at hc; exact hc o (Found.Pnp362.mem_app_r _ _ ho)
    rw [e, app_assoc']
    have r1 := rep_subL f o1 (o2 ++ rest) hd.1 h1 hc1
    have r2 := repL_subL l o2 rest hd.2 h2 hc2
    show RepL (f :: l) ((subL f (o1 ++ (o2 ++ rest))).1 :: (subLL l (subL f (o1 ++ (o2 ++ rest))).2).1) /\
      (subLL l (subL f (o1 ++ (o2 ++ rest))).2).2 = rest
    rw [r1.2]
    exact ⟨⟨_, _, rfl, r1.1, r2.1⟩, r2.2⟩
end

end Found.Pnp458

#print axioms Found.Pnp458.cnf_rep
#print axioms Found.Pnp458.dnf_rep
#print axioms Found.Pnp458.mem_colrep
#print axioms Found.Pnp458.lay_rep
#print axioms Found.Pnp458.rep_subL
#print axioms Found.Pnp458.repL_subL
