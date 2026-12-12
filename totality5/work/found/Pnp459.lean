/-
  T330 piece 459. found/Pnp459 -- one level of the depth reduction on one region (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.4).

  Wd k g says that every clause and every term of every leaf of g has at most k literals; collapse
  keeps it (wd_col). The outputs of the switching algorithm on a region are CNF leaves (out_cnf) of
  width at most k (out_wd), as many as the DNFs (out_len). Hence for a layered circuit f with DNF
  leaves only, Lay (t + 1) b f, and a region pm containing an assignment a consistent with rho,
  the collapsed region circuit col (regC k f rho pm) is layered with t levels, has leaves of width
  at most k, and has the value of f at a (lay_region).
    * Wd, WdL;
    * wdL_mem, mem_catC, mem_catD, wd_mergeA, wd_mergeO, wd_col, wdL_col, out_cnf, out_wd, map_unit,
      wd_subL, wdL_subL, lay_region.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp458
import found.Pnp329
import found.Pnp337
import found.Pnp339
import found.Pnp344
import found.Pnp362
import found.Pnp368
import found.Pnp381
import found.Pnp383
import found.Pnp384
import found.Pnp385
import found.Pnp451
import found.Pnp455
import found.Pnp456
import found.Pnp457

namespace Found.Pnp459

open Found.RootComp (CNF)
open Found.Pnp329 (Cons)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp339 (ct)
open Found.Pnp344 (updL)
open Found.Pnp362 (mem_app_l mem_app_r mem_app_inv)
open Found.Pnp368 (mem_map')
open Found.Pnp381 (catC catD)
open Found.Pnp383 (LC evC allCnf allDnf mergeA mergeO col colL all_cnf_ev all_dnf_ev ev_col)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD lvDL)
open Found.Pnp451 (InReg)
open Found.Pnp455 (regOut reg_out out_width cstL walk)
open Found.Pnp456 (AllD AllDL subL subLL split_map app_assoc' map_app')
open Found.Pnp457 (regC regC_ev app_nil')
open Found.Pnp458 (lay_rep rep_subL)

mutual
def Wd (k : Nat) : LC -> Prop
  | .dnf D => forall t, t ∈ D -> t.length <= k
  | .cnf C => forall c, c ∈ C -> c.length <= k
  | .orL l => WdL k l
  | .andL l => WdL k l
def WdL (k : Nat) : List LC -> Prop
  | [] => True
  | f :: l => Wd k f /\ WdL k l
end

theorem wdL_mem (k : Nat) : forall l : List LC, WdL k l -> forall x, x ∈ l -> Wd k x
  | [], _, _, hx => nomatch hx
  | y :: l, h, x, hx => by
    cases hx with
    | head => exact h.1
    | tail _ h2 => exact wdL_mem k l h.2 x h2

theorem mem_catC (P : Found.RootComp.Clause -> Prop) : forall Cs : List CNF, (forall C, C ∈ Cs -> forall c, c ∈ C -> P c) ->
    forall c, c ∈ catC Cs -> P c
  | [], _, _, hc => nomatch hc
  | C :: Cs, h, c, hc => by
    cases mem_app_inv C (catC Cs) hc with
    | inl h1 => exact h C (List.Mem.head _) c h1
    | inr h2 => exact mem_catC P Cs (fun C' hC => h C' (List.Mem.tail _ hC)) c h2

theorem mem_catD (P : Found.Pnp337.Term -> Prop) : forall Ds : List DNF, (forall D, D ∈ Ds -> forall c, c ∈ D -> P c) ->
    forall c, c ∈ catD Ds -> P c
  | [], _, _, hc => nomatch hc
  | D :: Ds, h, c, hc => by
    cases mem_app_inv D (catD Ds) hc with
    | inl h1 => exact h D (List.Mem.head _) c h1
    | inr h2 => exact mem_catD P Ds (fun D' hD => h D' (List.Mem.tail _ hD)) c h2

theorem wd_mergeA (k : Nat) (l : List LC) (h : WdL k l) : Wd k (mergeA l) := by
  unfold mergeA
  cases e : allCnf l with
  | none => exact h
  | some Cs =>
    show forall c, c ∈ catC Cs -> c.length <= k
    refine mem_catC (fun c => c.length <= k) Cs (fun C hC => ?_)
    have hm : LC.cnf C ∈ l := by
      rw [← all_cnf_ev l Cs e]; exact mem_map' LC.cnf Cs C hC
    exact wdL_mem k l h _ hm

theorem wd_mergeO (k : Nat) (l : List LC) (h : WdL k l) : Wd k (mergeO l) := by
  unfold mergeO
  cases e : allDnf l with
  | none => exact h
  | some Ds =>
    show forall c, c ∈ catD Ds -> c.length <= k
    refine mem_catD (fun c => c.length <= k) Ds (fun D hD => ?_)
    have hm : LC.dnf D ∈ l := by
      rw [← all_dnf_ev l Ds e]; exact mem_map' LC.dnf Ds D hD
    exact wdL_mem k l h _ hm

mutual
theorem wd_col (k : Nat) : forall f : LC, Wd k f -> Wd k (col f)
  | .dnf _, h => h
  | .cnf _, h => h
  | .orL l, h => wd_mergeO k (colL l) (wdL_col k l h)
  | .andL l, h => wd_mergeA k (colL l) (wdL_col k l h)
theorem wdL_col (k : Nat) : forall l : List LC, WdL k l -> WdL k (colL l)
  | [], _ => True.intro
  | f :: l, h => And.intro (wd_col k f h.1) (wdL_col k l h.2)
end

/-- The outputs are CNF leaves. -/
theorem out_cnf (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (m : List Bool)
    (o : LC), o ∈ regOut k Ds rho p m -> Exists fun C : CNF => o = .cnf C
  | [], _, _, _, _, h => nomatch h
  | _ :: _, _, _, [], _, h => nomatch h
  | D :: Ds, rho, p, false :: m, o, h => by
    cases h with
    | head => exact ⟨_, rfl⟩
    | tail _ h' => exact out_cnf k Ds rho p m o h'
  | D :: Ds, rho, p, true :: m, o, h => by
    cases h with
    | head =>
      cases (walk (ct D rho) p).1 with
      | true => exact ⟨[], rfl⟩
      | false => exact ⟨[[]], rfl⟩
    | tail _ h' => exact out_cnf k Ds _ _ m o h'

theorem out_wd (k : Nat) (Ds : List DNF) (rho : Nat -> Option Bool) (p : List (Nat × Bool)) (m : List Bool)
    (o : LC) (h : o ∈ regOut k Ds rho p m) : Wd k o := by
  obtain ⟨C, e⟩ := out_cnf k Ds rho p m o h
  subst e
  exact out_width k Ds rho p m C h

theorem map_unit {α β γ : Type} (f : α -> γ) (g : β -> γ) : forall (l1 : List α) (l2 : List β),
    l1.map f = l2.map g -> l1.map (fun _ => ()) = l2.map (fun _ => ())
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: l1, _ :: l2, h => by
    injection h with _ h2
    exact congrArg (List.cons ()) (map_unit f g l1 l2 h2)

mutual
/-- Leaves of width at most k put in place of the DNF leaves give width at most k. -/
theorem wd_subL (k : Nat) : forall (f : LC) (os rest : List LC), AllD f ->
    os.map (fun _ => ()) = (lvD f).map (fun _ => ()) -> (forall o, o ∈ os -> Wd k o) ->
    Wd k (subL f (os ++ rest)).1 /\ (subL f (os ++ rest)).2 = rest
  | .dnf _, [], _, _, h, _ => by cases h
  | .dnf _, o :: os, rest, _, h, hw => by
    injection h with _ h2
    cases os with
    | nil => exact ⟨hw o (List.Mem.head _), rfl⟩
    | cons _ _ => cases h2
  | .cnf _, _, _, hd, _, _ => False.elim hd
  | .orL l, os, rest, hd, h, hw => wdL_subL k l os rest hd h hw
  | .andL l, os, rest, hd, h, hw => wdL_subL k l os rest hd h hw
theorem wdL_subL (k : Nat) : forall (l : List LC) (os rest : List LC), AllDL l ->
    os.map (fun _ => ()) = (lvDL l).map (fun _ => ()) -> (forall o, o ∈ os -> Wd k o) ->
    WdL k (subLL l (os ++ rest)).1 /\ (subLL l (os ++ rest)).2 = rest
  | [], [], _, _, _, _ => ⟨True.intro, rfl⟩
  | [], _ :: _, _, _, h, _ => by cases h
  | f :: l, os, rest, hd, h, hw => by
    have h' : os.map (fun _ => ()) = (lvD f).map (fun _ => ()) ++ (lvDL l).map (fun _ => ()) := by
      rw [h]; exact map_app' _ (lvD f) (lvDL l)
    obtain ⟨o1, o2, e, h1, h2⟩ := split_map _ _ _ os h'
    have hw1 : forall o, o ∈ o1 -> Wd k o := fun o ho => by
      rw [e] at hw; exact hw o (mem_app_l _ _ ho)
    have hw2 : forall o, o ∈ o2 -> Wd k o := fun o ho => by
      rw [e] at hw; exact hw o (mem_app_r _ _ ho)
    rw [e, app_assoc']
    have r1 := wd_subL k f o1 (o2 ++ rest) hd.1 h1 hw1
    have r2 := wdL_subL k l o2 rest hd.2 h2 hw2
    show WdL k ((subL f (o1 ++ (o2 ++ rest))).1 :: (subLL l (subL f (o1 ++ (o2 ++ rest))).2).1) /\
      (subLL l (subL f (o1 ++ (o2 ++ rest))).2).2 = rest
    rw [r1.2]
    exact ⟨⟨r1.1, r2.1⟩, r2.2⟩
end

/-- One level of the depth reduction on the region of an assignment. -/
theorem lay_region (k t : Nat) (b : Bool) (f : LC) (hl : Lay (t + 1) b f) (hf : AllD f) (a : Nat -> Bool)
    (rho : Nat -> Option Bool) (pm : List (Nat × Bool) × List Bool) (hc : Cons a rho)
    (hr : InReg k a (lvD f) rho pm) :
    Lay t b (col (regC k f rho pm)) /\ Wd k (col (regC k f rho pm)) /\
      evC a (col (regC k f rho pm)) = evC a f := by
  have hv := reg_out k a (lvD f) rho pm hc hr
  have hu := map_unit _ _ _ _ hv
  have hrep := rep_subL f (regOut k (lvD f) rho pm.1 pm.2) [] hf hu (out_cnf k (lvD f) rho pm.1 pm.2)
  have hwd := wd_subL k f (regOut k (lvD f) rho pm.1 pm.2) [] hf hu (out_wd k (lvD f) rho pm.1 pm.2)
  rw [app_nil'] at hrep hwd
  refine ⟨lay_rep t b f _ hl hrep.1, wd_col k _ hwd.1, ?_⟩
  rw [ev_col]
  exact regC_ev k a f hf rho pm hc hr

end Found.Pnp459

#print axioms Found.Pnp459.wdL_mem
#print axioms Found.Pnp459.mem_catC
#print axioms Found.Pnp459.mem_catD
#print axioms Found.Pnp459.wd_mergeA
#print axioms Found.Pnp459.wd_mergeO
#print axioms Found.Pnp459.wd_col
#print axioms Found.Pnp459.wdL_col
#print axioms Found.Pnp459.out_cnf
#print axioms Found.Pnp459.out_wd
#print axioms Found.Pnp459.map_unit
#print axioms Found.Pnp459.wd_subL
#print axioms Found.Pnp459.wdL_subL
#print axioms Found.Pnp459.lay_region
