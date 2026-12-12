/-
  T330 piece 762. found/Pnp762 -- the block graph is a multi-pushdown graph (route (a)-2, step (vii):
  the class H_r of Paul, Pippenger, Szemeredi and Trotter whose segregators PPST bound).

  A page is a partial predecessor map pg on 1, ..., n (at most one predecessor per vertex, always
  earlier) whose edges do not cross: if w -> j and w' -> j' are edges with w < w' < j then j' <= j
  (Page; the class H_1 of PPST, as defined in Santhanam, ECCC TR01-022, Section 2). A graph is in
  H_r when its edges are the path edges j - 1 -> j and the edges of r pages. Register r of the
  block graph gives two pages, one for each window segment segI beta_j + e (e = 0, 1) (pgB):
  each is a page by Pnp728.noncross (block_page). Every stack predecessor of a block is an edge of
  one of these 2k pages (predsR_page), so the block graph of a k-register program is in H_2k.
    * Page, pgB; pgB_lt, block_page, optL_some, segP_page, predsR_page.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp729

namespace Found.Pnp762

open Found.Pnp20 (Ins Cfg)
open Found.Pnp692 (lastB lastB_some)
open Found.Pnp702 (touchS)
open Found.Pnp707 (segI)
open Found.Pnp714 (beta optL segP predsR mem_one)
open Found.Pnp687 (mem_app_inv)
open Found.Pnp728 (noncross)

/-- A page: at most one earlier predecessor per vertex, and no two edges cross. -/
def Page (pg : Nat -> Option Nat) : Prop :=
  (forall j w, pg j = some w -> w < j) /\
  (forall j j' w w', pg j = some w -> pg j' = some w' -> w < w' -> w' < j -> j' <= j)

/-- Page (r, e) of the block graph: the last toucher of window segment segI beta_j + e. -/
def pgB (p : List Ins) (b : Nat) (c : Cfg) (r e : Nat) (j : Nat) : Option Nat :=
  lastB (touchS p b c r (segI b (beta p b c r j) + e)) j

theorem pgB_lt (p : List Ins) (b : Nat) (c : Cfg) (r e j w : Nat) (h : pgB p b c r e j = some w) : w < j :=
  (lastB_some _ j w h).1

theorem block_page (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (r e : Nat) : Page (pgB p b c r e) := by
  refine And.intro (pgB_lt p b c r e) (fun j j' w w' hw hw' h1 h2 => ?_)
  cases Nat.lt_or_ge j j' with
  | inr hg => exact hg
  | inl hl =>
    exact absurd (noncross p b hb c r _ _ w w' j j' hw hw' (Nat.le_add_right _ e) h1 h2 hl) (fun f => f)

theorem optL_some (o : Option Nat) (i : Nat) (h : i ∈ optL o) : o = some i := by
  cases o with
  | none => cases h
  | some w => rw [mem_one h]

theorem segP_page (p : List Ins) (b : Nat) (c : Cfg) (r j i : Nat) (h : i ∈ segP p b c r j) :
    pgB p b c r 0 j = some i \/ pgB p b c r 1 j = some i := by
  cases mem_app_inv _ _ h with
  | inl h1 => exact Or.inl (optL_some _ i h1)
  | inr h2 => exact Or.inr (optL_some _ i h2)

/-- Every stack predecessor of block j is an edge of one of the 2k pages. -/
theorem predsR_page (p : List Ins) (b : Nat) (c : Cfg) (j i : Nat) : forall k, i ∈ predsR p b c j k ->
    Exists fun r => r < k /\ (pgB p b c r 0 j = some i \/ pgB p b c r 1 j = some i)
  | 0, h => nomatch h
  | k + 1, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      have ⟨r, hr, hp⟩ := predsR_page p b c j i k h1
      exact ⟨r, Nat.lt_succ_of_lt hr, hp⟩
    | inr h2 => exact ⟨k, Nat.lt_succ_self k, segP_page p b c k j i h2⟩

end Found.Pnp762

#print axioms Found.Pnp762.pgB_lt
#print axioms Found.Pnp762.block_page
#print axioms Found.Pnp762.optL_some
#print axioms Found.Pnp762.segP_page
#print axioms Found.Pnp762.predsR_page
