/-
  T330 piece 1267. found/Pnp1267 -- (Pnp762 for the short-read machine of Pnp1237) the block graph is a multi-pushdown graph (route (a)-2, step (vii):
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
import found.Pnp762
import found.Pnp1266

namespace Found.Pnp1267

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp762 (Page optL_some)

open Found.Pnp20 (Cfg)
open Found.Pnp692 (lastB lastB_some)
open Found.Pnp1245 (touchS)
open Found.Pnp707 (segI)
open Found.Pnp1249 (beta)
open Found.Pnp714 (optL)
open Found.Pnp1249 (segP)
open Found.Pnp1249 (predsR)
open Found.Pnp714 (mem_one)
open Found.Pnp687 (mem_app_inv)
open Found.Pnp1250 (noncross)

/-- Page (r, e) of the block graph: the last toucher of window segment segI beta_j + e. -/
def pgB (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r e : Nat) (j : Nat) : Option Nat :=
  lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r j) + e)) j

theorem pgB_lt (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r e j w : Nat) (h : pgB mw xw p b sz c r e j = some w) : w < j :=
  (lastB_some _ j w h).1

theorem block_page (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hb : 1 <= sz) (c : Cfg) (r e : Nat) : Page (pgB mw xw p b sz c r e) := by
  refine And.intro (pgB_lt mw xw p b sz c r e) (fun j j' w w' hw hw' h1 h2 => ?_)
  cases Nat.lt_or_ge j j' with
  | inr hg => exact hg
  | inl hl =>
    exact absurd (noncross mw xw p b sz hb c r _ _ w w' j j' hw hw' (Nat.le_add_right _ e) h1 h2 hl) (fun f => f)

theorem segP_page (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r j i : Nat) (h : i ∈ segP mw xw p b sz c r j) :
    pgB mw xw p b sz c r 0 j = some i \/ pgB mw xw p b sz c r 1 j = some i := by
  cases mem_app_inv _ _ h with
  | inl h1 => exact Or.inl (optL_some _ i h1)
  | inr h2 => exact Or.inr (optL_some _ i h2)

/-- Every stack predecessor of block j is an edge of one of the 2k pages. -/
theorem predsR_page (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (j i : Nat) : forall k, i ∈ predsR mw xw p b sz c j k ->
    Exists fun r => r < k /\ (pgB mw xw p b sz c r 0 j = some i \/ pgB mw xw p b sz c r 1 j = some i)
  | 0, h => nomatch h
  | k + 1, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      have ⟨r, hr, hp⟩ := predsR_page mw xw p b sz c j i k h1
      exact ⟨r, Nat.lt_succ_of_lt hr, hp⟩
    | inr h2 => exact ⟨k, Nat.lt_succ_self k, segP_page mw xw p b sz c k j i h2⟩

end Found.Pnp1267

#print axioms Found.Pnp1267.pgB_lt
#print axioms Found.Pnp1267.block_page
#print axioms Found.Pnp1267.segP_page
#print axioms Found.Pnp1267.predsR_page
