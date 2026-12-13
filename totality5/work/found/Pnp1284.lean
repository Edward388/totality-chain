/-
  T330 piece 1284. found/Pnp1284 -- the block graph as a list of pages (route (a)-2, step (viii),
  part (b): the path page j - 1 -> j (pathPg, a page) and the 2k register pages pgB r e of Pnp1267
  make the list Gb of 2k + 1 pages (gb_page, gb_len). On the true skeleton the toucher entry segT of
  register r is the page edge pgB r e, or j when there is none (segT_true), so every entry of the
  predecessor list prH of block i is an edge of Gb into i (prH_edge)).

  pathPg, pgsL, Gb; path_page, mem_pgsL, gb_page, len_pgsL, gb_len, segT_true, mem_prR, mem_appLp,
  mem_appRp, pg_mem, prH_edge.
    * Gb; gb_page, gb_len, segT_true, prH_edge.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1267
import found.Pnp1283

namespace Found.Pnp1284

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp692 (lastB)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP touchH skL nthP_skL)
open Found.Pnp741 (dflt segT prR prH)
open Found.Pnp762 (Page)
open Found.Pnp1223 (Edge)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)
open Found.Pnp1254 (skT lastH_true)
open Found.Pnp1267 (pgB block_page)

/-- The path page j - 1 -> j. -/
def pathPg : Nat -> Option Nat
  | 0 => none
  | v + 1 => some v

def pgsL (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) :
    Nat -> List (Nat -> Option Nat)
  | 0 => []
  | r + 1 => pgsL mw xw p b sz c r ++ [pgB mw xw p b sz c r 0, pgB mw xw p b sz c r 1]

/-- The block graph: the path page and the 2k register pages. -/
def Gb (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat) :
    List (Nat -> Option Nat) := pathPg :: pgsL mw xw p b sz c k

theorem path_page : Page pathPg := by
  refine And.intro (fun j w h => ?_) (fun j j' w w' h h' h1 h2 => ?_)
  · cases j with
    | zero => cases h
    | succ v =>
      have e : v = w := Option.some.inj h
      rw [<- e]; exact Nat.lt_succ_self v
  · cases j with
    | zero => cases h
    | succ v =>
      have e : v = w := Option.some.inj h
      rw [<- e] at h1
      exact absurd (Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ h2)) (Nat.lt_irrefl v)

theorem mem_pgsL (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
    (pg : Nat -> Option Nat) : forall k, pg ∈ pgsL mw xw p b sz c k ->
      Exists fun r => Exists fun e => pg = pgB mw xw p b sz c r e
  | 0, h => nomatch h
  | k + 1, h => by
    cases Found.Pnp687.mem_app_inv _ _ h with
    | inl q => exact mem_pgsL mw xw p b sz c pg k q
    | inr q =>
      cases q with
      | head => exact ⟨k, 0, rfl⟩
      | tail _ q' =>
        cases q' with
        | head => exact ⟨k, 1, rfl⟩
        | tail _ q'' => exact nomatch q''

theorem gb_page (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hb : 1 <= sz)
    (c : Cfg) (k : Nat) (pg : Nat -> Option Nat) (h : pg ∈ Gb mw xw p b sz c k) : Page pg := by
  cases h with
  | head => exact path_page
  | tail _ h' =>
    obtain ⟨r, e, ep⟩ := mem_pgsL mw xw p b sz c pg k h'
    rw [ep]; exact block_page mw xw p b sz hb c r e

theorem len_pgsL (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) :
    forall k, (pgsL mw xw p b sz c k).length = k + k
  | 0 => rfl
  | k + 1 => by
    show (pgsL mw xw p b sz c k ++ [_, _]).length = k + 1 + (k + 1)
    rw [Found.Pnp668.len_app, len_pgsL mw xw p b sz c k]
    show k + k + 2 = k + 1 + (k + 1)
    rw [Nat.add_assoc k 1 (k + 1), Nat.add_comm 1 (k + 1)]
    rfl

theorem gb_len (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k : Nat) :
    (Gb mw xw p b sz c k).length = k + k + 1 :=
  congrArg Nat.succ (len_pgsL mw xw p b sz c k)

/-- On the true skeleton a toucher entry is the page edge, or j when there is none. -/
theorem segT_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
    (k r i w j : Nat) (hr : r < k) :
    segT sz (skT mw xw p b sz c k) r i w j = dflt (pgB mw xw p b sz c r i w) j := by
  show dflt (lastB (touchH sz (skT mw xw p b sz c k) r (segI sz (nthP (skT mw xw p b sz c k w) r).1 + i)) w) j = _
  rw [lastH_true mw xw p b sz c k r _ w hr]
  have e : (nthP (skT mw xw p b sz c k w) r).1 = beta mw xw p b sz c r w := by
    show (nthP (skL _ k) r).1 = _
    rw [nthP_skL _ k r hr]
  rw [e]
  rfl

theorem mem_prR (b : Nat) (H : Nat -> List (Prod Nat Nat)) (w j u : Nat) :
    forall r, u ∈ prR b H w j r -> Exists fun r' => r' < r /\ (u = segT b H r' 0 w j \/ u = segT b H r' 1 w j)
  | 0, h => nomatch h
  | r + 1, h => by
    cases Found.Pnp687.mem_app_inv _ _ h with
    | inl q =>
      obtain ⟨r', hr', e⟩ := mem_prR b H w j u r q
      exact ⟨r', Nat.lt_succ_of_lt hr', e⟩
    | inr q =>
      cases q with
      | head => exact ⟨r, Nat.lt_succ_self r, Or.inl rfl⟩
      | tail _ q' =>
        cases q' with
        | head => exact ⟨r, Nat.lt_succ_self r, Or.inr rfl⟩
        | tail _ q'' => exact nomatch q''

theorem mem_appLp {β : Type} {x : β} : forall (A B : List β), x ∈ A -> x ∈ A ++ B
  | [], _, h => nomatch h
  | _ :: A, B, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_appLp A B h')

theorem mem_appRp {β : Type} {x : β} : forall (A B : List β), x ∈ B -> x ∈ A ++ B
  | [], _, h => h
  | _ :: A, B, h => List.Mem.tail _ (mem_appRp A B h)

theorem pg_mem (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
    (r e : Nat) (he : e < 2) : forall k, r < k -> pgB mw xw p b sz c r e ∈ pgsL mw xw p b sz c k
  | 0, h => absurd h (Nat.not_lt_zero r)
  | k + 1, h => by
    cases Nat.lt_or_ge r k with
    | inl hl => exact mem_appLp _ _ (pg_mem mw xw p b sz c r e he k hl)
    | inr hg =>
      have er : r = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [er]
      refine mem_appRp _ _ ?_
      cases e with
      | zero => exact List.Mem.head _
      | succ e' =>
        cases e' with
        | zero => exact List.Mem.tail _ (List.Mem.head _)
        | succ e'' => exact absurd he (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le e''))))

/-- Every entry of the predecessor list of block i on the true skeleton is an edge of Gb into i. -/
theorem prH_edge (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
    (k i u : Nat) (h : u ∈ prH sz k (skT mw xw p b sz c k) i) : Edge (Gb mw xw p b sz c k) u i := by
  cases i with
  | zero => exact nomatch h
  | succ j =>
    have path : Edge (Gb mw xw p b sz c k) j (j + 1) := ⟨pathPg, List.Mem.head _, rfl⟩
    cases h with
    | head => exact path
    | tail _ h' =>
      obtain ⟨r, hr, eu⟩ := mem_prR sz (skT mw xw p b sz c k) (j + 1) j u k h'
      have go : forall e, e < 2 -> u = segT sz (skT mw xw p b sz c k) r e (j + 1) j ->
          Edge (Gb mw xw p b sz c k) u (j + 1) := by
        intro e he hu
        rw [segT_true mw xw p b sz c k r e (j + 1) j hr] at hu
        cases hq : pgB mw xw p b sz c r e (j + 1) with
        | none => rw [hq] at hu; rw [hu]; exact path
        | some w =>
          rw [hq] at hu
          have hw : u = w := hu
          rw [hw]
          exact ⟨pgB mw xw p b sz c r e, List.Mem.tail _ (pg_mem mw xw p b sz c r e he k hr), hq⟩
      cases eu with
      | inl q => exact go 0 (Nat.zero_lt_succ 1) q
      | inr q => exact go 1 (Nat.lt_succ_self 1) q

end Found.Pnp1284

#print axioms Found.Pnp1284.path_page
#print axioms Found.Pnp1284.mem_pgsL
#print axioms Found.Pnp1284.gb_page
#print axioms Found.Pnp1284.len_pgsL
#print axioms Found.Pnp1284.gb_len
#print axioms Found.Pnp1284.segT_true
#print axioms Found.Pnp1284.mem_prR
#print axioms Found.Pnp1284.mem_appLp
#print axioms Found.Pnp1284.mem_appRp
#print axioms Found.Pnp1284.pg_mem
#print axioms Found.Pnp1284.prH_edge
