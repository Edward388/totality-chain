/-
  lib/acc/AccEncU.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the prefix in window 5's shape
  (Pnp2198 encU, 2026-12-20 01:03 PST). encLP, encRP, encTbP, encTabP, encUP are encL, encR, encTb, encTab, encU of
  Pnp2198 written with encP (= Pnp4.enc) and trP (= Pnp23.tr). catN A ++ r = encLP A r (catN_encL), listI row ++ r =
  encRP row r (listI_encR), catT T ++ r = encTbP T r (catT_encTb), tabI T ++ r = encTabP T r (tabI_encTab), and
  preT t N B ta tm i0 i1 tg K A bs ++ jb = encUP t N B ta tm i0 i1 tg K A bs jb (preT_encU). Well-formed tables:
  tabL g N with g i j < N has N rows, each of length N, all entries < N (tab_wf).
    encLP, encRP, encTbP, encTabP, encUP, catN_encL, listI_encR, catT_encTb, tabI_encTab, preT_encU, tab_lt, tab_wf
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPreChain

namespace LibAccEncU
open LibAccLEnc LibAccLEncT LibAccPreChain LibAccFieldTable LibAccLEncF LibAccTabShape

def encLP : List Nat → List Bool → List Bool
  | [], r => r
  | a :: A, r => encP (trP a) (encLP A r)

def encRP (row : List Nat) (r : List Bool) : List Bool := encP (trP row.length) (encLP row r)

def encTbP : List (List Nat) → List Bool → List Bool
  | [], r => r
  | row :: T, r => encRP row (encTbP T r)

def encTabP (T : List (List Nat)) (r : List Bool) : List Bool := encP (trP T.length) (encTbP T r)

def encUP (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs jb : List Bool) : List Bool :=
  encP (trP t) (encP (trP N) (encP (trP B) (encTabP ta (encTabP tm (encP (trP i0) (encP (trP i1) (encP tg
    (encP (trP K) (encP (trP A.length) (encLP A (encP bs jb)))))))))))

theorem catN_encL : ∀ (A : List Nat) (r : List Bool), catN A ++ r = encLP A r
  | [], _ => rfl
  | a :: A, r => by rw [catN_app, catN_encL A r]; rfl

theorem listI_encR (row : List Nat) (r : List Bool) : listI row ++ r = encRP row r := by
  rw [listI_app, catN_encL]; rfl

theorem catT_encTb : ∀ (T : List (List Nat)) (r : List Bool), catT T ++ r = encTbP T r
  | [], _ => rfl
  | row :: T, r => by rw [catT_app, catT_encTb T r, listI_encR]; rfl

theorem tabI_encTab (T : List (List Nat)) (r : List Bool) : tabI T ++ r = encTabP T r := by
  rw [tabI_app, catT_encTb]; rfl

/-- **The prefix in window 5's shape.** -/
theorem preT_encU (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs jb : List Bool) :
    preT t N B ta tm i0 i1 tg K A bs ++ jb = encUP t N B ta tm i0 i1 tg K A bs jb := by
  rw [preT_chain, listI_app, catN_encL, tabI_encTab, tabI_encTab]
  rfl

theorem tab_lt (g : Nat → Nat → Nat) (N : Nat) (hg : ∀ i j, g i j < N) :
    ∀ r, r ∈ tabL g N → ∀ a, a ∈ r → a < N := by
  intro r hr
  unfold tabL at hr
  exact mem_rowFrom (fun r : List Nat => ∀ a, a ∈ r → a < N) (fun i => rowFrom (g i) 0 N)
    (fun i => mem_rowFrom (fun a : Nat => a < N) (g i) (fun j => hg i j) N 0) N 0 r hr

/-- **Well-formed tables.** -/
theorem tab_wf (g : Nat → Nat → Nat) (N : Nat) (hg : ∀ i j, g i j < N) :
    (tabL g N).length = N ∧ ∀ r, r ∈ tabL g N → r.length = N ∧ ∀ a, a ∈ r → a < N :=
  ⟨len_tabL g N, fun r hr => ⟨rowlen_tabL g N r hr, tab_lt g N hg r hr⟩⟩

end LibAccEncU

#print axioms LibAccEncU.catN_encL
#print axioms LibAccEncU.listI_encR
#print axioms LibAccEncU.catT_encTb
#print axioms LibAccEncU.tabI_encTab
#print axioms LibAccEncU.preT_encU
#print axioms LibAccEncU.tab_lt
#print axioms LibAccEncU.tab_wf
