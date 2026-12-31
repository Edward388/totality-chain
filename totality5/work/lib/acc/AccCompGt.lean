/-
  lib/acc/AccCompGt.lean — T46 shared library (P vs NP cell 5' round 1706, gate-count form of LibAccW5SplitG.CompG,
  asked by window 5 on 2026-12-29 18:20 for the bridge powlb_of_gates). gC L is the number of gates of a layered
  circuit (sum of the layer sizes K); CompGt G n D S is CompG G n D W with the wire bound replaced by the gate bound
  gC L ≤ S. Monotone in D and S (w5_monoGt), so LibAccAmpW5.mag applies to it once a Split is given.
    gC, CompGt, w5_monoGt, gC_app, compGt_of_compG
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5SplitG

namespace LibAccCompGt
set_option autoImplicit false
open LibAccDepGen (Lay)
open LibAccW5Par (okC lastK strip)
open LibAccW5Split (len wC bI)
open LibAccW5Reach (rch)
open LibAccW5SplitG (upG gok CompG)

/-- number of gates: the sum of the layer sizes. -/
def gC : List (Lay × Nat) → Nat
  | [] => 0
  | (_, K) :: L => K + gC L

theorem gC_app : ∀ (A B : List (Lay × Nat)), gC (A ++ B) = gC A + gC B
  | [], B => (Nat.zero_add (gC B)).symm
  | (l, K) :: A, B => by
    show K + gC (A ++ B) = K + gC A + gC B
    rw [gC_app A B, Nat.add_assoc]

/-- **CompGt G n D S**: a layered circuit with gates in G, at most D layers and at most S gates computes the 25
    reachability bits of every n-layer width-5 graph. -/
def CompGt (G : (Nat → Nat) → Prop) (n D S : Nat) : Prop :=
  ∃ L : List (Lay × Nat), okC (25 * n) L ∧ lastK (25 * n) L = 25 ∧ len L ≤ D ∧ gC L ≤ S ∧ gok G L ∧
    ∀ (x : Nat → Bool) (c d : Nat), c < 5 → d < 5 → upG (strip L) (fun t => bI (x t)) (5 * c + d) = bI (rch x n c d)

theorem w5_monoGt (G : (Nat → Nat) → Prop) : LibAccAmpW5.Mono (CompGt G) := fun _ _ _ _ _ hC hD hS =>
  match hC with
  | ⟨L, h1, h2, h3, h4, h5, h6⟩ => ⟨L, h1, h2, Nat.le_trans h3 hD, Nat.le_trans h4 hS, h5, h6⟩

/-- a wire-bounded circuit whose gate count is bounded by a function of its wire count is gate-bounded. -/
theorem compGt_of_compG (G : (Nat → Nat) → Prop) (bnd : Nat → Nat) (hb : ∀ a b, a ≤ b → bnd a ≤ bnd b)
    (hgw : ∀ L : List (Lay × Nat), gC L ≤ bnd (wC L)) (n D W : Nat) (h : CompG G n D W) : CompGt G n D (bnd W) :=
  match h with
  | ⟨L, h1, h2, h3, h4, h5, h6⟩ => ⟨L, h1, h2, h3, Nat.le_trans (hgw L) (hb _ _ h4), h5, h6⟩

end LibAccCompGt

#print axioms LibAccCompGt.gC_app
#print axioms LibAccCompGt.w5_monoGt
#print axioms LibAccCompGt.compGt_of_compG
