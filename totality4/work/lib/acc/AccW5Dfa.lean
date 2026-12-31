/-
  lib/acc/AccW5Dfa.lean — T46 shared library, P vs NP cell 5' (round 1560, route E1 step 1). Width-5 automata are
  literal projections of W5-STCONN. A step function f l u a (layer l, input bit u, state a) that keeps the states
  below 5 defines the layered graph Ef f with one edge a -> f l u a per state; its reachability from s0 after n layers
  is exactly the run of the automaton (dfa_w5). With lit_comp (AccW5Lit), every CompG (AccG M) circuit for W5-STCONN
  on m + 2 layers gives a circuit of the same depth and at most as many wires that outputs, on the dual-rail inputs,
  the indicator [b = run f x s0 (m + 2)] for every b < 5 (dfa_comp).
  Reuses beq_symm (AccNatListCnt). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Lit
namespace LibAccW5Dfa
set_option autoImplicit false
open LibAccDepGen (Lay)
open LibAccW5Reach (orN ed rch orN_congr)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (upG CompG gok AccG)
open LibAccW5Sub (xP)
open LibAccW5Lit (dr cstL cvL ixL lit_comp lit_rch lit_ok)
open LibAccNatListCnt (beq_symm)

/-- picking one state out of five. -/
theorem orN_pt (P : Nat → Bool) : ∀ q, q < 5 → orN (fun c => Nat.beq c q && P c) 5 = P q
  | 0, _ => by
    show (((((false || (true && P 0)) || (false && P 1)) || (false && P 2)) || (false && P 3)) || (false && P 4)) = P 0
    cases P 0 <;> rfl
  | 1, _ => by
    show (((((false || (false && P 0)) || (true && P 1)) || (false && P 2)) || (false && P 3)) || (false && P 4)) = P 1
    cases P 1 <;> rfl
  | 2, _ => by
    show (((((false || (false && P 0)) || (false && P 1)) || (true && P 2)) || (false && P 3)) || (false && P 4)) = P 2
    cases P 2 <;> rfl
  | 3, _ => by
    show (((((false || (false && P 0)) || (false && P 1)) || (false && P 2)) || (true && P 3)) || (false && P 4)) = P 3
    cases P 3 <;> rfl
  | 4, _ => by
    show (((((false || (false && P 0)) || (false && P 1)) || (false && P 2)) || (false && P 3)) || (true && P 4)) = P 4
    cases P 4 <;> rfl
  | q + 5, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 5 q))

/-- the run of the automaton. -/
def run (f : Nat → Bool → Nat → Nat) (x : Nat → Bool) (s0 : Nat) : Nat → Nat
  | 0 => s0
  | n + 1 => f n (x n) (run f x s0 n)

/-- the automaton graph: one edge a -> f l u a. -/
def Ef (f : Nat → Bool → Nat → Nat) (l : Nat) (u : Bool) (a b : Nat) : Bool := Nat.beq b (f l u a)

theorem run_lt (f : Nat → Bool → Nat → Nat) (hf : ∀ l u a, a < 5 → f l u a < 5) (x : Nat → Bool) (s0 : Nat)
    (hs : s0 < 5) : ∀ n, run f x s0 n < 5
  | 0 => hs
  | n + 1 => hf n (x n) _ (run_lt f hf x s0 hs n)

/-- **dfa_w5**: reachability in the automaton graph is the run. -/
theorem dfa_w5 (f : Nat → Bool → Nat → Nat) (hf : ∀ l u a, a < 5 → f l u a < 5) (x X : Nat → Bool)
    (hX : ∀ i a b, a < 5 → b < 5 → ed X i a b = Ef f i (x i) a b) (s0 : Nat) (hs : s0 < 5) :
    ∀ n b, b < 5 → rch X n s0 b = Nat.beq b (run f x s0 n)
  | 0, b, _ => beq_symm s0 b
  | n + 1, b, hb => by
    show orN (fun c => rch X n s0 c && ed X n c b) 5 = Nat.beq b (f n (x n) (run f x s0 n))
    rw [orN_congr _ (fun c => Nat.beq c (run f x s0 n) && Nat.beq b (f n (x n) c)) 5
      (fun c hc => by rw [dfa_w5 f hf x X hX s0 hs n c hc, hX n c b hc hb, beq_symm c]; rfl)]
    exact orN_pt (fun c => Nat.beq b (f n (x n) c)) _ (run_lt f hf x s0 hs n)

/-- **dfa_comp**: every width-5 automaton on m + 2 bits inherits every CompG (AccG M) circuit of W5-STCONN. -/
theorem dfa_comp (M : Nat) (hM : 0 < M) (m D W : Nat) (hC : CompG (AccG M) (m + 2) D W)
    (f : Nat → Bool → Nat → Nat) (hf : ∀ l u a, a < 5 → f l u a < 5) (s0 : Nat) (hs : s0 < 5) :
    ∃ C : List (Lay × Nat), okC (2 * (m + 2)) C ∧ lastK (2 * (m + 2)) C = 25 ∧ len C ≤ D ∧ wC C ≤ W ∧
      gok (AccG M) C ∧ ∀ (x : Nat → Bool) (b : Nat), b < 5 →
        upG (strip C) (fun j => bI (dr x j)) (5 * s0 + b) = bI (Nat.beq b (run f x s0 (m + 2))) :=
  match lit_comp M hM m D W hC (Ef f) with
  | ⟨C, h1, h2, h3, h4, h5, h6⟩ => ⟨C, h1, h2, h3, h4, h5, fun x b hb => by
      rw [h6 x s0 b hs hb, lit_rch (Ef f) x (xP (cstL (Ef f)) (cvL (Ef f)) (ixL (Ef f)) (dr x))
          (fun l a b ha hb => lit_ok (Ef f) x l a b ha hb) (m + 2) s0 b hb,
        dfa_w5 f hf x _ (fun i a b ha hb => lit_ok (Ef f) x i a b ha hb) s0 hs (m + 2) b hb]⟩

end LibAccW5Dfa

#print axioms LibAccW5Dfa.orN_pt
#print axioms LibAccW5Dfa.run_lt
#print axioms LibAccW5Dfa.dfa_w5
#print axioms LibAccW5Dfa.dfa_comp
