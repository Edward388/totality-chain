/-
  lib/acc/AccGipW5.lean — T46 shared library, P vs NP cell 5' (round 1561, route E1 step 2). Generalized inner product
  is a width-5 automaton, hence a projection of W5-STCONN. Rows i of K + 1 bits sit at layers (K + 1) i + j; the
  state (0, 1 when a holds; 2, 3 otherwise, plus p) holds the parity p of the finished rows and the AND a of the current row so far (mid), and the last
  bit of a row folds a into p (last). run_row: after (K + 1) r layers from state 0 the state is [gip], where
  gip x K r is the parity over r rows of the AND of their K + 1 bits. gip_comp: every CompG (AccG M) circuit for
  W5-STCONN on (K + 1) r layers gives one of the same depth and at most as many wires computing GIP_{K+1} on r rows
  (output gate 0 = reachability 0 -> 0 = not GIP, dual-rail inputs). So any NOF or SYM-of-ANDs lower bound for GIP is one for W5.
  Reuses beq_lt (AccDelIn), beq_self (ModN). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Dfa
namespace LibAccGipW5
set_option autoImplicit false
open LibMod (md md_of_lt md_add_mul beq_self)
open LibAccDelIn (beq_lt)
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (upG CompG gok AccG)
open LibAccW5Lit (dr)
open LibAccW5Dfa (run dfa_comp)

def mid (u : Bool) : Nat → Nat
  | 0 => cond u 0 2
  | 1 => cond u 1 3
  | 2 => 2
  | 3 => 3
  | s + 4 => s + 4

def last (u : Bool) : Nat → Nat
  | 0 => cond u 1 0
  | 1 => cond u 0 1
  | 2 => 0
  | 3 => 1
  | s + 4 => s + 4

def gstep (K l : Nat) (u : Bool) (s : Nat) : Nat := cond (Nat.beq (md (K + 1) l) K) (last u s) (mid u s)

theorem gstep_lt (K l : Nat) (u : Bool) (s : Nat) (hs : s < 5) : gstep K l u s < 5 := by
  unfold gstep
  match s, hs with
  | 0, _ => cases Nat.beq (md (K + 1) l) K <;> cases u <;> decide
  | 1, _ => cases Nat.beq (md (K + 1) l) K <;> cases u <;> decide
  | 2, _ => cases Nat.beq (md (K + 1) l) K <;> cases u <;> decide
  | 3, _ => cases Nat.beq (md (K + 1) l) K <;> cases u <;> decide
  | 4, _ => cases Nat.beq (md (K + 1) l) K <;> cases u <;> decide
  | s + 5, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 5 s))

def enc (p a : Bool) : Nat := cond a (bI p) (2 + bI p)

theorem mid_enc (p a u : Bool) : mid u (enc p a) = enc p (a && u) := by
  cases p <;> cases a <;> cases u <;> rfl

theorem last_enc (p a u : Bool) : last u (enc p a) = enc (xor p (a && u)) true := by
  cases p <;> cases a <;> cases u <;> rfl

/-- the AND of the first j bits of row i. -/
def rowA (x : Nat → Bool) (K i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => rowA x K i j && x ((K + 1) * i + j)

/-- **gip**: parity over r rows of the AND of their K + 1 bits. -/
def gip (x : Nat → Bool) (K : Nat) : Nat → Bool
  | 0 => false
  | r + 1 => xor (gip x K r) (rowA x K r (K + 1))

theorem md_pos (K i j : Nat) (hj : j < K + 1) : md (K + 1) ((K + 1) * i + j) = j := by
  have e : (K + 1) * i + j = j + (K + 1) * i := Nat.add_comm _ _
  rw [e, md_add_mul (Nat.zero_lt_succ K), md_of_lt (Nat.zero_lt_succ K) hj]

theorem run_in (x : Nat → Bool) (K i : Nat) (hr : run (gstep K) x 0 ((K + 1) * i) = enc (gip x K i) true) :
    ∀ j, j ≤ K → run (gstep K) x 0 ((K + 1) * i + j) = enc (gip x K i) (rowA x K i j)
  | 0, _ => hr
  | j + 1, hj => by
    show gstep K ((K + 1) * i + j) (x ((K + 1) * i + j)) (run (gstep K) x 0 ((K + 1) * i + j)) = _
    rw [run_in x K i hr j (Nat.le_of_succ_le hj)]
    unfold gstep
    rw [md_pos K i j (Nat.lt_succ_of_le (Nat.le_of_succ_le hj)), beq_lt j K hj]
    exact mid_enc _ _ _

/-- **run_row**: after (K + 1) r layers the automaton holds [gip] (state 0 = even, 1 = odd). -/
theorem run_row (x : Nat → Bool) (K : Nat) : ∀ r, run (gstep K) x 0 ((K + 1) * r) = enc (gip x K r) true
  | 0 => rfl
  | r + 1 => by
    show gstep K ((K + 1) * r + K) (x ((K + 1) * r + K)) (run (gstep K) x 0 ((K + 1) * r + K)) = _
    rw [run_in x K r (run_row x K r) K (Nat.le_refl K)]
    unfold gstep
    rw [md_pos K r K (Nat.lt_succ_self K), beq_self K]
    exact last_enc _ _ _

theorem beq0 (p : Bool) : Nat.beq 0 (enc p true) = !p := by cases p <;> rfl

/-- **gip_comp**: GIP_{K+1} on r rows inherits every CompG (AccG M) circuit of W5-STCONN on (K + 1) r = m + 2 layers. -/
theorem gip_comp (M : Nat) (hM : 0 < M) (K r m D W : Nat) (hm : (K + 1) * r = m + 2) (hC : CompG (AccG M) (m + 2) D W) :
    ∃ C : List (Lay × Nat), okC (2 * (m + 2)) C ∧ lastK (2 * (m + 2)) C = 25 ∧ len C ≤ D ∧ wC C ≤ W ∧
      gok (AccG M) C ∧ ∀ x : Nat → Bool, upG (strip C) (fun j => bI (dr x j)) (5 * 0 + 0) = bI (!(gip x K r)) :=
  match dfa_comp M hM m D W hC (gstep K) (fun l u a ha => gstep_lt K l u a ha) 0 (Nat.zero_lt_succ 4) with
  | ⟨C, h1, h2, h3, h4, h5, h6⟩ => ⟨C, h1, h2, h3, h4, h5, fun x => by
      rw [h6 x 0 (Nat.zero_lt_succ 4), ← hm, run_row x K r, beq0]⟩

end LibAccGipW5

#print axioms LibAccGipW5.gstep_lt
#print axioms LibAccGipW5.mid_enc
#print axioms LibAccGipW5.last_enc
#print axioms LibAccGipW5.md_pos
#print axioms LibAccGipW5.run_in
#print axioms LibAccGipW5.run_row
#print axioms LibAccGipW5.beq0
#print axioms LibAccGipW5.gip_comp
