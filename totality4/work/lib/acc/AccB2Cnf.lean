/-
  lib/acc/AccB2Cnf.lean — T46 shared library, P vs NP cell 5' (round 699). **A CNF for bit 1 of the count.** The
  counter CNF ctr n over input variables (0, j) and counter variables (2, j), (3, j) (bits 0 and 1 of the count of
  the first j inputs mod 4) uses the 3-input gadget g3 (8 clauses forcing r = f p q s, g3_eq). With the unit clauses
  unitX x n of AccCoEdCnf: every satisfying assignment has bit1 (cX x n) = true (ctr_sound), and if
  bit1 (cX x n) = true an explicit assignment satisfies unitX x n ++ ctr n (ctr_complete). x enters only through the
  signs of the unit clauses, so x maps to the instance by a projection.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Bin
import lib.acc.AccB2Forms
namespace LibAccB2Cnf
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT unitX unit_fix cnf_app)
open LibAccB2Forms (bit1)

def cX (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j + 1 => cX x j + cond (x j) 1 0

def par : Nat → Bool
  | 0 => false
  | 1 => true
  | c + 2 => par c

theorem par_succ : ∀ c, par (c + 1) = !par c
  | 0 => rfl
  | 1 => rfl
  | c + 2 => par_succ c

theorem bit1_succ : ∀ c, bit1 (c + 1) = xor (bit1 c) (par c)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | c + 4 => by
    show bit1 (c + 1) = xor (bit1 c) (par (c + 2 + 2))
    rw [bit1_succ c]; rfl

/-- Clauses forcing r = f p q s. -/
def g3 (f : Bool → Bool → Bool → Bool) (p q s r : Nat × Nat) : List (List Lit) :=
  [[(true, p), (true, q), (true, s), (f false false false, r)],
   [(true, p), (true, q), (false, s), (f false false true, r)],
   [(true, p), (false, q), (true, s), (f false true false, r)],
   [(true, p), (false, q), (false, s), (f false true true, r)],
   [(false, p), (true, q), (true, s), (f true false false, r)],
   [(false, p), (true, q), (false, s), (f true false true, r)],
   [(false, p), (false, q), (true, s), (f true true false, r)],
   [(false, p), (false, q), (false, s), (f true true true, r)]]

theorem g3_eq (α : Nat × Nat → Bool) (f : Bool → Bool → Bool → Bool) (p q s r : Nat × Nat) :
    cnfT α (g3 f p q s r) = !(xor (α r) (f (α p) (α q) (α s))) := by
  dsimp only [g3, cnfT, clT, litT]
  generalize α p = a; generalize α q = b; generalize α s = c; generalize α r = d
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | rfl | (cases f false false false <;> rfl) | (cases f false false true <;> rfl) | (cases f false true false <;> rfl) | (cases f false true true <;> rfl) | (cases f true false false <;> rfl) | (cases f true false true <;> rfl) | (cases f true true false <;> rfl) | (cases f true true true <;> rfl)

theorem cnf_app_eq (α : Nat × Nat → Bool) : ∀ f g : List (List Lit), cnfT α (f ++ g) = (cnfT α f && cnfT α g)
  | [], _ => rfl
  | c :: f, g => by
    show (clT α c && cnfT α (f ++ g)) = ((clT α c && cnfT α f) && cnfT α g)
    rw [cnf_app_eq α f g, Bool.and_assoc]

def fa (u _v w : Bool) : Bool := xor u w
def fb (u v w : Bool) : Bool := xor v (u && w)

def steps : Nat → List (List Lit)
  | 0 => []
  | j + 1 => steps j ++ (g3 fa (2, j) (3, j) (0, j) (2, j + 1) ++ g3 fb (2, j) (3, j) (0, j) (3, j + 1))

def ctr (n : Nat) : List (List Lit) := [(false, (2, 0))] :: [(false, (3, 0))] :: (steps n ++ [[(true, (3, n))]])

def A (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | j + 1 => xor (A x j) (x j)

def B (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | j + 1 => xor (B x j) (A x j && x j)

theorem AB_cnt (x : Nat → Bool) : ∀ j, A x j = par (cX x j) ∧ B x j = bit1 (cX x j)
  | 0 => ⟨rfl, rfl⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := AB_cnt x j
    show xor (A x j) (x j) = par (cX x j + cond (x j) 1 0) ∧ xor (B x j) (A x j && x j) = bit1 (cX x j + cond (x j) 1 0)
    rw [h1, h2]
    cases x j with
    | false => exact ⟨Bool.xor_false _, by rw [Bool.and_false, Bool.xor_false]; rfl⟩
    | true =>
      refine ⟨?_, ?_⟩
      · show xor (par (cX x j)) true = par (cX x j + 1); rw [par_succ, Bool.xor_true]
      · show xor (bit1 (cX x j)) (par (cX x j) && true) = bit1 (cX x j + 1); rw [bit1_succ, Bool.and_true]

theorem xor_eq {a b : Bool} (h : (!(xor a b)) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

/-- Satisfying the steps forces the counter. -/
theorem steps_sound (α : Nat × Nat → Bool) (x : Nat → Bool) (h0 : α (2, 0) = false) (h1 : α (3, 0) = false) :
    ∀ n, (∀ p, p < n → α (0, p) = x p) → cnfT α (steps n) = true → α (2, n) = A x n ∧ α (3, n) = B x n
  | 0, _, _ => ⟨h0, h1⟩
  | j + 1, hx, h => by
    have hs : cnfT α (steps j ++ (g3 fa (2, j) (3, j) (0, j) (2, j + 1) ++ g3 fb (2, j) (3, j) (0, j) (3, j + 1))) = true := h
    obtain ⟨hj, hg⟩ := cnf_app α _ _ hs
    obtain ⟨ha, hb⟩ := cnf_app α _ _ hg
    obtain ⟨ia, ib⟩ := steps_sound α x h0 h1 j (fun p hp => hx p (Nat.lt_succ_of_lt hp)) hj
    rw [g3_eq] at ha hb
    have ex := hx j (Nat.lt_succ_self j)
    refine ⟨(xor_eq ha).trans ?_, (xor_eq hb).trans ?_⟩
    · show xor (α (2, j)) (α (0, j)) = xor (A x j) (x j); rw [ia, ex]
    · show xor (α (3, j)) (α (2, j) && α (0, j)) = xor (B x j) (A x j && x j); rw [ia, ib, ex]

theorem lit_t {α : Nat × Nat → Bool} {v : Nat × Nat} (h : clT α [(true, v)] = true) : α v = true := by
  have h' : (α v || false) = true := h
  cases e : α v with
  | true => rfl
  | false => rw [e] at h'; exact h'

theorem lit_f {α : Nat × Nat → Bool} {v : Nat × Nat} (h : clT α [(false, v)] = true) : α v = false := by
  have h' : ((!α v) || false) = true := h
  cases e : α v with
  | false => rfl
  | true => rw [e] at h'; exact Bool.noConfusion h'

/-- **Soundness: unitX x n ++ ctr n satisfied ⇒ bit 1 of the count is 1.** -/
theorem ctr_sound (α : Nat × Nat → Bool) (x : Nat → Bool) (n : Nat) (h : cnfT α (unitX x n ++ ctr n) = true) :
    bit1 (cX x n) = true := by
  obtain ⟨hu, hc⟩ := cnf_app α _ _ h
  have hx := unit_fix α x n hu
  have hc' : (clT α [(false, (2, 0))] && (clT α [(false, (3, 0))] && cnfT α (steps n ++ [[(true, (3, n))]]))) = true := hc
  cases e1 : clT α [(false, (2, 0))] with
  | false => rw [e1] at hc'; exact Bool.noConfusion hc'
  | true =>
    cases e2 : clT α [(false, (3, 0))] with
    | false => rw [e1, e2] at hc'; exact Bool.noConfusion hc'
    | true =>
      rw [e1, e2] at hc'
      obtain ⟨hs, hl⟩ := cnf_app α _ _ hc'
      have hl' : (clT α [(true, (3, n))] && true) = true := hl
      have hb : α (3, n) = true := lit_t (by cases e : clT α [(true, (3, n))] with
        | true => rfl
        | false => rw [e] at hl'; exact Bool.noConfusion hl')
      obtain ⟨_, ib⟩ := steps_sound α x (lit_f e1) (lit_f e2) n hx hs
      rw [← (AB_cnt x n).2, ← ib]; exact hb

/-- The intended assignment. -/
def asg (x : Nat → Bool) (v : Nat × Nat) : Bool :=
  match v.1 with
  | 0 => x v.2
  | 2 => A x v.2
  | 3 => B x v.2
  | _ => false

theorem xor_self_n (a : Bool) : (!(xor a a)) = true := by cases a <;> rfl

theorem steps_ok (x : Nat → Bool) : ∀ n, cnfT (asg x) (steps n) = true
  | 0 => rfl
  | j + 1 => by
    show cnfT (asg x) (steps j ++ (g3 fa (2, j) (3, j) (0, j) (2, j + 1) ++ g3 fb (2, j) (3, j) (0, j) (3, j + 1))) = true
    rw [cnf_app_eq, cnf_app_eq, g3_eq, g3_eq, steps_ok x j]
    show (true && ((!(xor (A x (j + 1)) (xor (A x j) (x j)))) && (!(xor (B x (j + 1)) (xor (B x j) (A x j && x j)))))) = true
    show (true && ((!(xor (xor (A x j) (x j)) (xor (A x j) (x j)))) && (!(xor (xor (B x j) (A x j && x j)) (xor (B x j) (A x j && x j)))))) = true
    rw [xor_self_n, xor_self_n]; rfl

theorem unit_ok (x : Nat → Bool) (n : Nat) : cnfT (asg x) (unitX x n) = true :=
  LibAccCoEdCnf.cnf_of_mem _ _ (fun c hc => by
    obtain ⟨p, _, e⟩ := LibAccMcsp.mem_map_inv _ _ _ hc
    rw [e]
    show (cond (x p) (x p) (!x p) || false) = true
    cases x p <;> rfl)

/-- **Completeness: bit 1 of the count is 1 ⇒ asg x satisfies unitX x n ++ ctr n.** -/
theorem ctr_complete (x : Nat → Bool) (n : Nat) (h : bit1 (cX x n) = true) :
    cnfT (asg x) (unitX x n ++ ctr n) = true := by
  rw [cnf_app_eq, unit_ok]
  show (true && ((!A x 0 || false) && ((!B x 0 || false) && cnfT (asg x) (steps n ++ [[(true, (3, n))]])))) = true
  rw [cnf_app_eq, steps_ok]
  show (true && ((true || false) && ((true || false) && (true && ((B x n || false) && true))))) = true
  rw [(AB_cnt x n).2, h]; rfl

end LibAccB2Cnf

#print axioms LibAccB2Cnf.cX
#print axioms LibAccB2Cnf.par
#print axioms LibAccB2Cnf.par_succ
#print axioms LibAccB2Cnf.bit1_succ
#print axioms LibAccB2Cnf.g3
#print axioms LibAccB2Cnf.g3_eq
#print axioms LibAccB2Cnf.cnf_app_eq
#print axioms LibAccB2Cnf.fa
#print axioms LibAccB2Cnf.fb
#print axioms LibAccB2Cnf.steps
#print axioms LibAccB2Cnf.ctr
#print axioms LibAccB2Cnf.A
#print axioms LibAccB2Cnf.B
#print axioms LibAccB2Cnf.AB_cnt
#print axioms LibAccB2Cnf.xor_eq
#print axioms LibAccB2Cnf.steps_sound
#print axioms LibAccB2Cnf.lit_t
#print axioms LibAccB2Cnf.lit_f
#print axioms LibAccB2Cnf.ctr_sound
#print axioms LibAccB2Cnf.asg
#print axioms LibAccB2Cnf.xor_self_n
#print axioms LibAccB2Cnf.steps_ok
#print axioms LibAccB2Cnf.unit_ok
#print axioms LibAccB2Cnf.ctr_complete
