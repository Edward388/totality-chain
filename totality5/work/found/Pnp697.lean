/-
  T330 piece 697. found/Pnp697 -- the input layer of the circuit of a Turing machine (route (a)-3,
  step (a3-1): the first layer holds the start configuration read from the input bits).

  gridC f k J lists, cell by cell and bit by bit, the wire formulas f j b (j < J, b < k); it has
  J * k wires and its wire j * k + b is f j b (nth_grid). If every f j b reads only wires below
  vs.length, running it on top of vs puts the value of f j b on wire vs.length + j * k + b
  (grid_eval). The start configuration of a Turing machine with tape formulas tF, head pos0 and state
  q0 has the cell formulas cellF (cellF_val: its value is the layout Pnp12.encC of the evaluated tape);
  they read only the inputs when the tape formulas do (reads_cellF).
    * gridR, gridC; len_gridR, nth_gridR, len_grid, nth_grid, mem_gridR, mem_grid, grid_eval;
    * cellF; cellF_val, reads_cellF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp691

namespace Found.Pnp697

open Found.Pnp314 (FmV evV)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp650 (len_app)
open Found.Pnp679 (Circ rdW rdV accC)
open Found.Pnp682 (ReadsLt nthG accC_read)
open Found.Pnp688 (nthG_app_l nthG_app_r mul_lt)

/-- The bits 0, ..., n - 1 of cell j. -/
def gridR (f : Nat -> Nat -> FmV (Sum Nat Nat)) (j : Nat) : Nat -> Circ
  | 0 => []
  | n + 1 => gridR f j n ++ [f j n]

/-- The cells 0, ..., J - 1 with k bits each. -/
def gridC (f : Nat -> Nat -> FmV (Sum Nat Nat)) (k : Nat) : Nat -> Circ
  | 0 => []
  | J + 1 => gridC f k J ++ gridR f J k

theorem len_gridR (f : Nat -> Nat -> FmV (Sum Nat Nat)) (j : Nat) : forall n, (gridR f j n).length = n
  | 0 => rfl
  | n + 1 => by
    show (gridR f j n ++ [f j n]).length = n + 1
    rw [len_app, len_gridR f j n]
    rfl

theorem nth_gridR (f : Nat -> Nat -> FmV (Sum Nat Nat)) (j : Nat) : forall n b, b < n -> nthG (gridR f j n) b = f j b
  | 0, b, h => absurd h (Nat.not_lt_zero b)
  | n + 1, b, h => by
    show nthG (gridR f j n ++ [f j n]) b = f j b
    cases Nat.lt_or_ge b n with
    | inl hb =>
      rw [nthG_app_l _ _ b (by rw [len_gridR]; exact hb)]
      exact nth_gridR f j n b hb
    | inr hb =>
      have e : b = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hb
      rw [e]
      have q := nthG_app_r (gridR f j n) [f j n] 0
      rw [len_gridR, Nat.add_zero] at q
      exact q

theorem len_grid (f : Nat -> Nat -> FmV (Sum Nat Nat)) (k : Nat) : forall J, (gridC f k J).length = J * k
  | 0 => (Nat.zero_mul k).symm
  | J + 1 => by
    show (gridC f k J ++ gridR f J k).length = (J + 1) * k
    rw [len_app, len_grid f k J, len_gridR, Nat.succ_mul]

theorem nth_grid (f : Nat -> Nat -> FmV (Sum Nat Nat)) (k : Nat) : forall J j b, j < J -> b < k ->
    nthG (gridC f k J) (j * k + b) = f j b
  | 0, j, _, h, _ => absurd h (Nat.not_lt_zero j)
  | J + 1, j, b, hj, hb => by
    show nthG (gridC f k J ++ gridR f J k) (j * k + b) = f j b
    cases Nat.lt_or_ge j J with
    | inl hjJ =>
      rw [nthG_app_l _ _ _ (by rw [len_grid]; exact mul_lt j J k b hjJ hb)]
      exact nth_grid f k J j b hjJ hb
    | inr hjJ =>
      have e : j = J := Nat.le_antisymm (Nat.le_of_lt_succ hj) hjJ
      rw [e]
      have q := nthG_app_r (gridC f k J) (gridR f J k) b
      rw [len_grid] at q
      rw [q]
      exact nth_gridR f J k b hb

theorem mem_gridR (f : Nat -> Nat -> FmV (Sum Nat Nat)) (j : Nat) : forall (n : Nat) (g : FmV (Sum Nat Nat)),
    g ∈ gridR f j n -> Exists fun b => b < n /\ g = f j b
  | 0, _, h => nomatch h
  | n + 1, g, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨b, hb, e⟩ := mem_gridR f j n g h1
      exact ⟨b, Nat.lt_succ_of_lt hb, e⟩
    | inr h2 =>
      cases h2 with
      | head => exact ⟨n, Nat.lt_succ_self n, rfl⟩
      | tail _ h3 => exact nomatch h3

theorem mem_grid (f : Nat -> Nat -> FmV (Sum Nat Nat)) (k : Nat) : forall (J : Nat) (g : FmV (Sum Nat Nat)),
    g ∈ gridC f k J -> Exists fun j => j < J /\ Exists fun b => b < k /\ g = f j b
  | 0, _, h => nomatch h
  | J + 1, g, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨j, hj, r⟩ := mem_grid f k J g h1
      exact ⟨j, Nat.lt_succ_of_lt hj, r⟩
    | inr h2 =>
      obtain ⟨b, hb, e⟩ := mem_gridR f J k g h2
      exact ⟨J, Nat.lt_succ_self J, b, hb, e⟩

/-- Running a grid puts each formula's value on its wire. -/
theorem grid_eval (f : Nat -> Nat -> FmV (Sum Nat Nat)) (k J : Nat) (x : Nat -> Bool) (vs : List Bool)
    (hr : forall j b, j < J -> b < k -> ReadsLt vs.length (f j b)) (j b : Nat) (hj : j < J) (hb : b < k) :
    rdW (accC x vs (gridC f k J)) (vs.length + (j * k + b)) = evV (rdV x vs) (f j b) := by
  have hr' : forall g, g ∈ gridC f k J -> ReadsLt vs.length g := fun g hg => by
    obtain ⟨j', hj', b', hb', e⟩ := mem_grid f k J g hg
    rw [e]; exact hr j' b' hj' hb'
  rw [accC_read x _ vs hr' _ (by rw [len_grid]; exact mul_lt j J k b hj hb), nth_grid f k J j b hj hb]

/-- The start cell formulas of a Turing machine: tape bit, head bit, state bits at the head. -/
def cellF (tF : Nat -> FmV (Sum Nat Nat)) (pos0 : Nat) (q0 : List Bool) (j : Nat) : Nat -> FmV (Sum Nat Nat)
  | 0 => tF j
  | 1 => .cst (Nat.beq j pos0)
  | i + 2 => .cst (Nat.beq j pos0 && Found.Pnp7.nthd q0 i)

theorem cellF_val (a : Sum Nat Nat -> Bool) (tF : Nat -> FmV (Sum Nat Nat)) (pos0 : Nat) (q0 : List Bool) (j : Nat) :
    forall b, evV a (cellF tF pos0 q0 j b) = Found.Pnp12.cellBit (evV a (tF j)) (Nat.beq j pos0) q0 b
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem reads_cellF (n : Nat) (tF : Nat -> FmV (Sum Nat Nat)) (pos0 : Nat) (q0 : List Bool) (j : Nat)
    (ht : ReadsLt n (tF j)) : forall b, ReadsLt n (cellF tF pos0 q0 j b)
  | 0 => ht
  | 1 => True.intro
  | _ + 2 => True.intro

end Found.Pnp697

#print axioms Found.Pnp697.len_gridR
#print axioms Found.Pnp697.nth_gridR
#print axioms Found.Pnp697.len_grid
#print axioms Found.Pnp697.nth_grid
#print axioms Found.Pnp697.mem_gridR
#print axioms Found.Pnp697.mem_grid
#print axioms Found.Pnp697.grid_eval
#print axioms Found.Pnp697.cellF_val
#print axioms Found.Pnp697.reads_cellF
