/-
  lib/acc/AccW5BarrG.lean — T46 shared library, P vs NP cell 5' (round 1537, S5-d route P2, step 2). Barrington
  programs as W5 graphs. stp P l is the l-th step of a program (identity steps after its end); the graph at layer l
  has the edge a -> b exactly when b is the image of a under the permutation chosen by the variable read there.
  rnN runs the first n steps; rnN_run: past the program's length it equals run (AccW5Barr). w5_bp: in that graph,
  0 reaches b after n >= length layers exactly when b = 1 and f x holds, or b = 0 and f x fails.
  bp_comp: every CompG (AccG M) circuit for W5-STCONN on L + 2 layers, with the program of f no longer than L + 2,
  gives a circuit of the same depth and no more wires whose output gate is f x, on the per-layer literals of x.
  Reuses beq_self (ModN) and bne (AccSubXor). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Lit
import lib.acc.AccW5Barr
namespace LibAccW5BarrG
set_option autoImplicit false
open LibAccDepGen (Lay)
open LibAccW5Reach (orN ed rch orN_congr)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (upG CompG gok AccG)
open LibAccW5Sub (xP)
open LibAccW5Lit (dr cstL cvL ixL lit_ok lit_comp lit_rch)
open LibAccW5Barr (PL pa gt gtL pa_lt Fm ev run bp bp_ok)
open LibMod (beq_self)
open LibAccSubXor (bne)

def stp : List (Nat × Nat × Nat) → Nat → Nat × Nat × Nat
  | [], _ => (0, 0, 0)
  | s :: _, 0 => s
  | _ :: P, l + 1 => stp P l

def ap (x : Nat → Bool) (s : Nat × Nat × Nat) (a : Nat) : Nat := pa (cond (x s.1) s.2.2 s.2.1) a

def rnN (x : Nat → Bool) (P : List (Nat × Nat × Nat)) : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => ap x (stp P n) (rnN x P n a)

theorem gtL_nil : ∀ (L : List (List Nat)) (j : Nat), L.length ≤ j → gtL L j = []
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: L, j + 1, h => gtL_nil L j (Nat.le_of_succ_le_succ h)

theorem pa_all (j a : Nat) (ha : a < 5) : pa j a < 5 := by
  cases Nat.lt_or_ge j 25 with
  | inl hj => exact pa_lt j hj a ha
  | inr hj =>
    show gt (gtL PL j) a a < 5
    rw [gtL_nil PL j hj]
    exact ha

theorem ap_lt (x : Nat → Bool) (s : Nat × Nat × Nat) (a : Nat) (ha : a < 5) : ap x s a < 5 := pa_all _ a ha

theorem rnN_lt (x : Nat → Bool) (P : List (Nat × Nat × Nat)) : ∀ n a, a < 5 → rnN x P n a < 5
  | 0, _, ha => ha
  | n + 1, a, ha => ap_lt x _ _ (rnN_lt x P n a ha)

/-- running n + 1 steps of s :: P is running n steps of P after the first step. -/
theorem rnN_cons (x : Nat → Bool) (s : Nat × Nat × Nat) (P : List (Nat × Nat × Nat)) :
    ∀ n a, rnN x (s :: P) (n + 1) a = rnN x P n (ap x s a)
  | 0, _ => rfl
  | n + 1, a => by
    show ap x (stp (s :: P) (n + 1)) (rnN x (s :: P) (n + 1) a) = ap x (stp P n) (rnN x P n (ap x s a))
    rw [rnN_cons x s P n a]
    rfl

theorem pa0z (a : Nat) (ha : a < 5) : pa 0 a = a := LibAccW5Barr.pa0 a ha

theorem rnN_nil (x : Nat → Bool) : ∀ n a, a < 5 → rnN x [] n a = a
  | 0, _, _ => rfl
  | n + 1, a, ha => by
    show ap x (0, 0, 0) (rnN x [] n a) = a
    rw [rnN_nil x n a ha]
    show pa (cond (x 0) 0 0) a = a
    have e : cond (x 0) 0 0 = 0 := by cases x 0 <;> rfl
    rw [e]
    exact pa0z a ha

/-- **rnN_run**: after at least length P layers the graph run equals the program run. -/
theorem rnN_run (x : Nat → Bool) : ∀ (P : List (Nat × Nat × Nat)) (n a : Nat), a < 5 → P.length ≤ n →
    rnN x P n a = run x P a
  | [], n, a, ha, _ => rnN_nil x n a ha
  | s :: P, 0, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | s :: P, n + 1, a, ha, h => by
    rw [rnN_cons]
    exact rnN_run x P n (ap x s a) (ap_lt x s a ha) (Nat.le_of_succ_le_succ h)

/-- the graph of a program: layer l reads variable (stp P l).1. -/
def Eb (P : List (Nat × Nat × Nat)) (l : Nat) (u : Bool) (a b : Nat) : Bool :=
  Nat.beq b (pa (cond u (stp P l).2.2 (stp P l).2.1) a)

def wv (x : Nat → Bool) (P : List (Nat × Nat × Nat)) (l : Nat) : Bool := x (stp P l).1

/-- a one-hot or: only position r counts. -/
theorem orN_pt (g : Nat → Bool) (r : Nat) : ∀ n, orN (fun c => Nat.beq c r && g c) n = (Nat.blt r n && g r)
  | 0 => by
    show false = (Nat.blt r 0 && g r)
    cases r <;> rfl
  | n + 1 => by
    show (orN (fun c => Nat.beq c r && g c) n || (Nat.beq n r && g n)) = (Nat.blt r (n + 1) && g r)
    rw [orN_pt g r n]
    cases Nat.lt_or_ge r n with
    | inl hl =>
      have e1 : Nat.blt r n = true := Nat.ble_eq_true_of_le hl
      have e2 : Nat.blt r (n + 1) = true := Nat.ble_eq_true_of_le (Nat.le_succ_of_le hl)
      have e3 : Nat.beq n r = false := bne n r (fun e => Nat.lt_irrefl r (e ▸ hl))
      rw [e1, e2, e3]
      cases g r <;> rfl
    | inr hg =>
      cases Nat.lt_or_ge n r with
      | inl hl2 =>
        have e1 : Nat.blt r n = false := by
          cases h : Nat.blt r n
          · rfl
          · exact absurd (Nat.lt_trans hl2 (Nat.le_of_ble_eq_true h)) (Nat.lt_irrefl n)
        have e2 : Nat.blt r (n + 1) = false := by
          cases h : Nat.blt r (n + 1)
          · rfl
          · exact absurd (Nat.lt_of_lt_of_le hl2 (Nat.le_of_lt_succ (Nat.le_of_ble_eq_true h))) (Nat.lt_irrefl n)
        have e3 : Nat.beq n r = false := bne n r (fun e => Nat.lt_irrefl n (e ▸ hl2))
        rw [e1, e2, e3]
        rfl
      | inr hg2 =>
        have e : r = n := Nat.le_antisymm hg2 hg
        rw [e, beq_self n]
        have e1 : Nat.blt n n = false := by
          cases h : Nat.blt n n
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true h) (Nat.lt_irrefl n)
        have e2 : Nat.blt n (n + 1) = true := Nat.ble_eq_true_of_le (Nat.le_refl (n + 1))
        rw [e1, e2]
        cases g n <;> rfl

theorem blt5 (r : Nat) (h : r < 5) : Nat.blt r 5 = true := Nat.ble_eq_true_of_le h

/-- **w5_rn**: in the program graph, 0 reaches b after n layers exactly when b is the n-step run of 0. -/
theorem w5_rn (x : Nat → Bool) (P : List (Nat × Nat × Nat)) (X : Nat → Bool)
    (hX : ∀ l a b, a < 5 → b < 5 → ed X l a b = Eb P l (wv x P l) a b) :
    ∀ n b, b < 5 → rch X n 0 b = Nat.beq b (rnN x P n 0)
  | 0, b, _ => by
    show Nat.beq 0 b = Nat.beq b 0
    cases b <;> rfl
  | n + 1, b, hb => by
    show orN (fun c => rch X n 0 c && ed X n c b) 5 = Nat.beq b (ap x (stp P n) (rnN x P n 0))
    have hr := rnN_lt x P n 0 (Nat.zero_lt_succ 4)
    rw [orN_congr _ (fun c => Nat.beq c (rnN x P n 0) && Nat.beq b (ap x (stp P n) c)) 5
      (fun c hc => by rw [w5_rn x P X hX n c hc, hX n c b hc hb]; rfl), orN_pt _ _ 5, blt5 _ hr]
    rfl

/-- **w5_bp**: in the graph of the program of f for the cycle 0 -> 1 -> ... -> 4 -> 0, after at least its length
  in layers, 0 reaches 1 exactly when f x holds. -/
theorem w5_bp (x : Nat → Bool) (f : Fm) (X : Nat → Bool)
    (hX : ∀ l a b, a < 5 → b < 5 → ed X l a b = Eb (bp f 1) l (wv x (bp f 1) l) a b)
    (n : Nat) (hn : (bp f 1).length ≤ n) : rch X n 0 1 = ev x f := by
  rw [w5_rn x (bp f 1) X hX n 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 3)),
    rnN_run x (bp f 1) n 0 (Nat.zero_lt_succ 4) hn, LibAccW5Barr.bp_zero x f]
  cases ev x f <;> rfl

/-- **bp_comp**: a CompG (AccG M) circuit for W5-STCONN on L + 2 layers gives, for every formula f whose program
  fits in L + 2 layers, a circuit of the same depth and no more wires whose gate 1 computes f x from the
  per-layer literals dr (wv x (bp f 1)). -/
theorem bp_comp (M : Nat) (hM : 0 < M) (L D W : Nat) (hC : CompG (AccG M) (L + 2) D W) (f : Fm)
    (hf : (bp f 1).length ≤ L + 2) :
    ∃ C : List (Lay × Nat), okC (2 * (L + 2)) C ∧ lastK (2 * (L + 2)) C = 25 ∧ len C ≤ D ∧ wC C ≤ W ∧
      gok (AccG M) C ∧ ∀ x : Nat → Bool,
        upG (strip C) (fun j => bI (dr (wv x (bp f 1)) j)) (5 * 0 + 1) = bI (ev x f) :=
  match lit_comp M hM L D W hC (Eb (bp f 1)) with
  | ⟨C, h1, h2, h3, h4, h5, h6⟩ => ⟨C, h1, h2, h3, h4, h5, fun x => by
      rw [h6 (wv x (bp f 1)) 0 1 (Nat.zero_lt_succ 4) (Nat.succ_lt_succ (Nat.zero_lt_succ 3)),
        w5_bp x f _ (fun l a b ha hb => lit_ok (Eb (bp f 1)) (wv x (bp f 1)) l a b ha hb) (L + 2) hf]⟩

end LibAccW5BarrG

#print axioms LibAccW5BarrG.gtL_nil
#print axioms LibAccW5BarrG.pa_all
#print axioms LibAccW5BarrG.ap_lt
#print axioms LibAccW5BarrG.rnN_lt
#print axioms LibAccW5BarrG.rnN_cons
#print axioms LibAccW5BarrG.pa0z
#print axioms LibAccW5BarrG.rnN_nil
#print axioms LibAccW5BarrG.rnN_run
#print axioms LibAccW5BarrG.orN_pt
#print axioms LibAccW5BarrG.blt5
#print axioms LibAccW5BarrG.w5_rn
#print axioms LibAccW5BarrG.w5_bp
#print axioms LibAccW5BarrG.bp_comp
