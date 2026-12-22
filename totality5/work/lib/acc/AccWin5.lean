import lib.ModN
/-
  lib/acc/AccWin5.lean — T46 shared library, P vs NP cell 5' (round 303, W37: window lemma for q = 5). Avoids W45 (counts
  Walsh levels, not degree) and W44 (exact identity, no pointwise forcing). In R = F_3[X]/(X^5 − 1) put
  P(a, b) = (1 + X)^a (1 − X)^(b+1) and L = coefficient of X^0. The F_3 Walsh coefficient of [|x| ≢ 0 mod 5] at a set of
  size t ≥ 1 in n variables is ±L((1 + X)^(n−t) (1 − X)^t) (binomial expansion modulo X^5 − 1; round 302). win5: for all
  a, b, one of L P(a+3, b), L P(a+2, b+1), L P(a+1, b+2), L P(a, b+3) is nonzero — no 4 consecutive Walsh levels vanish.
  Proof: 1 + X has order 40, (1 − X)^81 = 1 − X, so the window is periodic in a (period 40) and b (period 80); the
  3200 base cases are checked by an incremental evaluator (rowOK) whose correctness is proved (row_spec).
    Z3, add, mul, nz, R5, mulR, one, gp, gm, it, it_add, P, L, wn, gm80, P_b, per_ind, gp40_base, gp40, P_a, wn_a, wn_b,
    St, stp, okS, goR, row_spec, rowOK, allB, allB_spec, rows_ok, wn_base, win5
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccWin5

inductive Z3 | z0 | z1 | z2
deriving DecidableEq

open Z3

def add : Z3 → Z3 → Z3
  | z0, b => b
  | z1, z0 => z1
  | z1, z1 => z2
  | z1, z2 => z0
  | z2, z0 => z2
  | z2, z1 => z0
  | z2, z2 => z1

def mul : Z3 → Z3 → Z3
  | z0, _ => z0
  | z1, b => b
  | z2, z0 => z0
  | z2, z1 => z2
  | z2, z2 => z1

def nz : Z3 → Bool
  | z0 => false
  | z1 => true
  | z2 => true

structure R5 where
  a0 : Z3
  a1 : Z3
  a2 : Z3
  a3 : Z3
  a4 : Z3
deriving DecidableEq

def s5 (a b c d e : Z3) : Z3 := add (add (add (add a b) c) d) e

/-- multiplication modulo X^5 − 1. -/
def mulR (x y : R5) : R5 :=
  ⟨s5 (mul x.a0 y.a0) (mul x.a1 y.a4) (mul x.a2 y.a3) (mul x.a3 y.a2) (mul x.a4 y.a1),
   s5 (mul x.a0 y.a1) (mul x.a1 y.a0) (mul x.a2 y.a4) (mul x.a3 y.a3) (mul x.a4 y.a2),
   s5 (mul x.a0 y.a2) (mul x.a1 y.a1) (mul x.a2 y.a0) (mul x.a3 y.a4) (mul x.a4 y.a3),
   s5 (mul x.a0 y.a3) (mul x.a1 y.a2) (mul x.a2 y.a1) (mul x.a3 y.a0) (mul x.a4 y.a4),
   s5 (mul x.a0 y.a4) (mul x.a1 y.a3) (mul x.a2 y.a2) (mul x.a3 y.a1) (mul x.a4 y.a0)⟩

def one : R5 := ⟨z1, z0, z0, z0, z0⟩
/-- 1 + X and 1 − X = 1 + 2X. -/
def gp : R5 := ⟨z1, z1, z0, z0, z0⟩
def gm : R5 := ⟨z1, z2, z0, z0, z0⟩

/-- it g k x = x · g^k. -/
def it (g : R5) : Nat → R5 → R5
  | 0, x => x
  | k + 1, x => mulR (it g k x) g

theorem it_add (g : R5) (p : Nat) (x : R5) : ∀ k, it g (p + k) x = it g k (it g p x)
  | 0 => rfl
  | k + 1 => by
    show mulR (it g (p + k) x) g = mulR (it g k (it g p x)) g
    rw [it_add g p x k]

/-- P a b = (1 + X)^a (1 − X)^(b+1). -/
def P (a b : Nat) : R5 := it gp a (it gm b gm)

def L (x : R5) : Z3 := x.a0

def wn (a b : Nat) : Bool :=
  nz (L (P (a + 3) b)) || nz (L (P (a + 2) (b + 1))) || nz (L (P (a + 1) (b + 2))) || nz (L (P a (b + 3)))

set_option maxRecDepth 200000 in
theorem gm80 : it gm 80 gm = gm := by decide

theorem P_b (a b : Nat) : P a (b + 80) = P a b := by
  show it gp a (it gm (b + 80) gm) = it gp a (it gm b gm)
  rw [Nat.add_comm b 80, it_add, gm80]

/-- induction with a base range [0, N) and a step b ↦ b + N. -/
theorem per_ind (Q : Nat → Prop) (N : Nat) (hN : 0 < N) (base : ∀ b, b < N → Q b) (step : ∀ b, Q b → Q (b + N)) :
    ∀ b, Q b := by
  have h : ∀ k b, b < k → Q b := by
    intro k
    induction k with
    | zero => intro b hb; exact absurd hb (Nat.not_lt_zero b)
    | succ k ih =>
      intro b hb
      match Nat.lt_or_ge b k with
      | .inl h => exact ih b h
      | .inr h =>
        have e : b = k := Nat.le_antisymm (Nat.le_of_lt_succ hb) h
        match Nat.lt_or_ge b N with
        | .inl h2 => exact base b h2
        | .inr h2 =>
          obtain ⟨d, hd⟩ := Nat.le.dest h2
          have hdb : d < k := by
            rw [← e, ← hd]
            match N, hN with
            | M + 1, _ =>
              show d < M + 1 + d
              exact Nat.lt_of_lt_of_le (Nat.lt_succ_self d) (by
                have : d + 1 ≤ M + 1 + d := by
                  have e2 : M + 1 + d = (d + 1) + M := by lib_nat
                  rw [e2]; exact Nat.le_add_right _ _
                exact this)
          have q := step d (ih d hdb)
          rw [Nat.add_comm d N, hd] at q
          exact q
  intro b
  exact h (b + 1) b (Nat.lt_succ_self b)

def allB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allB f k && f k

theorem allB_spec (f : Nat → Bool) : ∀ N, allB f N = true → ∀ b, b < N → f b = true
  | 0, _, b, hb => absurd hb (Nat.not_lt_zero b)
  | N + 1, h, b, hb => by
    have h' : (allB f N && f N) = true := h
    match ha : allB f N, hf : f N with
    | true, true =>
      match Nat.lt_or_ge b N with
      | .inl hl => exact allB_spec f N ha b hl
      | .inr hg =>
        have e : b = N := Nat.le_antisymm (Nat.le_of_lt_succ hb) hg
        rw [e]; exact hf
    | false, _ => rw [ha] at h'; have e : false = true := h'; exact Bool.noConfusion e
    | true, false => rw [ha, hf] at h'; have e : false = true := h'; exact Bool.noConfusion e

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem gp40_base : allB (fun b => decide (it gp 40 (it gm b gm) = it gm b gm)) 80 = true := by decide

theorem gp40 : ∀ b, it gp 40 (it gm b gm) = it gm b gm :=
  per_ind (fun b => it gp 40 (it gm b gm) = it gm b gm) 80 (by decide)
    (fun b hb => of_decide_eq_true (allB_spec _ 80 gp40_base b hb))
    (fun b h => by
      show it gp 40 (it gm (b + 80) gm) = it gm (b + 80) gm
      rw [Nat.add_comm b 80, it_add gm 80 gm b, gm80]; exact h)

theorem P_a (a b : Nat) : P (a + 40) b = P a b := by
  show it gp (a + 40) (it gm b gm) = it gp a (it gm b gm)
  rw [Nat.add_comm a 40, it_add, gp40]

theorem wn_a (a b : Nat) : wn (a + 40) b = wn a b := by
  unfold wn
  rw [show a + 40 + 3 = (a + 3) + 40 by lib_nat, show a + 40 + 2 = (a + 2) + 40 by lib_nat,
    show a + 40 + 1 = (a + 1) + 40 by lib_nat, P_a, P_a, P_a, P_a]

theorem wn_b (a b : Nat) : wn a (b + 80) = wn a b := by
  unfold wn
  rw [show b + 80 + 1 = (b + 1) + 80 by lib_nat, show b + 80 + 2 = (b + 2) + 80 by lib_nat,
    show b + 80 + 3 = (b + 3) + 80 by lib_nat, P_b, P_b, P_b, P_b]

/-- incremental row state: (P(a+3,b), P(a+2,b+1), P(a+1,b+2), P(a,b+3)). -/
structure St where
  y0 : R5
  y1 : R5
  y2 : R5
  y3 : R5

def stp (s : St) : St := ⟨mulR s.y0 gp, mulR s.y1 gp, mulR s.y2 gp, mulR s.y3 gp⟩

def okS (s : St) : Bool := nz (L s.y0) || nz (L s.y1) || nz (L s.y2) || nz (L s.y3)

def goR : Nat → St → Bool
  | 0, _ => true
  | k + 1, s => okS s && goR k (stp s)

def st0 (a b : Nat) : St := ⟨P (a + 3) b, P (a + 2) (b + 1), P (a + 1) (b + 2), P a (b + 3)⟩

theorem stp_st0 (a b : Nat) : stp (st0 a b) = st0 (a + 1) b := rfl

theorem row_spec (b : Nat) : ∀ k a, goR k (st0 a b) = true → ∀ i, i < k → wn (a + i) b = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, a, h, i, hi => by
    have h' : (okS (st0 a b) && goR k (stp (st0 a b))) = true := h
    match ho : okS (st0 a b), hg : goR k (stp (st0 a b)) with
    | true, true =>
      match i with
      | 0 => exact ho
      | i + 1 =>
        rw [stp_st0] at hg
        have r := row_spec b k (a + 1) hg i (Nat.lt_of_succ_lt_succ hi)
        rw [show a + 1 + i = a + (i + 1) by lib_nat] at r
        exact r
    | false, _ => rw [ho] at h'; have e : false = true := h'; exact Bool.noConfusion e
    | true, false => rw [ho, hg] at h'; have e : false = true := h'; exact Bool.noConfusion e

def rowOK (b : Nat) : Bool := goR 40 (st0 0 b)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem rows_ok : allB rowOK 80 = true := by decide

theorem wn_base (a b : Nat) (ha : a < 40) (hb : b < 80) : wn a b = true := by
  have r := row_spec b 40 0 (allB_spec rowOK 80 rows_ok b hb) a ha
  rw [Nat.zero_add] at r
  exact r

/-- **No four consecutive Walsh levels of [|x| ≢ 0 mod 5] vanish over F_3.** -/
theorem win5 (a b : Nat) : wn a b = true :=
  per_ind (fun a => wn a b = true) 40 (by decide)
    (fun a ha => per_ind (fun b => wn a b = true) 80 (by decide) (fun b hb => wn_base a b ha hb)
      (fun b h => by rw [wn_b]; exact h) b)
    (fun a h => by rw [wn_a]; exact h) a

end LibAccWin5

#print axioms LibAccWin5.it_add
#print axioms LibAccWin5.gm80
#print axioms LibAccWin5.P_b
#print axioms LibAccWin5.per_ind
#print axioms LibAccWin5.allB_spec
#print axioms LibAccWin5.gp40_base
#print axioms LibAccWin5.gp40
#print axioms LibAccWin5.P_a
#print axioms LibAccWin5.wn_a
#print axioms LibAccWin5.wn_b
#print axioms LibAccWin5.stp_st0
#print axioms LibAccWin5.row_spec
#print axioms LibAccWin5.rows_ok
#print axioms LibAccWin5.wn_base
#print axioms LibAccWin5.win5
