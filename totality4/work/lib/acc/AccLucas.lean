/-
  lib/acc/AccLucas.lean — T46 shared library, P vs NP cell 5' (round 245, route (ii) for moduli 3^j): **Lucas's theorem
  modulo 3** in Nat, with congruence written as Cg3 x y := ∃ u v, x + 3u = y + 3v. The exact step
  C(n+3, k) = C(n, k) + C(n, k−3) + 3w (step3, b3 n k = C(n, k−3) or 0) gives, for r, s < 3,
      C(3a + r, 3b + s) ≡ C(a, b) · C(r, s)  (mod 3)                      (lucas)
  and C(n, k) = 0 for n < k (ch_lt).
    Cg3, cg_refl, cg_symm, cg_trans, cg_add, cg_mul, cg_three, ch_lt, b3, step3, lucas
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucas3

namespace LibAccLucas
open LibAccBinom LibAccLucas3

def Cg3 (x y : Nat) : Prop := ∃ u v, x + 3 * u = y + 3 * v

theorem cg_refl (x : Nat) : Cg3 x x := ⟨0, 0, rfl⟩

theorem cg_symm {x y : Nat} (h : Cg3 x y) : Cg3 y x :=
  match h with
  | ⟨u, v, e⟩ => ⟨v, u, e.symm⟩

theorem cg_trans {x y z : Nat} (h1 : Cg3 x y) (h2 : Cg3 y z) : Cg3 x z :=
  match h1, h2 with
  | ⟨u, v, e1⟩, ⟨u', v', e2⟩ => ⟨u + u', v + v', by
      have : x + 3 * (u + u') = (x + 3 * u) + 3 * u' := by lib_nat
      rw [this, e1]
      have : y + 3 * v + 3 * u' = (y + 3 * u') + 3 * v := by lib_nat
      rw [this, e2]; lib_nat⟩

theorem cg_add {x y x' y' : Nat} (h1 : Cg3 x y) (h2 : Cg3 x' y') : Cg3 (x + x') (y + y') :=
  match h1, h2 with
  | ⟨u, v, e1⟩, ⟨u', v', e2⟩ => ⟨u + u', v + v', by
      have : x + x' + 3 * (u + u') = (x + 3 * u) + (x' + 3 * u') := by lib_nat
      rw [this, e1, e2]; lib_nat⟩

theorem cg_mul {x y : Nat} (c : Nat) (h : Cg3 x y) : Cg3 (x * c) (y * c) :=
  match h with
  | ⟨u, v, e⟩ => ⟨u * c, v * c, by
      have : x * c + 3 * (u * c) = (x + 3 * u) * c := by lib_nat
      rw [this, e]; lib_nat⟩

theorem cg_three (x w : Nat) : Cg3 (x + 3 * w) x := ⟨0, w, rfl⟩

theorem ch_lt : ∀ n k : Nat, n < k → ch n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j + 1, h => by
    have h' : n < j := Nat.lt_of_succ_lt_succ h
    show ch n j + ch n (j + 1) = 0
    rw [ch_lt n j h', ch_lt n (j + 1) (Nat.lt_succ_of_lt h')]

/-- C(n, k − 3), or 0 for k < 3. -/
def b3 (n : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | k + 3 => ch n k

/-- **C(n+3, k) = C(n, k) + C(n, k−3) + 3w.** -/
theorem step3 (n : Nat) : ∀ k, ∃ w, ch (n + 3) k = ch n k + b3 n k + 3 * w
  | 0 => ⟨0, by show ch (n + 3) 0 = ch n 0 + 0 + 3 * 0; rw [ch_zero_r, ch_zero_r]⟩
  | 1 => ⟨1, by show ch (n + 3) 1 = ch n 1 + 0 + 3 * 1; rw [ch_one, ch_one]⟩
  | 2 => ⟨n + 1, by
      show ch (n + 3) 2 = ch n 2 + 0 + 3 * (n + 1)
      have a := ch_two_step (n + 2)
      have b := ch_two_step (n + 1)
      have c := ch_two_step n
      rw [a, b, c]; generalize ch n 2 = A; lib_nat⟩
  | k + 3 => ⟨ch n (k + 1) + ch n (k + 2), by
      show ch (n + 3) (k + 3) = ch n (k + 3) + ch n k + 3 * (ch n (k + 1) + ch n (k + 2))
      have e1 : ch (n + 3) (k + 3) = ch (n + 2) (k + 2) + ch (n + 2) (k + 3) := rfl
      have e2 : ch (n + 2) (k + 2) = ch (n + 1) (k + 1) + ch (n + 1) (k + 2) := rfl
      have e3 : ch (n + 2) (k + 3) = ch (n + 1) (k + 2) + ch (n + 1) (k + 3) := rfl
      have f1 : ch (n + 1) (k + 1) = ch n k + ch n (k + 1) := rfl
      have f2 : ch (n + 1) (k + 2) = ch n (k + 1) + ch n (k + 2) := rfl
      have f3 : ch (n + 1) (k + 3) = ch n (k + 2) + ch n (k + 3) := rfl
      rw [e1, e2, e3, f1, f2, f3]
      generalize ch n k = A; generalize ch n (k + 1) = B; generalize ch n (k + 2) = C; generalize ch n (k + 3) = D
      lib_nat⟩

theorem b3_small (n s : Nat) (hs : s < 3) : b3 n s = 0 :=
  match s, hs with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | s + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 s))

/-- **Lucas's theorem modulo 3.** -/
theorem lucas (r s : Nat) (hr : r < 3) (hs : s < 3) : ∀ a b : Nat, Cg3 (ch (3 * a + r) (3 * b + s)) (ch a b * ch r s)
  | 0, 0 => by
    show Cg3 (ch (3 * 0 + r) (3 * 0 + s)) (1 * ch r s)
    rw [show 3 * 0 + r = r by lib_nat, show 3 * 0 + s = s by lib_nat, Nat.one_mul]
    exact cg_refl _
  | 0, b + 1 => by
    show Cg3 (ch (3 * 0 + r) (3 * (b + 1) + s)) (0 * ch r s)
    have hl : r < 3 * (b + 1) + s :=
      Nat.lt_of_lt_of_le hr (Nat.le_trans (Nat.le_add_left 3 (3 * b))
        (Nat.le_trans (Nat.le_of_eq (by lib_nat : 3 * b + 3 = 3 * (b + 1))) (Nat.le_add_right _ s)))
    rw [show 3 * 0 + r = r by lib_nat, ch_lt _ _ hl, Nat.zero_mul]
    exact cg_refl 0
  | a + 1, b => by
    have e : 3 * (a + 1) + r = (3 * a + r) + 3 := by lib_nat
    rw [e]
    obtain ⟨w, hw⟩ := step3 (3 * a + r) (3 * b + s)
    rw [hw]
    refine cg_trans (cg_three _ w) ?_
    match b with
    | 0 =>
      have hb : b3 (3 * a + r) (3 * 0 + s) = 0 := by
        rw [show 3 * 0 + s = s by lib_nat]; exact b3_small _ s hs
      rw [hb]
      have h0 := lucas r s hr hs a 0
      show Cg3 (ch (3 * a + r) (3 * 0 + s) + 0) (ch (a + 1) 0 * ch r s)
      rw [ch_zero_r, ← ch_zero_r a]
      exact h0
    | b' + 1 =>
      have hb : b3 (3 * a + r) (3 * (b' + 1) + s) = ch (3 * a + r) (3 * b' + s) := by
        rw [show 3 * (b' + 1) + s = (3 * b' + s) + 3 by lib_nat]; rfl
      rw [hb]
      have h1 := lucas r s hr hs a (b' + 1)
      have h2 := lucas r s hr hs a b'
      have e2 : ch (a + 1) (b' + 1) * ch r s = ch a (b' + 1) * ch r s + ch a b' * ch r s := by
        show (ch a b' + ch a (b' + 1)) * ch r s = ch a (b' + 1) * ch r s + ch a b' * ch r s
        generalize ch a b' = A; generalize ch a (b' + 1) = B; generalize ch r s = C; lib_nat
      rw [e2]
      exact cg_add h1 h2

end LibAccLucas

#print axioms LibAccLucas.cg_refl
#print axioms LibAccLucas.cg_symm
#print axioms LibAccLucas.cg_trans
#print axioms LibAccLucas.cg_add
#print axioms LibAccLucas.cg_mul
#print axioms LibAccLucas.cg_three
#print axioms LibAccLucas.ch_lt
#print axioms LibAccLucas.step3
#print axioms LibAccLucas.b3_small
#print axioms LibAccLucas.lucas
