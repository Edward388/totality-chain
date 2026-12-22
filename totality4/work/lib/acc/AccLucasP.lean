/-
  lib/acc/AccLucasP.lean — T46 shared library, P vs NP cell 5' (round 263, route (ii) for prime powers p^j): **Lucas's
  theorem modulo any prime p = k + 1**, in Nat with CgP p x y := ∃ u v, x + p·u = y + p·v. The absorption identity
  (k+1)·C(n+1, k+1) = (n+1)·C(n, k) (absorb) and Euclid give p ∣ C(p, i) for 0 < i < p (chp_dvd); with the shifted
  column bP p n i = C(n, i − p) (0 for i < p), which satisfies Pascal's rule (bP_pascal), this gives
  C(n + p, i) ≡ C(n, i) + C(n, i − p) (stepP) and, for r, s < p,
      C(p·a + r, p·b + s) ≡ C(a, b) · C(r, s)  (mod p)                     (lucasP)
    CgP, cgp_refl, cgp_symm, cgp_trans, cgp_add, cgp_mul, cgp_p, ch_self, absorb, chp_dvd, bP, bP_lt, bP_add,
    bP_zero, bP_pascal, stepP, lucasP
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucas
import lib.ZpField

namespace LibAccLucasP
open LibAccBinom LibAccLucas3 LibAccLucas

def CgP (p x y : Nat) : Prop := ∃ u v, x + p * u = y + p * v

theorem cgp_refl (p x : Nat) : CgP p x x := ⟨0, 0, rfl⟩

theorem cgp_symm {p x y : Nat} (h : CgP p x y) : CgP p y x :=
  match h with
  | ⟨u, v, e⟩ => ⟨v, u, e.symm⟩

theorem cgp_trans {p x y z : Nat} (h1 : CgP p x y) (h2 : CgP p y z) : CgP p x z :=
  match h1, h2 with
  | ⟨u, v, e1⟩, ⟨u', v', e2⟩ => ⟨u + u', v + v', by
      have : x + p * (u + u') = (x + p * u) + p * u' := by lib_nat
      rw [this, e1]
      have : y + p * v + p * u' = (y + p * u') + p * v := by lib_nat
      rw [this, e2]; lib_nat⟩

theorem cgp_add {p x y x' y' : Nat} (h1 : CgP p x y) (h2 : CgP p x' y') : CgP p (x + x') (y + y') :=
  match h1, h2 with
  | ⟨u, v, e1⟩, ⟨u', v', e2⟩ => ⟨u + u', v + v', by
      have : x + x' + p * (u + u') = (x + p * u) + (x' + p * u') := by lib_nat
      rw [this, e1, e2]; lib_nat⟩

theorem cgp_mul {p x y : Nat} (c : Nat) (h : CgP p x y) : CgP p (x * c) (y * c) :=
  match h with
  | ⟨u, v, e⟩ => ⟨u * c, v * c, by
      have : x * c + p * (u * c) = (x + p * u) * c := by lib_nat
      rw [this, e]; lib_nat⟩

theorem cgp_p (p x w : Nat) : CgP p (x + p * w) x := ⟨0, w, rfl⟩

theorem ch_self : ∀ n, ch n n = 1
  | 0 => rfl
  | n + 1 => by
    show ch n n + ch n (n + 1) = 1
    rw [ch_self n, ch_lt n (n + 1) (Nat.lt_succ_self n)]

/-- **Absorption: (k+1)·C(n+1, k+1) = (n+1)·C(n, k).** -/
theorem absorb : ∀ n k, (k + 1) * ch (n + 1) (k + 1) = (n + 1) * ch n k
  | 0, 0 => rfl
  | 0, j + 1 => by
    show (j + 1 + 1) * (ch 0 (j + 1) + ch 0 (j + 1 + 1)) = 1 * ch 0 (j + 1)
    rfl
  | n + 1, 0 => by
    show 1 * ch (n + 2) 1 = (n + 2) * ch (n + 1) 0
    rw [ch_one, ch_zero_r]; lib_nat
  | n + 1, j + 1 => by
    show (j + 2) * (ch (n + 1) (j + 1) + ch (n + 1) (j + 2)) = (n + 2) * ch (n + 1) (j + 1)
    have h1 := absorb n j
    have h2 := absorb n (j + 1)
    have e : ch (n + 1) (j + 1) = ch n j + ch n (j + 1) := rfl
    have l : (j + 2) * (ch (n + 1) (j + 1) + ch (n + 1) (j + 2)) =
        (j + 1) * ch (n + 1) (j + 1) + ch (n + 1) (j + 1) + (j + 1 + 1) * ch (n + 1) (j + 1 + 1) := by
      generalize ch (n + 1) (j + 1) = A; generalize ch (n + 1) (j + 2) = B; lib_nat
    rw [l, h1, h2, e]
    generalize ch n j = A; generalize ch n (j + 1) = B; lib_nat

/-- **p ∣ C(p, i) for 0 < i < p.** -/
theorem chp_dvd (k : Nat) (hp : LibZp.Prime1 k) (j : Nat) (hj : j + 1 < k + 1) : k + 1 ∣ ch (k + 1) (j + 1) := by
  have hd : k + 1 ∣ (j + 1) * ch (k + 1) (j + 1) := ⟨ch k j, absorb k j⟩
  match LibGcd.euclid_prime hp hd with
  | Or.inl h => exact absurd (LibZp.zero_of_dvd_lt k hj h) (Nat.succ_ne_zero' j)
  | Or.inr h => exact h
where Nat.succ_ne_zero' (j : Nat) : j + 1 ≠ 0 := fun h => Nat.noConfusion h

/-- the shifted column C(n, i − p), zero for i < p. -/
def bP : Nat → Nat → Nat → Nat
  | 0, n, i => ch n i
  | _ + 1, _, 0 => 0
  | p + 1, n, i + 1 => bP p n i

theorem bP_lt : ∀ (p n i : Nat), i < p → bP p n i = 0
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | p + 1, n, i + 1, h => bP_lt p n i (Nat.lt_of_succ_lt_succ h)

theorem bP_add : ∀ (p n j : Nat), bP p n (j + p) = ch n j
  | 0, _, _ => rfl
  | p + 1, n, j => bP_add p n j

theorem bP_zero : ∀ (p n : Nat), bP p (n + 1) 0 = bP p n 0
  | 0, n => by show ch (n + 1) 0 = ch n 0; rw [ch_zero_r, ch_zero_r]
  | _ + 1, _ => rfl

/-- **Pascal's rule for the shifted column.** -/
theorem bP_pascal : ∀ (p n i : Nat), bP p (n + 1) (i + 1) = bP p n i + bP p n (i + 1)
  | 0, _, _ => rfl
  | p + 1, n, 0 => by
    show bP p (n + 1) 0 = 0 + bP p n 0
    rw [bP_zero, Nat.zero_add]
  | p + 1, n, i + 1 => bP_pascal p n i

/-- **C(n + p, i) ≡ C(n, i) + C(n, i − p) (mod p) for p prime.** -/
theorem stepP (k : Nat) (hp : LibZp.Prime1 k) : ∀ n i, CgP (k + 1) (ch (n + (k + 1)) i) (ch n i + bP (k + 1) n i)
  | 0, i => by
    rw [Nat.zero_add]
    match Nat.decLt i (k + 1) with
    | isTrue hi =>
      rw [bP_lt _ _ _ hi]
      match i, hi with
      | 0, _ => exact cgp_refl _ _
      | j + 1, hi =>
        obtain ⟨c, hc⟩ := chp_dvd k hp j hi
        rw [hc]
        exact ⟨0, c, by show (k + 1) * c + (k + 1) * 0 = 0 + 0 + (k + 1) * c; lib_nat⟩
    | isFalse hi =>
      obtain ⟨j, ej⟩ := Nat.le.dest (Nat.le_of_not_lt hi)
      have e2 : i = j + (k + 1) := by rw [← ej]; lib_nat
      rw [e2, bP_add]
      match j with
      | 0 =>
        rw [Nat.zero_add, ch_self]
        exact cgp_refl _ _
      | j' + 1 =>
        rw [ch_lt (k + 1) (j' + 1 + (k + 1)) (Nat.le.intro (by lib_nat : k + 1 + 1 + j' = j' + 1 + (k + 1)))]
        exact cgp_refl _ _
  | n + 1, 0 => by
    rw [ch_zero_r, ch_zero_r, show bP (k + 1) (n + 1) 0 = 0 from rfl]
    exact cgp_refl _ _
  | n + 1, j + 1 => by
    have e : n + 1 + (k + 1) = (n + (k + 1)) + 1 := by lib_nat
    rw [e]
    show CgP (k + 1) (ch (n + (k + 1)) j + ch (n + (k + 1)) (j + 1)) (ch (n + 1) (j + 1) + bP (k + 1) (n + 1) (j + 1))
    rw [bP_pascal]
    have h1 := stepP k hp n j
    have h2 := stepP k hp n (j + 1)
    refine cgp_trans (cgp_add h1 h2) ?_
    have e3 : ch (n + 1) (j + 1) = ch n j + ch n (j + 1) := rfl
    rw [e3]
    generalize ch n j = A; generalize ch n (j + 1) = B; generalize bP (k + 1) n j = C
    generalize bP (k + 1) n (j + 1) = D
    exact ⟨0, 0, by lib_nat⟩

/-- **Lucas's theorem modulo a prime p = k + 1.** -/
theorem lucasP (k : Nat) (hp : LibZp.Prime1 k) (r s : Nat) (hr : r < k + 1) (hs : s < k + 1) :
    ∀ a b : Nat, CgP (k + 1) (ch ((k + 1) * a + r) ((k + 1) * b + s)) (ch a b * ch r s)
  | 0, 0 => by
    show CgP (k + 1) (ch ((k + 1) * 0 + r) ((k + 1) * 0 + s)) (1 * ch r s)
    rw [show (k + 1) * 0 + r = r by lib_nat, show (k + 1) * 0 + s = s by lib_nat, Nat.one_mul]
    exact cgp_refl _ _
  | 0, b + 1 => by
    show CgP (k + 1) (ch ((k + 1) * 0 + r) ((k + 1) * (b + 1) + s)) (0 * ch r s)
    have hl : r < (k + 1) * (b + 1) + s :=
      Nat.lt_of_lt_of_le hr (Nat.le_trans (Nat.le_add_left (k + 1) ((k + 1) * b))
        (Nat.le_trans (Nat.le_of_eq (by lib_nat : (k + 1) * b + (k + 1) = (k + 1) * (b + 1))) (Nat.le_add_right _ s)))
    rw [show (k + 1) * 0 + r = r by lib_nat, ch_lt _ _ hl, Nat.zero_mul]
    exact cgp_refl _ 0
  | a + 1, b => by
    have e : (k + 1) * (a + 1) + r = ((k + 1) * a + r) + (k + 1) := by lib_nat
    rw [e]
    refine cgp_trans (stepP k hp ((k + 1) * a + r) ((k + 1) * b + s)) ?_
    match b with
    | 0 =>
      have hb : bP (k + 1) ((k + 1) * a + r) ((k + 1) * 0 + s) = 0 := by
        rw [show (k + 1) * 0 + s = s by lib_nat]; exact bP_lt _ _ s hs
      rw [hb]
      have h0 := lucasP k hp r s hr hs a 0
      have e1 : ch (a + 1) 0 = ch a 0 := by rw [ch_zero_r, ch_zero_r]
      rw [e1]
      exact h0
    | b' + 1 =>
      have hb : bP (k + 1) ((k + 1) * a + r) ((k + 1) * (b' + 1) + s) = ch ((k + 1) * a + r) ((k + 1) * b' + s) := by
        rw [show (k + 1) * (b' + 1) + s = ((k + 1) * b' + s) + (k + 1) by lib_nat, bP_add]
      rw [hb]
      have h1 := lucasP k hp r s hr hs a (b' + 1)
      have h2 := lucasP k hp r s hr hs a b'
      have e2 : ch (a + 1) (b' + 1) * ch r s = ch a (b' + 1) * ch r s + ch a b' * ch r s := by
        show (ch a b' + ch a (b' + 1)) * ch r s = ch a (b' + 1) * ch r s + ch a b' * ch r s
        generalize ch a b' = A; generalize ch a (b' + 1) = B; generalize ch r s = C; lib_nat
      rw [e2]
      exact cgp_add h1 h2

end LibAccLucasP

#print axioms LibAccLucasP.cgp_refl
#print axioms LibAccLucasP.cgp_symm
#print axioms LibAccLucasP.cgp_trans
#print axioms LibAccLucasP.cgp_add
#print axioms LibAccLucasP.cgp_mul
#print axioms LibAccLucasP.cgp_p
#print axioms LibAccLucasP.ch_self
#print axioms LibAccLucasP.absorb
#print axioms LibAccLucasP.chp_dvd
#print axioms LibAccLucasP.bP_lt
#print axioms LibAccLucasP.bP_add
#print axioms LibAccLucasP.bP_zero
#print axioms LibAccLucasP.bP_pascal
#print axioms LibAccLucasP.stepP
#print axioms LibAccLucasP.lucasP
