/-
  ym/DistCount — T45, G18a: counting lattice points by ℓ∞ distance, translation-invariantly.
    win a m = [a − m + j | j < 2m + 1]      mem_win: a ≤ c + m, c ≤ a + m ⇒ c ∈ win a m;  len_win = 2m + 1
  Lean 4 core only, no axioms.
-/
import ym.Cube
import lib.NatSub
import ym.ZdDist
import ym.ShellSum

namespace DistCount

open YMChain Cube Degree ZdDist ZdLinks Closure InjCount ShellSum

def win (a m : Nat) : List Nat := (rng0 (2 * m + 1)).map (fun j => j + a - m)

theorem len_map'' {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by show (List.map f l).length + 1 = l.length + 1; rw [len_map'' f l]

theorem len_app {α : Type} : ∀ (l m : List α), (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by
    show (l ++ m).length + 1 = (l.length + 1) + m.length
    rw [len_app l m, Nat.succ_add]

theorem len_rng0 : ∀ n, (rng0 n).length = n
  | 0 => rfl
  | n + 1 => by
    show (rng0 n ++ [n]).length = n + 1
    rw [len_app, len_rng0 n]; rfl

theorem len_win (a m : Nat) : (win a m).length = 2 * m + 1 := by
  unfold win; rw [len_map'', len_rng0]

theorem le_cancel_l : ∀ (a t s : Nat), a + t ≤ a + s → t ≤ s
  | 0, t, s, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, t, s, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact le_cancel_l a t s (Nat.le_of_succ_le_succ h)

theorem mem_win (a m c : Nat) (h1 : a ≤ c + m) (h2 : c ≤ a + m) : memL c (win a m) := by
  obtain ⟨t, ht⟩ := LibNatSub.le_ex h1
  -- c + m = a + t, t ≤ 2m
  have ht2 : t ≤ 2 * m := by
    have : a + t ≤ a + 2 * m := by
      rw [← ht, show 2 * m = m + m from by lib_nat, ← Nat.add_assoc]
      exact Nat.add_le_add_right h2 m
    exact le_cancel_l a t (2 * m) this
  have e : t + a - m = c := by
    rw [Nat.add_comm t a, ← ht]; exact LibNatSub.add_sub_r c m
  rw [← e]
  exact mem_map_f (fun j => j + a - m) (rng0 (2 * m + 1)) t (mem_rng0 _ t (Nat.lt_succ_of_le ht2))

def winCube : List Nat → Nat → List (List Nat)
  | [], _ => [[]]
  | a :: x, m => consAll (winCube x m) (win a m)

theorem len_consAll (vs : List (List Nat)) : ∀ cs : List Nat, (consAll vs cs).length = cs.length * vs.length
  | [] => (Nat.zero_mul _).symm
  | c :: cs => by
    show (vs.map (fun v => c :: v) ++ consAll vs cs).length = (cs.length + 1) * vs.length
    rw [len_app, len_map'', len_consAll vs cs, Nat.succ_mul, Nat.add_comm]

theorem len_winCube (m : Nat) : ∀ x : List Nat, (winCube x m).length = (2 * m + 1) ^ x.length
  | [] => rfl
  | a :: x => by
    show (consAll (winCube x m) (win a m)).length = (2 * m + 1) ^ (x.length + 1)
    rw [len_consAll, len_win, len_winCube m x, Nat.pow_succ, Nat.mul_comm]

theorem mem_winCube (m : Nat) : ∀ (x y : List Nat), y.length = x.length → dcl m x y → memL y (winCube x m)
  | [], [], _, _ => Or.inl rfl
  | [], _ :: _, h, _ => absurd h Nat.noConfusion
  | _ :: _, [], h, _ => absurd h Nat.noConfusion
  | a :: x, c :: y, h, hd => by
    have h0 := hd 0
    have ht : dcl m x y := fun i => hd (i + 1)
    exact mem_consAll (winCube x m) y (mem_winCube m x y (Nat.succ.inj h) ht) (win a m) c
      (mem_win a m c h0.1 h0.2)

/-- plaquettes with base within distance m of x₀ -/
def winP (x0 : List Nat) (m d : Nat) : List Pq := withPairs (pairs d) (winCube x0 m)

theorem len_withPairs (ps : List (Nat × Nat)) : ∀ xs : List (List Nat), (withPairs ps xs).length = xs.length * ps.length
  | [] => (Nat.zero_mul _).symm
  | x :: xs => by
    show (ps.map (fun ab => (x, ab.1, ab.2)) ++ withPairs ps xs).length = (xs.length + 1) * ps.length
    rw [len_app, len_map'', len_withPairs ps xs, Nat.succ_mul, Nat.add_comm]

theorem len_pairs_le : ∀ d, (pairs d).length ≤ d * d
  | 0 => Nat.le_refl 0
  | d + 1 => by
    show (pairs d ++ (rng0 d).map (fun a => (a, d))).length ≤ (d + 1) * (d + 1)
    rw [len_app, len_map'', len_rng0]
    have ih := len_pairs_le d
    have e : (d + 1) * (d + 1) = d * d + d + (d + 1) := by lib_nat
    rw [e]
    exact Nat.le_trans (Nat.add_le_add_right ih d) (Nat.le_add_right _ _)

theorem mem_winP (x0 : List Nat) (m d : Nat) (q : Pq) (hl : q.1.length = x0.length) (hd : dcl m x0 q.1)
    (hab : q.2.1 < q.2.2) (hb : q.2.2 < d) : memL q (winP x0 m d) :=
  mem_withPairs (pairs d) (q.2.1, q.2.2) (mem_pairs d _ _ hab hb) (winCube x0 m) q.1 (mem_winCube m x0 q.1 hl hd)

/-- **Shell count by distance.** If the indices ys are distinct, index z carries the plaquette plaq z, distinct indices
  carry distinct plaquettes, and every index of shell k sits within distance m of x₀ (as a valid plaquette of Z^d with
  base of the right length), then #shell k ≤ (2m+1)^{#x₀} · d². -/
theorem shell_count_dist (sh : Nat → Nat) (k : Nat) (plaq : Nat → Pq) (x0 : List Nat) (m d : Nat)
    (ys : List Nat) (hnd : nodupL ys)
    (hin : ∀ z, memL z ys → sh z = k → (plaq z).1.length = x0.length ∧ dcl m x0 (plaq z).1 ∧
      (plaq z).2.1 < (plaq z).2.2 ∧ (plaq z).2.2 < d)
    (hinj : ∀ z z', memL z ys → memL z' ys → plaq z = plaq z' → z = z') :
    ccount sh k ys ≤ (2 * m + 1) ^ x0.length * (d * d) := by
  have c := count_inj (fun z => decide (sh z = k)) plaq ys (winP x0 m d) hnd
    (fun z hz hφ => by
      obtain ⟨h1, h2, h3, h4⟩ := hin z hz (of_decide_eq_true hφ)
      exact mem_winP x0 m d _ h1 h2 h3 h4)
    (fun z z' hz hz' _ _ e => hinj z z' hz hz' e)
  unfold winP at c
  rw [len_withPairs, len_winCube] at c
  exact Nat.le_trans c (Nat.mul_le_mul_left _ (len_pairs_le d))

theorem lin_le_pow3 : ∀ k, 2 * k + 5 ≤ 5 * 3 ^ k
  | 0 => Nat.le_refl 5
  | k + 1 => by
    have ih := lin_le_pow3 k
    have e1 : 2 * (k + 1) + 5 = (2 * k + 5) + 2 := by lib_nat
    have e2 : 5 * 3 ^ (k + 1) = 5 * 3 ^ k + (5 * 3 ^ k + 5 * 3 ^ k) := by rw [Nat.pow_succ]; lib_nat
    rw [e1, e2]
    have p1 : 1 ≤ 5 * 3 ^ k := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le (2 * k + 4))) ih
    exact Nat.add_le_add ih (Nat.add_le_add p1 p1)

theorem mul_pow' (a b : Nat) : ∀ d, (a * b) ^ d = a ^ d * b ^ d
  | 0 => rfl
  | d + 1 => by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow' a b d]; lib_nat

theorem pow_pow_comm (a : Nat) : ∀ k d, (a ^ k) ^ d = (a ^ d) ^ k
  | k, 0 => by show 1 = (1 : Nat) ^ k; exact (Nat.one_pow k).symm
  | k, d + 1 => by
    rw [Nat.pow_succ, pow_pow_comm a k d, Nat.pow_succ a d, mul_pow']

/-- **Exponential shell bound:** #shell k ≤ (d² 5^{#x₀}) (3^{#x₀})^k when shell k lies within distance k + 2. -/
theorem shell_exp (sh : Nat → Nat) (plaq : Nat → Pq) (x0 : List Nat) (d : Nat) (ys : List Nat) (hnd : nodupL ys)
    (hin : ∀ k z, memL z ys → sh z = k → (plaq z).1.length = x0.length ∧ dcl (k + 2) x0 (plaq z).1 ∧
      (plaq z).2.1 < (plaq z).2.2 ∧ (plaq z).2.2 < d)
    (hinj : ∀ z z', memL z ys → memL z' ys → plaq z = plaq z' → z = z') :
    ∀ k, ccount sh k ys ≤ (d * d * 5 ^ x0.length) * (3 ^ x0.length) ^ k := by
  intro k
  have c := shell_count_dist sh k plaq x0 (k + 2) d ys hnd (hin k) hinj
  have b : (2 * (k + 2) + 1) ^ x0.length ≤ 5 ^ x0.length * (3 ^ x0.length) ^ k := by
    rw [show 2 * (k + 2) + 1 = 2 * k + 5 from by lib_nat, ← pow_pow_comm, ← mul_pow']
    exact Nat.pow_le_pow_left (lin_le_pow3 k) _
  refine Nat.le_trans c ?_
  have := Nat.mul_le_mul_right (d * d) b
  rw [show d * d * 5 ^ x0.length * (3 ^ x0.length) ^ k = 5 ^ x0.length * (3 ^ x0.length) ^ k * (d * d) from by lib_nat]
  exact this

end DistCount

#print axioms DistCount.len_win
#print axioms DistCount.mem_win
#print axioms DistCount.len_winCube
#print axioms DistCount.mem_winCube
#print axioms DistCount.shell_count_dist
#print axioms DistCount.shell_exp
#print axioms DistCount.lin_le_pow3
#print axioms DistCount.mul_pow'
#print axioms DistCount.pow_pow_comm
