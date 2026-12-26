/-
  lib/acc/AccZs4Z2.lean — T46 shared library, P vs NP cell 5' (round 1381, ladder Z4b: zs4_z2, route M of W67).
  The Z_2 side of the zero-sum bound zs4: if n vectors g 0, ..., g (n-1) in (Z/2)^B (g j t = coordinate t of vector j)
  have no zero-sum selection of size 2 mod 4, then n <= 2B + 2 (zs4_z2). Equivalently every 2B + 3 vectors of (Z/2)^B
  contain a nonempty zero-sum selection of size 2 mod 4. Proof: the even zero-sum selections form the null space of the
  B coordinate rows plus the all-ones row, of dimension >= n - B - 1 (AccF2Null.null_basis); by hypothesis each of
  them has weight 0 mod 4, so by the weight identity wt(x xor y) + 2 wt(x and y) = wt x + wt y (wt_xor) any two meet
  evenly and the basis is self-orthogonal; AccF2OrthDim.orth_dim2 gives 2(n - B - 1) <= n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2Null
namespace LibAccZs4Z2
set_option autoImplicit false
open LibAccF2Enum (dot)
open LibAccF2Perp (Indep dot_congr2)
open LibAccF2OrthDim (SelfOrth orth_dim2)
open LibAccF2Null (null_basis dot_first_xor beq_ff)
open LibMod (md)

/-- number of j < n with x j. -/
def wt : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, x => wt n x + cond (x n) 1 0

theorem wt_congr (x y : Nat → Bool) (h : ∀ j, x j = y j) : ∀ n, wt n x = wt n y
  | 0 => rfl
  | n + 1 => by show wt n x + cond (x n) 1 0 = wt n y + cond (y n) 1 0; rw [wt_congr x y h n, h n]

theorem aux4 (p q r s a b d e : Nat) (ih : p + 2 * q = r + s) (h : a + 2 * b = d + e) :
    p + a + 2 * (q + b) = r + d + (s + e) := by
  calc p + a + 2 * (q + b) = (p + 2 * q) + (a + 2 * b) := by lib_nat
    _ = (r + s) + (d + e) := by rw [ih, h]
    _ = r + d + (s + e) := by lib_nat

/-- **weight identity**. -/
theorem wt_xor : ∀ n (x y : Nat → Bool),
    wt n (fun j => xor (x j) (y j)) + 2 * wt n (fun j => x j && y j) = wt n x + wt n y
  | 0, _, _ => rfl
  | n + 1, x, y => by
    show wt n (fun j => xor (x j) (y j)) + cond (xor (x n) (y n)) 1 0 +
        2 * (wt n (fun j => x j && y j) + cond (x n && y n) 1 0) = wt n x + cond (x n) 1 0 + (wt n y + cond (y n) 1 0)
    have ih := wt_xor n x y
    cases x n <;> cases y n <;> exact aux4 _ _ _ _ _ _ _ _ ih rfl

/-- the weight of x and y has the parity of the inner product. -/
theorem wt_dot : ∀ n (z y : Nat → Bool), Exists fun h => wt n (fun j => z j && y j) = 2 * h + cond (dot n z y) 1 0
  | 0, _, _ => ⟨0, rfl⟩
  | n + 1, z, y => by
    have ⟨h, eh⟩ := wt_dot n z y
    show Exists fun h' => wt n (fun j => z j && y j) + cond (z n && y n) 1 0 =
      2 * h' + cond (xor (dot n z y) (z n && y n)) 1 0
    rw [eh]
    cases dot n z y <;> cases (z n && y n)
    · exact ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
    · exact ⟨h, rfl⟩
    · exact ⟨h + 1, by show 2 * h + 1 + 1 = 2 * (h + 1) + 0; lib_nat⟩

theorem add_cancel_l : ∀ a b c : Nat, a + b ≤ a + c → b ≤ c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    have e1 : a + 1 + b = (a + b) + 1 := by lib_nat
    have e2 : a + 1 + c = (a + c) + 1 := by lib_nat
    rw [e1, e2] at h
    exact add_cancel_l a b c (Nat.le_of_succ_le_succ h)

/-- the rows: coordinates t < B of the vectors, and the all-ones row at t = B. -/
def rows (B : Nat) (g : Nat → Nat → Bool) (t : Nat) : Nat → Bool := fun j => cond (Nat.beq t B) true (g j t)

/-- even zero-sum selections. -/
def ZE (n B : Nat) (g : Nat → Nat → Bool) (x : Nat → Bool) : Prop := ∀ t, t < B + 1 → dot n x (rows B g t) = false

theorem ze_xor (n B : Nat) (g : Nat → Nat → Bool) (x y : Nat → Bool) (hx : ZE n B g x) (hy : ZE n B g y) :
    ZE n B g (fun j => xor (x j) (y j)) := fun t ht => by
  rw [dot_first_xor, hx t ht, hy t ht]; rfl

/-- an even zero-sum selection has weight 0 mod 4 under the hypothesis. -/
theorem ze_wt (n B : Nat) (g : Nat → Nat → Bool)
    (hno : ∀ x : Nat → Bool, (∀ t, t < B → dot n x (fun j => g j t) = false) → md 4 (wt n x) ≠ 2)
    (x : Nat → Bool) (hx : ZE n B g x) : Exists fun a => wt n x = 4 * a := by
  have hzs : ∀ t, t < B → dot n x (fun j => g j t) = false := fun t ht => by
    have := hx t (Nat.lt_succ_of_lt ht)
    rw [dot_congr2 x (rows B g t) (fun j => g j t) n (fun j => by
      show cond (Nat.beq t B) true (g j t) = g j t
      rw [beq_ff (Nat.ne_of_lt ht)]; rfl)] at this
    exact this
  have hev : dot n x (fun _ => true) = false := by
    have := hx B (Nat.lt_succ_self B)
    rw [dot_congr2 x (rows B g B) (fun _ => true) n (fun j => by
      show cond (Nat.beq B B) true (g j B) = true
      rw [LibAccF2Enum.beq_self B]; rfl)] at this
    exact this
  have ⟨h, eh⟩ := wt_dot n x (fun _ => true)
  rw [hev, wt_congr (fun j => x j && true) x (fun j => by cases x j <;> rfl) n] at eh
  have hs := LibMod.spec 2 h
  have hr := LibMod.md_lt (Nat.succ_pos 1) h
  have hn2 := hno x hzs
  generalize LibMod.dv 2 h = q at hs
  generalize md 2 h = r at hs hr
  rw [eh, hs] at hn2
  match r, hr with
  | 0, _ => exact ⟨q, by rw [eh, hs]; show 2 * (2 * q + 0) + 0 = 4 * q; lib_nat⟩
  | 1, _ =>
    have : md 4 (2 * (2 * q + 1) + 0) = 2 := by
      rw [show 2 * (2 * q + 1) + 0 = 2 + 4 * q by lib_nat, LibMod.md_add_mul (by decide)]; rfl
    exact absurd this hn2
  | r + 2, h2 => exact absurd h2 (Nat.not_lt_of_ge (Nat.le_add_left 2 r))

/-- two even zero-sum selections are orthogonal. -/
theorem ze_orth (n B : Nat) (g : Nat → Nat → Bool)
    (hno : ∀ x : Nat → Bool, (∀ t, t < B → dot n x (fun j => g j t) = false) → md 4 (wt n x) ≠ 2)
    (x y : Nat → Bool) (hx : ZE n B g x) (hy : ZE n B g y) : dot n x y = false := by
  have ⟨a, ea⟩ := ze_wt n B g hno x hx
  have ⟨b, eb⟩ := ze_wt n B g hno y hy
  have ⟨c, ec⟩ := ze_wt n B g hno _ (ze_xor n B g x y hx hy)
  have ⟨h, eh⟩ := wt_dot n x y
  have w := wt_xor n x y
  rw [ea, eb, ec, eh] at w
  cases e : dot n x y with
  | false => rfl
  | true =>
    rw [e] at w
    have w' : 4 * c + 2 * (2 * h + 1) = 4 * a + 4 * b := w
    have m := congrArg (md 4) w'
    rw [show 4 * c + 2 * (2 * h + 1) = 2 + 4 * (c + h) by lib_nat, LibMod.md_add_mul (by decide),
      show 4 * a + 4 * b = 0 + 4 * (a + b) by lib_nat, LibMod.md_add_mul (by decide)] at m
    exact absurd m (by decide)

/-- **zs4_z2**: n vectors of (Z/2)^B without a zero-sum selection of size 2 mod 4 number at most 2B + 2. -/
theorem zs4_z2 (n B : Nat) (g : Nat → Nat → Bool)
    (hno : ∀ x : Nat → Bool, (∀ t, t < B → dot n x (fun j => g j t) = false) → md 4 (wt n x) ≠ 2) :
    n ≤ 2 * B + 2 := by
  have ⟨k, V, hk, hI, hN⟩ := null_basis n (rows B g) (B + 1)
  have hS : SelfOrth n k V := fun i j hi hj =>
    ze_orth n B g hno (V i) (V j) (fun t ht => hN i hi t ht) (fun t ht => hN j hj t ht)
  have h2 := orth_dim2 n k V hI hS
  have hkB : k ≤ B + 1 := add_cancel_l k k (B + 1) (Nat.le_trans h2 hk)
  calc n ≤ k + (B + 1) := hk
    _ ≤ (B + 1) + (B + 1) := Nat.add_le_add_right hkB _
    _ = 2 * B + 2 := by lib_nat

end LibAccZs4Z2

#print axioms LibAccZs4Z2.zs4_z2
#print axioms LibAccZs4Z2.ze_orth
#print axioms LibAccZs4Z2.ze_wt
#print axioms LibAccZs4Z2.ze_xor
#print axioms LibAccZs4Z2.wt_xor
#print axioms LibAccZs4Z2.wt_dot
#print axioms LibAccZs4Z2.wt_congr
#print axioms LibAccZs4Z2.add_cancel_l
#print axioms LibAccZs4Z2.aux4
