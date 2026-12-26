/-
  lib/acc/AccTernPar.lean — T46 shared library, P vs NP cell 5' (round 1262, ladder J3: ternary weights mod 2).
  For ternary vectors a, b (entries below 3) on r coordinates, with binary images X (positions of 1s, then of 2s)
  and Y (swapped) of length r + r: par_add (wt (a + b) + wt a + wt b = ip (X a) (X b) mod 2), par_sub (same with
  a - b and ip (X a) (Y b)), ip_self / ip_selfY (ip (X a) (X a) = wt a), ip_cross (ip (X a) (Y a) = 0 mod 2), ip_YY.
  Per-coordinate facts by decide on 3 x 3 cases.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGramF2
namespace LibAccTernPar
open LibMod (md md_add)
open LibAccCoverB (sumN sum_add)
open LibAccGramF2 (two_pos md2_sum)

def nz (a : Nat) : Nat := cond (Nat.beq a 0) 0 1
def e1 (a : Nat) : Nat := cond (Nat.beq a 1) 1 0
def e2 (a : Nat) : Nat := cond (Nat.beq a 2) 1 0

/-- Ternary weight over the first r coordinates. -/
def wt (a : Nat → Nat) (r : Nat) : Nat := sumN (fun t => nz (a t)) r

def ad3 (a b : Nat → Nat) (t : Nat) : Nat := (a t + b t) % 3
def sb3 (a b : Nat → Nat) (t : Nat) : Nat := (a t + 2 * b t) % 3

/-- Binary images of length r + r: positions of 1s, then positions of 2s (X); swapped (Y). -/
def X (a : Nat → Nat) (r j : Nat) : Nat := cond (Nat.blt j r) (e1 (a j)) (e2 (a (j - r)))
def Y (a : Nat → Nat) (r j : Nat) : Nat := cond (Nat.blt j r) (e2 (a j)) (e1 (a (j - r)))

def ip (f g : Nat → Nat) (n : Nat) : Nat := sumN (fun j => f j * g j) n

theorem c_add : ∀ a, a < 3 → ∀ b, b < 3 → md 2 (nz ((a + b) % 3) + nz a + nz b) = md 2 (e1 a * e1 b + e2 a * e2 b) := by
  decide
theorem c_sub : ∀ a, a < 3 → ∀ b, b < 3 → md 2 (nz ((a + 2 * b) % 3) + nz a + nz b) = md 2 (e1 a * e2 b + e2 a * e1 b) := by
  decide
theorem c_self : ∀ a, a < 3 → e1 a * e1 a + e2 a * e2 a = nz a := by decide
theorem c_cross : ∀ a, a < 3 → md 2 (e1 a * e2 a + e2 a * e1 a) = 0 := by decide

theorem sum_split (h : Nat → Nat) (r : Nat) : ∀ m : Nat, sumN h (r + m) = sumN h r + sumN (fun t => h (r + t)) m
  | 0 => rfl
  | m + 1 => by
    show sumN h (r + m) + h (r + m) = sumN h r + (sumN (fun t => h (r + t)) m + h (r + m))
    rw [sum_split h r m, Nat.add_assoc]

theorem sum_congr (f g : Nat → Nat) : ∀ m : Nat, (∀ i, i < m → f i = g i) → sumN f m = sumN g m
  | 0, _ => rfl
  | m + 1, h => by
    show sumN f m + f m = sumN g m + g m
    rw [sum_congr f g m (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem blt_t {t r : Nat} (h : t < r) : Nat.blt t r = true := Nat.ble_eq_true_of_le h
theorem blt_f (t r : Nat) : Nat.blt (r + t) r = false := by
  cases hb : Nat.blt (r + t) r
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_lt_of_ge (Nat.le_add_right r t))
theorem sub_rt (r t : Nat) : r + t - r = t := by
  induction r with
  | zero => exact Nat.zero_add t
  | succ r ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]

/-- Inner products of the images split into the two halves. -/
theorem ip_split (f1 f2 g1 g2 : Nat → Nat) (a b : Nat → Nat) (r : Nat) :
    ip (fun j => cond (Nat.blt j r) (f1 (a j)) (f2 (a (j - r)))) (fun j => cond (Nat.blt j r) (g1 (b j)) (g2 (b (j - r)))) (r + r)
      = sumN (fun t => f1 (a t) * g1 (b t) + f2 (a t) * g2 (b t)) r := by
  unfold ip
  rw [sum_split, ← sum_add]
  exact sum_congr _ _ r (fun t ht => by
    show cond (Nat.blt t r) _ _ * cond (Nat.blt t r) _ _ + cond (Nat.blt (r + t) r) _ _ * cond (Nat.blt (r + t) r) _ _ = _
    rw [blt_t ht, blt_f, sub_rt]; rfl)

theorem sum3 (f g h : Nat → Nat) (r : Nat) : sumN f r + sumN g r + sumN h r = sumN (fun t => f t + g t + h t) r := by
  rw [← sum_add, ← sum_add]

/-- **par_add.** wt (a + b) + wt a + wt b = ip (X a) (X b) mod 2 (ternary vectors, entries below 3). -/
theorem par_add (a b : Nat → Nat) (r : Nat) (ha : ∀ t, t < r → a t < 3) (hb : ∀ t, t < r → b t < 3) :
    md 2 (wt (ad3 a b) r + wt a r + wt b r) = md 2 (ip (X a r) (X b r) (r + r)) := by
  unfold wt X
  rw [ip_split, sum3]
  exact md2_sum _ _ r (fun t ht => c_add (a t) (ha t ht) (b t) (hb t ht))

/-- **par_sub.** wt (a - b) + wt a + wt b = ip (X a) (Y b) mod 2. -/
theorem par_sub (a b : Nat → Nat) (r : Nat) (ha : ∀ t, t < r → a t < 3) (hb : ∀ t, t < r → b t < 3) :
    md 2 (wt (sb3 a b) r + wt a r + wt b r) = md 2 (ip (X a r) (Y b r) (r + r)) := by
  unfold wt X Y
  rw [ip_split, sum3]
  exact md2_sum _ _ r (fun t ht => c_sub (a t) (ha t ht) (b t) (hb t ht))

theorem ip_self (a : Nat → Nat) (r : Nat) (ha : ∀ t, t < r → a t < 3) : ip (X a r) (X a r) (r + r) = wt a r := by
  unfold wt X
  rw [ip_split]
  exact sum_congr _ _ r (fun t ht => c_self (a t) (ha t ht))

theorem ip_selfY (a : Nat → Nat) (r : Nat) (ha : ∀ t, t < r → a t < 3) : ip (Y a r) (Y a r) (r + r) = wt a r := by
  unfold wt Y
  rw [ip_split]
  exact sum_congr _ _ r (fun t ht => (Nat.add_comm _ _).trans (c_self (a t) (ha t ht)))

theorem ip_cross (a : Nat → Nat) (r : Nat) (ha : ∀ t, t < r → a t < 3) : md 2 (ip (X a r) (Y a r) (r + r)) = 0 := by
  unfold X Y
  rw [ip_split]
  rw [md2_sum _ (fun _ => 0) r (fun t ht => (c_cross (a t) (ha t ht)).trans rfl)]
  exact LibAccGramF2.gram_le.sum0 r

theorem ip_YY (a b : Nat → Nat) (r : Nat) : ip (Y a r) (Y b r) (r + r) = ip (X a r) (X b r) (r + r) := by
  unfold X Y
  rw [ip_split, ip_split]
  exact sum_congr _ _ r (fun _ _ => Nat.add_comm _ _)

theorem ip_comm (f g : Nat → Nat) (n : Nat) : ip f g n = ip g f n :=
  sum_congr _ _ n (fun _ _ => Nat.mul_comm _ _)

end LibAccTernPar

#print axioms LibAccTernPar.c_add
#print axioms LibAccTernPar.c_sub
#print axioms LibAccTernPar.c_self
#print axioms LibAccTernPar.c_cross
#print axioms LibAccTernPar.sum_split
#print axioms LibAccTernPar.sum_congr
#print axioms LibAccTernPar.blt_t
#print axioms LibAccTernPar.blt_f
#print axioms LibAccTernPar.sub_rt
#print axioms LibAccTernPar.ip_split
#print axioms LibAccTernPar.sum3
#print axioms LibAccTernPar.par_add
#print axioms LibAccTernPar.par_sub
#print axioms LibAccTernPar.ip_self
#print axioms LibAccTernPar.ip_selfY
#print axioms LibAccTernPar.ip_cross
#print axioms LibAccTernPar.ip_YY
#print axioms LibAccTernPar.ip_comm
