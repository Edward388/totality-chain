/-
  ym/G61Upto — T45, G61a assembled for 1 ≤ n ≤ 49 (levels 2..50): for A ≥ 0, nonzero on 0..n+2 and adjacent
  log-concave, with X_k = (k+1)A_k and S = X⋆X (Cauchy square, `sq`),
    W_{n+1}² S_n S_{n+2} ≤ W_n W_{n+2} S_{n+1}²,   W_m = C(m+3,3) (`wt`).
  Each level is G61Lv<n+1>.level_fun restated through the uniform definitions. Lean 4 core only, no axioms.
-/
import ym.G61Lv2
import ym.G61Lv3
import ym.G61Lv4
import ym.G61Lv5
import ym.G61Lv6
import ym.G61Lv7
import ym.G61Lv8
import ym.G61Lv9
import ym.G61Lv10
import ym.G61Lv11
import ym.G61Lv12
import ym.G61Lv13
import ym.G61Lv14
import ym.G61Lv15
import ym.G61Lv16
import ym.G61Lv17
import ym.G61Lv18
import ym.G61Lv19
import ym.G61Lv20
import ym.G61Lv21
import ym.G61Lv22
import ym.G61Lv23
import ym.G61Lv24
import ym.G61Lv25
import ym.G61Lv26
import ym.G61Lv27
import ym.G61Lv28
import ym.G61Lv29
import ym.G61Lv30
import ym.G61Lv31
import ym.G61Lv32
import ym.G61Lv33
import ym.G61Lv34
import ym.G61Lv35
import ym.G61Lv36
import ym.G61Lv37
import ym.G61Lv38
import ym.G61Lv39
import ym.G61Lv40
import ym.G61Lv41
import ym.G61Lv42
import ym.G61Lv43
import ym.G61Lv44
import ym.G61Lv45
import ym.G61Lv46
import ym.G61Lv47
import ym.G61Lv48
import ym.G61Lv49
import ym.G61Lv50

namespace G61Upto

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- left-nested sum f 0 + f 1 + ... + f m -/
def sumS (f : Nat → R) : Nat → R
  | 0 => f 0
  | m + 1 => K.add (sumS f m) (f (m + 1))

/-- Cauchy square of X_k = (k+1)A_k at index m -/
def sq (A : Nat → R) (m : Nat) : R :=
  sumS K (fun j => K.mul (K.mul (cN K (j + 1)) (A j)) (K.mul (cN K (m - j + 1)) (A (m - j)))) m

/-- C(m+2,2) -/
def tri : Nat → Nat
  | 0 => 1
  | m + 1 => tri m + (m + 2)

/-- C(m+3,3) -/
def wt : Nat → Nat
  | 0 => 1
  | m + 1 => wt m + tri (m + 1)

/-- the Liggett-type inequality at level n+1 -/
def Stmt (A : Nat → R) (n : Nat) : Prop :=
  O.le (K.mul (cN K (wt (n + 1) * wt (n + 1))) (K.mul (sq K A n) (sq K A (n + 2))))
    (K.mul (cN K (wt n * wt (n + 2))) (K.mul (sq K A (n + 1)) (sq K A (n + 1))))

theorem lv1 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 3 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 1 := by
  have e1 : wt 2 * wt 2 = 100 := rfl
  have e2 : wt 1 * wt 3 = 80 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv2.level_fun K O h1 A hnn hne hlc

theorem lv2 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 4 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 2 := by
  have e1 : wt 3 * wt 3 = 400 := rfl
  have e2 : wt 2 * wt 4 = 350 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv3.level_fun K O h1 A hnn hne hlc

theorem lv3 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 5 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 3 := by
  have e1 : wt 4 * wt 4 = 1225 := rfl
  have e2 : wt 3 * wt 5 = 1120 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv4.level_fun K O h1 A hnn hne hlc

theorem lv4 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 6 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 4 := by
  have e1 : wt 5 * wt 5 = 3136 := rfl
  have e2 : wt 4 * wt 6 = 2940 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv5.level_fun K O h1 A hnn hne hlc

theorem lv5 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 7 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 5 := by
  have e1 : wt 6 * wt 6 = 7056 := rfl
  have e2 : wt 5 * wt 7 = 6720 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv6.level_fun K O h1 A hnn hne hlc

theorem lv6 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 8 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 6 := by
  have e1 : wt 7 * wt 7 = 14400 := rfl
  have e2 : wt 6 * wt 8 = 13860 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv7.level_fun K O h1 A hnn hne hlc

theorem lv7 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 9 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 7 := by
  have e1 : wt 8 * wt 8 = 27225 := rfl
  have e2 : wt 7 * wt 9 = 26400 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv8.level_fun K O h1 A hnn hne hlc

theorem lv8 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 10 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 8 := by
  have e1 : wt 9 * wt 9 = 48400 := rfl
  have e2 : wt 8 * wt 10 = 47190 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv9.level_fun K O h1 A hnn hne hlc

theorem lv9 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 11 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 9 := by
  have e1 : wt 10 * wt 10 = 81796 := rfl
  have e2 : wt 9 * wt 11 = 80080 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv10.level_fun K O h1 A hnn hne hlc

theorem lv10 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 12 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 10 := by
  have e1 : wt 11 * wt 11 = 132496 := rfl
  have e2 : wt 10 * wt 12 = 130130 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv11.level_fun K O h1 A hnn hne hlc

theorem lv11 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 13 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 11 := by
  have e1 : wt 12 * wt 12 = 207025 := rfl
  have e2 : wt 11 * wt 13 = 203840 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv12.level_fun K O h1 A hnn hne hlc

theorem lv12 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 14 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 12 := by
  have e1 : wt 13 * wt 13 = 313600 := rfl
  have e2 : wt 12 * wt 14 = 309400 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv13.level_fun K O h1 A hnn hne hlc

theorem lv13 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 15 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 13 := by
  have e1 : wt 14 * wt 14 = 462400 := rfl
  have e2 : wt 13 * wt 15 = 456960 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv14.level_fun K O h1 A hnn hne hlc

theorem lv14 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 16 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 14 := by
  have e1 : wt 15 * wt 15 = 665856 := rfl
  have e2 : wt 14 * wt 16 = 658920 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv15.level_fun K O h1 A hnn hne hlc

theorem lv15 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 17 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 15 := by
  have e1 : wt 16 * wt 16 = 938961 := rfl
  have e2 : wt 15 * wt 17 = 930240 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv16.level_fun K O h1 A hnn hne hlc

theorem lv16 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 18 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 16 := by
  have e1 : wt 17 * wt 17 = 1299600 := rfl
  have e2 : wt 16 * wt 18 = 1288770 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv17.level_fun K O h1 A hnn hne hlc

theorem lv17 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 19 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 17 := by
  have e1 : wt 18 * wt 18 = 1768900 := rfl
  have e2 : wt 17 * wt 19 = 1755600 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv18.level_fun K O h1 A hnn hne hlc

theorem lv18 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 20 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 18 := by
  have e1 : wt 19 * wt 19 = 2371600 := rfl
  have e2 : wt 18 * wt 20 = 2355430 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv19.level_fun K O h1 A hnn hne hlc

theorem lv19 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 21 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 19 := by
  have e1 : wt 20 * wt 20 = 3136441 := rfl
  have e2 : wt 19 * wt 21 = 3116960 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv20.level_fun K O h1 A hnn hne hlc

theorem lv20 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 22 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 20 := by
  have e1 : wt 21 * wt 21 = 4096576 := rfl
  have e2 : wt 20 * wt 22 = 4073300 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv21.level_fun K O h1 A hnn hne hlc

theorem lv21 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 23 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 21 := by
  have e1 : wt 22 * wt 22 = 5290000 := rfl
  have e2 : wt 21 * wt 23 = 5262400 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv22.level_fun K O h1 A hnn hne hlc

theorem lv22 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 24 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 22 := by
  have e1 : wt 23 * wt 23 = 6760000 := rfl
  have e2 : wt 22 * wt 24 = 6727500 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv23.level_fun K O h1 A hnn hne hlc

theorem lv23 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 25 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 23 := by
  have e1 : wt 24 * wt 24 = 8555625 := rfl
  have e2 : wt 23 * wt 25 = 8517600 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv24.level_fun K O h1 A hnn hne hlc

theorem lv24 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 26 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 24 := by
  have e1 : wt 25 * wt 25 = 10732176 := rfl
  have e2 : wt 24 * wt 26 = 10687950 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv25.level_fun K O h1 A hnn hne hlc

theorem lv25 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 27 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 25 := by
  have e1 : wt 26 * wt 26 = 13351716 := rfl
  have e2 : wt 25 * wt 27 = 13300560 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv26.level_fun K O h1 A hnn hne hlc

theorem lv26 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 28 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 26 := by
  have e1 : wt 27 * wt 27 = 16483600 := rfl
  have e2 : wt 26 * wt 28 = 16424730 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv27.level_fun K O h1 A hnn hne hlc

theorem lv27 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 29 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 27 := by
  have e1 : wt 28 * wt 28 = 20205025 := rfl
  have e2 : wt 27 * wt 29 = 20137600 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv28.level_fun K O h1 A hnn hne hlc

theorem lv28 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 30 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 28 := by
  have e1 : wt 29 * wt 29 = 24601600 := rfl
  have e2 : wt 28 * wt 30 = 24524720 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv29.level_fun K O h1 A hnn hne hlc

theorem lv29 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 31 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 29 := by
  have e1 : wt 30 * wt 30 = 29767936 := rfl
  have e2 : wt 29 * wt 31 = 29680640 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv30.level_fun K O h1 A hnn hne hlc

theorem lv30 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 32 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 30 := by
  have e1 : wt 31 * wt 31 = 35808256 := rfl
  have e2 : wt 30 * wt 32 = 35709520 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv31.level_fun K O h1 A hnn hne hlc

theorem lv31 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 33 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 31 := by
  have e1 : wt 32 * wt 32 = 42837025 := rfl
  have e2 : wt 31 * wt 33 = 42725760 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv32.level_fun K O h1 A hnn hne hlc

theorem lv32 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 34 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 32 := by
  have e1 : wt 33 * wt 33 = 50979600 := rfl
  have e2 : wt 32 * wt 34 = 50854650 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv33.level_fun K O h1 A hnn hne hlc

theorem lv33 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 35 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 33 := by
  have e1 : wt 34 * wt 34 = 60372900 := rfl
  have e2 : wt 33 * wt 35 = 60233040 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv34.level_fun K O h1 A hnn hne hlc

theorem lv34 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 36 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 34 := by
  have e1 : wt 35 * wt 35 = 71166096 := rfl
  have e2 : wt 34 * wt 36 = 71010030 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv35.level_fun K O h1 A hnn hne hlc

theorem lv35 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 37 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 35 := by
  have e1 : wt 36 * wt 36 = 83521321 := rfl
  have e2 : wt 35 * wt 37 = 83347680 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv36.level_fun K O h1 A hnn hne hlc

theorem lv36 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 38 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 36 := by
  have e1 : wt 37 * wt 37 = 97614400 := rfl
  have e2 : wt 36 * wt 38 = 97421740 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv37.level_fun K O h1 A hnn hne hlc

theorem lv37 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 39 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 37 := by
  have e1 : wt 38 * wt 38 = 113635600 := rfl
  have e2 : wt 37 * wt 39 = 113422400 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv38.level_fun K O h1 A hnn hne hlc

theorem lv38 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 40 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 38 := by
  have e1 : wt 39 * wt 39 = 131790400 := rfl
  have e2 : wt 38 * wt 40 = 131555060 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv39.level_fun K O h1 A hnn hne hlc

theorem lv39 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 41 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 39 := by
  have e1 : wt 40 * wt 40 = 152300281 := rfl
  have e2 : wt 39 * wt 41 = 152041120 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv40.level_fun K O h1 A hnn hne hlc

theorem lv40 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 42 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 40 := by
  have e1 : wt 41 * wt 41 = 175403536 := rfl
  have e2 : wt 40 * wt 42 = 175118790 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv41.level_fun K O h1 A hnn hne hlc

theorem lv41 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 43 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 41 := by
  have e1 : wt 42 * wt 42 = 201356100 := rfl
  have e2 : wt 41 * wt 43 = 201043920 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv42.level_fun K O h1 A hnn hne hlc

theorem lv42 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 44 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 42 := by
  have e1 : wt 43 * wt 43 = 230432400 := rfl
  have e2 : wt 42 * wt 44 = 230090850 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv43.level_fun K O h1 A hnn hne hlc

theorem lv43 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 45 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 43 := by
  have e1 : wt 44 * wt 44 = 262926225 := rfl
  have e2 : wt 43 * wt 45 = 262553280 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv44.level_fun K O h1 A hnn hne hlc

theorem lv44 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 46 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 44 := by
  have e1 : wt 45 * wt 45 = 299151616 := rfl
  have e2 : wt 44 * wt 46 = 298745160 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv45.level_fun K O h1 A hnn hne hlc

theorem lv45 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 47 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 45 := by
  have e1 : wt 46 * wt 46 = 339443776 := rfl
  have e2 : wt 45 * wt 47 = 339001600 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv46.level_fun K O h1 A hnn hne hlc

theorem lv46 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 48 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 46 := by
  have e1 : wt 47 * wt 47 = 384160000 := rfl
  have e2 : wt 46 * wt 48 = 383679800 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv47.level_fun K O h1 A hnn hne hlc

theorem lv47 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 49 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 47 := by
  have e1 : wt 48 * wt 48 = 433680625 := rfl
  have e2 : wt 47 * wt 49 = 433160000 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv48.level_fun K O h1 A hnn hne hlc

theorem lv48 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 50 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 48 := by
  have e1 : wt 49 * wt 49 = 488410000 := rfl
  have e2 : wt 48 * wt 50 = 487846450 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv49.level_fun K O h1 A hnn hne hlc

theorem lv49 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i))
    (hne : ∀ i, i ≤ 51 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) : Stmt K O A 49 := by
  have e1 : wt 50 * wt 50 = 548777476 := rfl
  have e2 : wt 49 * wt 51 = 548168400 := rfl
  unfold Stmt
  rw [e1, e2]
  exact G61Lv50.level_fun K O h1 A hnn hne hlc

theorem up1 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 1) : Stmt K O A n := by
  have e : n = 1 := Nat.le_antisymm hn hn0
  subst e
  exact lv1 K O h1 A hnn hne hlc

theorem up2 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 2) : Stmt K O A n := by
  cases Nat.lt_or_ge n 2 with
  | inl h => exact up1 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 2 := Nat.le_antisymm hn h
    subst e
    exact lv2 K O h1 A hnn hne hlc

theorem up3 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 3) : Stmt K O A n := by
  cases Nat.lt_or_ge n 3 with
  | inl h => exact up2 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 3 := Nat.le_antisymm hn h
    subst e
    exact lv3 K O h1 A hnn hne hlc

theorem up4 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 4) : Stmt K O A n := by
  cases Nat.lt_or_ge n 4 with
  | inl h => exact up3 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 4 := Nat.le_antisymm hn h
    subst e
    exact lv4 K O h1 A hnn hne hlc

theorem up5 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 5) : Stmt K O A n := by
  cases Nat.lt_or_ge n 5 with
  | inl h => exact up4 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 5 := Nat.le_antisymm hn h
    subst e
    exact lv5 K O h1 A hnn hne hlc

theorem up6 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 6) : Stmt K O A n := by
  cases Nat.lt_or_ge n 6 with
  | inl h => exact up5 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 6 := Nat.le_antisymm hn h
    subst e
    exact lv6 K O h1 A hnn hne hlc

theorem up7 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 7) : Stmt K O A n := by
  cases Nat.lt_or_ge n 7 with
  | inl h => exact up6 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 7 := Nat.le_antisymm hn h
    subst e
    exact lv7 K O h1 A hnn hne hlc

theorem up8 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 8) : Stmt K O A n := by
  cases Nat.lt_or_ge n 8 with
  | inl h => exact up7 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 8 := Nat.le_antisymm hn h
    subst e
    exact lv8 K O h1 A hnn hne hlc

theorem up9 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 9) : Stmt K O A n := by
  cases Nat.lt_or_ge n 9 with
  | inl h => exact up8 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 9 := Nat.le_antisymm hn h
    subst e
    exact lv9 K O h1 A hnn hne hlc

theorem up10 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 10) : Stmt K O A n := by
  cases Nat.lt_or_ge n 10 with
  | inl h => exact up9 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 10 := Nat.le_antisymm hn h
    subst e
    exact lv10 K O h1 A hnn hne hlc

theorem up11 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 11) : Stmt K O A n := by
  cases Nat.lt_or_ge n 11 with
  | inl h => exact up10 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 11 := Nat.le_antisymm hn h
    subst e
    exact lv11 K O h1 A hnn hne hlc

theorem up12 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 12) : Stmt K O A n := by
  cases Nat.lt_or_ge n 12 with
  | inl h => exact up11 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 12 := Nat.le_antisymm hn h
    subst e
    exact lv12 K O h1 A hnn hne hlc

theorem up13 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 13) : Stmt K O A n := by
  cases Nat.lt_or_ge n 13 with
  | inl h => exact up12 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 13 := Nat.le_antisymm hn h
    subst e
    exact lv13 K O h1 A hnn hne hlc

theorem up14 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 14) : Stmt K O A n := by
  cases Nat.lt_or_ge n 14 with
  | inl h => exact up13 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 14 := Nat.le_antisymm hn h
    subst e
    exact lv14 K O h1 A hnn hne hlc

theorem up15 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 15) : Stmt K O A n := by
  cases Nat.lt_or_ge n 15 with
  | inl h => exact up14 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 15 := Nat.le_antisymm hn h
    subst e
    exact lv15 K O h1 A hnn hne hlc

theorem up16 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 16) : Stmt K O A n := by
  cases Nat.lt_or_ge n 16 with
  | inl h => exact up15 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 16 := Nat.le_antisymm hn h
    subst e
    exact lv16 K O h1 A hnn hne hlc

theorem up17 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 17) : Stmt K O A n := by
  cases Nat.lt_or_ge n 17 with
  | inl h => exact up16 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 17 := Nat.le_antisymm hn h
    subst e
    exact lv17 K O h1 A hnn hne hlc

theorem up18 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 18) : Stmt K O A n := by
  cases Nat.lt_or_ge n 18 with
  | inl h => exact up17 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 18 := Nat.le_antisymm hn h
    subst e
    exact lv18 K O h1 A hnn hne hlc

theorem up19 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 19) : Stmt K O A n := by
  cases Nat.lt_or_ge n 19 with
  | inl h => exact up18 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 19 := Nat.le_antisymm hn h
    subst e
    exact lv19 K O h1 A hnn hne hlc

theorem up20 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 20) : Stmt K O A n := by
  cases Nat.lt_or_ge n 20 with
  | inl h => exact up19 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 20 := Nat.le_antisymm hn h
    subst e
    exact lv20 K O h1 A hnn hne hlc

theorem up21 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 21) : Stmt K O A n := by
  cases Nat.lt_or_ge n 21 with
  | inl h => exact up20 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 21 := Nat.le_antisymm hn h
    subst e
    exact lv21 K O h1 A hnn hne hlc

theorem up22 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 22) : Stmt K O A n := by
  cases Nat.lt_or_ge n 22 with
  | inl h => exact up21 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 22 := Nat.le_antisymm hn h
    subst e
    exact lv22 K O h1 A hnn hne hlc

theorem up23 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 23) : Stmt K O A n := by
  cases Nat.lt_or_ge n 23 with
  | inl h => exact up22 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 23 := Nat.le_antisymm hn h
    subst e
    exact lv23 K O h1 A hnn hne hlc

theorem up24 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 24) : Stmt K O A n := by
  cases Nat.lt_or_ge n 24 with
  | inl h => exact up23 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 24 := Nat.le_antisymm hn h
    subst e
    exact lv24 K O h1 A hnn hne hlc

theorem up25 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 25) : Stmt K O A n := by
  cases Nat.lt_or_ge n 25 with
  | inl h => exact up24 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 25 := Nat.le_antisymm hn h
    subst e
    exact lv25 K O h1 A hnn hne hlc

theorem up26 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 26) : Stmt K O A n := by
  cases Nat.lt_or_ge n 26 with
  | inl h => exact up25 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 26 := Nat.le_antisymm hn h
    subst e
    exact lv26 K O h1 A hnn hne hlc

theorem up27 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 27) : Stmt K O A n := by
  cases Nat.lt_or_ge n 27 with
  | inl h => exact up26 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 27 := Nat.le_antisymm hn h
    subst e
    exact lv27 K O h1 A hnn hne hlc

theorem up28 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 28) : Stmt K O A n := by
  cases Nat.lt_or_ge n 28 with
  | inl h => exact up27 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 28 := Nat.le_antisymm hn h
    subst e
    exact lv28 K O h1 A hnn hne hlc

theorem up29 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 29) : Stmt K O A n := by
  cases Nat.lt_or_ge n 29 with
  | inl h => exact up28 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 29 := Nat.le_antisymm hn h
    subst e
    exact lv29 K O h1 A hnn hne hlc

theorem up30 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 30) : Stmt K O A n := by
  cases Nat.lt_or_ge n 30 with
  | inl h => exact up29 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 30 := Nat.le_antisymm hn h
    subst e
    exact lv30 K O h1 A hnn hne hlc

theorem up31 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 31) : Stmt K O A n := by
  cases Nat.lt_or_ge n 31 with
  | inl h => exact up30 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 31 := Nat.le_antisymm hn h
    subst e
    exact lv31 K O h1 A hnn hne hlc

theorem up32 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 32) : Stmt K O A n := by
  cases Nat.lt_or_ge n 32 with
  | inl h => exact up31 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 32 := Nat.le_antisymm hn h
    subst e
    exact lv32 K O h1 A hnn hne hlc

theorem up33 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 33) : Stmt K O A n := by
  cases Nat.lt_or_ge n 33 with
  | inl h => exact up32 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 33 := Nat.le_antisymm hn h
    subst e
    exact lv33 K O h1 A hnn hne hlc

theorem up34 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 34) : Stmt K O A n := by
  cases Nat.lt_or_ge n 34 with
  | inl h => exact up33 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 34 := Nat.le_antisymm hn h
    subst e
    exact lv34 K O h1 A hnn hne hlc

theorem up35 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 35) : Stmt K O A n := by
  cases Nat.lt_or_ge n 35 with
  | inl h => exact up34 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 35 := Nat.le_antisymm hn h
    subst e
    exact lv35 K O h1 A hnn hne hlc

theorem up36 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 36) : Stmt K O A n := by
  cases Nat.lt_or_ge n 36 with
  | inl h => exact up35 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 36 := Nat.le_antisymm hn h
    subst e
    exact lv36 K O h1 A hnn hne hlc

theorem up37 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 37) : Stmt K O A n := by
  cases Nat.lt_or_ge n 37 with
  | inl h => exact up36 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 37 := Nat.le_antisymm hn h
    subst e
    exact lv37 K O h1 A hnn hne hlc

theorem up38 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 38) : Stmt K O A n := by
  cases Nat.lt_or_ge n 38 with
  | inl h => exact up37 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 38 := Nat.le_antisymm hn h
    subst e
    exact lv38 K O h1 A hnn hne hlc

theorem up39 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 39) : Stmt K O A n := by
  cases Nat.lt_or_ge n 39 with
  | inl h => exact up38 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 39 := Nat.le_antisymm hn h
    subst e
    exact lv39 K O h1 A hnn hne hlc

theorem up40 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 40) : Stmt K O A n := by
  cases Nat.lt_or_ge n 40 with
  | inl h => exact up39 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 40 := Nat.le_antisymm hn h
    subst e
    exact lv40 K O h1 A hnn hne hlc

theorem up41 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 41) : Stmt K O A n := by
  cases Nat.lt_or_ge n 41 with
  | inl h => exact up40 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 41 := Nat.le_antisymm hn h
    subst e
    exact lv41 K O h1 A hnn hne hlc

theorem up42 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 42) : Stmt K O A n := by
  cases Nat.lt_or_ge n 42 with
  | inl h => exact up41 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 42 := Nat.le_antisymm hn h
    subst e
    exact lv42 K O h1 A hnn hne hlc

theorem up43 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 43) : Stmt K O A n := by
  cases Nat.lt_or_ge n 43 with
  | inl h => exact up42 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 43 := Nat.le_antisymm hn h
    subst e
    exact lv43 K O h1 A hnn hne hlc

theorem up44 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 44) : Stmt K O A n := by
  cases Nat.lt_or_ge n 44 with
  | inl h => exact up43 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 44 := Nat.le_antisymm hn h
    subst e
    exact lv44 K O h1 A hnn hne hlc

theorem up45 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 45) : Stmt K O A n := by
  cases Nat.lt_or_ge n 45 with
  | inl h => exact up44 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 45 := Nat.le_antisymm hn h
    subst e
    exact lv45 K O h1 A hnn hne hlc

theorem up46 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 46) : Stmt K O A n := by
  cases Nat.lt_or_ge n 46 with
  | inl h => exact up45 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 46 := Nat.le_antisymm hn h
    subst e
    exact lv46 K O h1 A hnn hne hlc

theorem up47 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 47) : Stmt K O A n := by
  cases Nat.lt_or_ge n 47 with
  | inl h => exact up46 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 47 := Nat.le_antisymm hn h
    subst e
    exact lv47 K O h1 A hnn hne hlc

theorem up48 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 48) : Stmt K O A n := by
  cases Nat.lt_or_ge n 48 with
  | inl h => exact up47 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 48 := Nat.le_antisymm hn h
    subst e
    exact lv48 K O h1 A hnn hne hlc

theorem up49 (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 49) : Stmt K O A n := by
  cases Nat.lt_or_ge n 49 with
  | inl h => exact up48 K O h1 A hnn n hne hlc hn0 (Nat.le_of_lt_succ h)
  | inr h =>
    have e : n = 49 := Nat.le_antisymm hn h
    subst e
    exact lv49 K O h1 A hnn hne hlc

/-- **G61a for 1 ≤ n ≤ 49**: W_{n+1}² S_n S_{n+2} ≤ W_n W_{n+2} S_{n+1}². -/
theorem upto (h1 : O.le K.zero K.one) (A : Nat → R) (hnn : ∀ i, O.le K.zero (A i)) (n : Nat)
    (hne : ∀ i, i ≤ n + 2 → A i ≠ K.zero)
    (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (hn0 : 1 ≤ n) (hn : n ≤ 49) : Stmt K O A n :=
  up49 K O h1 A hnn n hne hlc hn0 hn

end G61Upto

#print axioms G61Upto.lv1
#print axioms G61Upto.lv2
#print axioms G61Upto.lv3
#print axioms G61Upto.lv4
#print axioms G61Upto.lv5
#print axioms G61Upto.lv6
#print axioms G61Upto.lv7
#print axioms G61Upto.lv8
#print axioms G61Upto.lv9
#print axioms G61Upto.lv10
#print axioms G61Upto.lv11
#print axioms G61Upto.lv12
#print axioms G61Upto.lv13
#print axioms G61Upto.lv14
#print axioms G61Upto.lv15
#print axioms G61Upto.lv16
#print axioms G61Upto.lv17
#print axioms G61Upto.lv18
#print axioms G61Upto.lv19
#print axioms G61Upto.lv20
#print axioms G61Upto.lv21
#print axioms G61Upto.lv22
#print axioms G61Upto.lv23
#print axioms G61Upto.lv24
#print axioms G61Upto.lv25
#print axioms G61Upto.lv26
#print axioms G61Upto.lv27
#print axioms G61Upto.lv28
#print axioms G61Upto.lv29
#print axioms G61Upto.lv30
#print axioms G61Upto.lv31
#print axioms G61Upto.lv32
#print axioms G61Upto.lv33
#print axioms G61Upto.lv34
#print axioms G61Upto.lv35
#print axioms G61Upto.lv36
#print axioms G61Upto.lv37
#print axioms G61Upto.lv38
#print axioms G61Upto.lv39
#print axioms G61Upto.lv40
#print axioms G61Upto.lv41
#print axioms G61Upto.lv42
#print axioms G61Upto.lv43
#print axioms G61Upto.lv44
#print axioms G61Upto.lv45
#print axioms G61Upto.lv46
#print axioms G61Upto.lv47
#print axioms G61Upto.lv48
#print axioms G61Upto.lv49
#print axioms G61Upto.up1
#print axioms G61Upto.up2
#print axioms G61Upto.up3
#print axioms G61Upto.up4
#print axioms G61Upto.up5
#print axioms G61Upto.up6
#print axioms G61Upto.up7
#print axioms G61Upto.up8
#print axioms G61Upto.up9
#print axioms G61Upto.up10
#print axioms G61Upto.up11
#print axioms G61Upto.up12
#print axioms G61Upto.up13
#print axioms G61Upto.up14
#print axioms G61Upto.up15
#print axioms G61Upto.up16
#print axioms G61Upto.up17
#print axioms G61Upto.up18
#print axioms G61Upto.up19
#print axioms G61Upto.up20
#print axioms G61Upto.up21
#print axioms G61Upto.up22
#print axioms G61Upto.up23
#print axioms G61Upto.up24
#print axioms G61Upto.up25
#print axioms G61Upto.up26
#print axioms G61Upto.up27
#print axioms G61Upto.up28
#print axioms G61Upto.up29
#print axioms G61Upto.up30
#print axioms G61Upto.up31
#print axioms G61Upto.up32
#print axioms G61Upto.up33
#print axioms G61Upto.up34
#print axioms G61Upto.up35
#print axioms G61Upto.up36
#print axioms G61Upto.up37
#print axioms G61Upto.up38
#print axioms G61Upto.up39
#print axioms G61Upto.up40
#print axioms G61Upto.up41
#print axioms G61Upto.up42
#print axioms G61Upto.up43
#print axioms G61Upto.up44
#print axioms G61Upto.up45
#print axioms G61Upto.up46
#print axioms G61Upto.up47
#print axioms G61Upto.up48
#print axioms G61Upto.up49
#print axioms G61Upto.upto
