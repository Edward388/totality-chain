/-
  hodge/NegCyc.lean — T41 (goal G529e1): negacyclic sums. For a : Nat → Int with a (k + q) = −a k (q = m + 1) put
    S u j = Σ_{i<q} u i · a (i + j)          (the j-th entry of the row vector u times the matrix A[i][j] = a (i + j)),
  and the negacyclic shift sh u = (−u m, u 0, …, u (m − 1)). Then
    shift_S    S (sh u) j = S u (j + 1)
    shN_S      S (sh^k u) j = S u (j + k)
    S_period   S u (j + q) = −S u j,
  so the rows sh^k u of a certificate with S u j = d·[j = 0] (j < q) multiply A to ±d times a signed reversal: one row
  identity (q² arithmetic) instead of the full B·A = d·I (q³). Lean 4 core plus lib/IntRing, hand proofs, no axioms.
-/
import lib.IntRing

namespace NegCyc
open LibInt

/-- Σ_{i<n} f i. -/
def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => isum f n + f n

theorem isum_congr (f g : Nat → Int) (h : ∀ i, f i = g i) : ∀ n, isum f n = isum g n
  | 0 => rfl
  | n + 1 => by
    show isum f n + f n = isum g n + g n
    rw [isum_congr f g h n, h n]

theorem isum_shift (f : Nat → Int) : ∀ m, isum f (m + 1) = f 0 + isum (fun i => f (i + 1)) m
  | 0 => by
    show 0 + f 0 = f 0 + 0
    lib_int
  | m + 1 => by
    show isum f (m + 1) + f (m + 1) = f 0 + (isum (fun i => f (i + 1)) m + f (m + 1))
    rw [isum_shift f m]
    lib_int

theorem isum_neg (f : Nat → Int) : ∀ n, isum (fun i => -(f i)) n = -(isum f n)
  | 0 => rfl
  | n + 1 => by
    show isum (fun i => -(f i)) n + -(f n) = -(isum f n + f n)
    rw [isum_neg f n]
    lib_int

/-- S u j = Σ_{i<q} u i · a (i + j). -/
def S (q : Nat) (a u : Nat → Int) (j : Nat) : Int := isum (fun i => u i * a (i + j)) q

/-- negacyclic shift for q = m + 1: (sh u) 0 = −u m, (sh u) (i + 1) = u i. -/
def sh (m : Nat) (u : Nat → Int) : Nat → Int
  | 0 => -(u m)
  | i + 1 => u i

/-- k-fold shift. -/
def shN (m : Nat) (u : Nat → Int) : Nat → Nat → Int
  | 0 => u
  | k + 1 => sh m (shN m u k)

theorem idx1 (i j : Nat) : i + 1 + j = i + (j + 1) :=
  (Nat.succ_add i j).trans (Nat.add_succ i j).symm

theorem idx2 (m j : Nat) : m + (j + 1) = j + (m + 1) :=
  (Nat.add_succ m j).trans ((congrArg Nat.succ (Nat.add_comm m j)).trans (Nat.add_succ j m).symm)

/-- **Shift equivariance**: S (sh u) j = S u (j + 1). -/
theorem shift_S (m : Nat) (a : Nat → Int) (ha : ∀ k, a (k + (m + 1)) = -(a k)) (u : Nat → Int) (j : Nat) :
    S (m + 1) a (sh m u) j = S (m + 1) a u (j + 1) := by
  show isum (fun i => sh m u i * a (i + j)) (m + 1) = isum (fun i => u i * a (i + (j + 1))) m + u m * a (m + (j + 1))
  rw [isum_shift]
  have e1 : isum (fun i => sh m u (i + 1) * a (i + 1 + j)) m = isum (fun i => u i * a (i + (j + 1))) m :=
    isum_congr _ _ (fun i => congrArg (fun x => u i * a x) (idx1 i j)) m
  have e2 : a (m + (j + 1)) = -(a j) := (congrArg a (idx2 m j)).trans (ha j)
  have e3 : a (0 + j) = a j := congrArg a (Nat.zero_add j)
  show -(u m) * a (0 + j) + isum (fun i => sh m u (i + 1) * a (i + 1 + j)) m = _
  rw [e1, e2, e3]
  lib_int

/-- **Iterated shift**: S (sh^k u) j = S u (j + k). -/
theorem shN_S (m : Nat) (a : Nat → Int) (ha : ∀ k, a (k + (m + 1)) = -(a k)) (u : Nat → Int) :
    ∀ k j, S (m + 1) a (shN m u k) j = S (m + 1) a u (j + k)
  | 0, _ => rfl
  | k + 1, j => by
    show S (m + 1) a (sh m (shN m u k)) j = S (m + 1) a u (j + (k + 1))
    rw [shift_S m a ha (shN m u k) j, shN_S m a ha u k (j + 1)]
    exact congrArg (S (m + 1) a u) (idx1 j k)

/-- **Antiperiod**: S u (j + q) = −S u j. -/
theorem S_period (m : Nat) (a : Nat → Int) (ha : ∀ k, a (k + (m + 1)) = -(a k)) (u : Nat → Int) (j : Nat) :
    S (m + 1) a u (j + (m + 1)) = -(S (m + 1) a u j) := by
  show isum (fun i => u i * a (i + (j + (m + 1)))) (m + 1) = -(isum (fun i => u i * a (i + j)) (m + 1))
  rw [← isum_neg]
  exact isum_congr _ _ (fun i => by
    show u i * a (i + (j + (m + 1))) = -(u i * a (i + j))
    rw [(Nat.add_assoc i j (m + 1)).symm, ha (i + j)]
    lib_int) (m + 1)

end NegCyc

#print axioms NegCyc.isum_congr
#print axioms NegCyc.isum_shift
#print axioms NegCyc.isum_neg
#print axioms NegCyc.idx1
#print axioms NegCyc.idx2
#print axioms NegCyc.shift_S
#print axioms NegCyc.shN_S
#print axioms NegCyc.S_period
