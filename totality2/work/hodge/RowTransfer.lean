/-
  hodge/RowTransfer.lean — T41 (goal G529e2 c): the Maillet rows in negacyclic form. Write h = m + 1, F_p(y) = 2⟨y⟩ − p,
  and let τ : [0, h) → [0, h) hit every index once (τ j + 1 = σ_j = min(g^j mod p, p − g^j mod p) for a primitive root g),
  e j = ±1 and b j = F_p(g^j). With the negacyclic extension perA b (perA b (k + h) = −perA b k, per_neg) and the
  finite table
    F_p((τ i + 1)(τ j + 1)) = e i · e j · a(i + j)      (i, j < h; a the extension, aT its closed form for k < 2h),
  the row of t = τ i + 1 becomes
    row_transfer   Σ_{x<h} F_p(t(x + 1)) G x = e i · Σ_{j<h} a(i + j) · (e j · G(τ j)),
  and with one certificate row u (NegKernel.neg_kernel)
    rows_zero      all h rows vanish ⇒ G x = 0 for every x < h.
  Lean 4 core plus hodge/ReindexSum and lib/ModN, hand proofs, no axioms.
-/
import hodge.ReindexSum
import lib.ModN

namespace RowTransfer
open LibInt NegCyc NegKernel ReindexSum

/-- parity. -/
def odd : Nat → Bool
  | 0 => false
  | n + 1 => !(odd n)

/-- negacyclic extension of b from [0, q): perA b (r + q·d) = (−1)^d b r. -/
def perA (q : Nat) (b : Nat → Int) (k : Nat) : Int :=
  cond (odd (LibMod.dv q k)) (-(b (LibMod.md q k))) (b (LibMod.md q k))

/-- closed form on [0, 2q). -/
def aT (q : Nat) (b : Nat → Int) (k : Nat) : Int := cond (Nat.blt k q) (b k) (-(b (k - q)))

/-- F_p(y) = 2⟨y⟩ − p. -/
def F (p y : Nat) : Int := 2 * ((y % p : Nat) : Int) - (p : Int)

theorem per_neg (m : Nat) (b : Nat → Int) (k : Nat) :
    perA (m + 1) b (k + (m + 1)) = -(perA (m + 1) b k) := by
  have hs : k = (m + 1) * LibMod.dv (m + 1) k + LibMod.md (m + 1) k := LibMod.spec (m + 1) k
  have he : k + (m + 1) = (m + 1) * (LibMod.dv (m + 1) k + 1) + LibMod.md (m + 1) k := by
    have h1 : k + (m + 1) = ((m + 1) * LibMod.dv (m + 1) k + LibMod.md (m + 1) k) + (m + 1) :=
      congrArg (fun z => z + (m + 1)) hs
    rw [h1]
    generalize LibMod.dv (m + 1) k = D
    generalize LibMod.md (m + 1) k = r
    lib_nat
  have hu := LibMod.md_unique (LibMod.md_lt (Nat.succ_pos m) k) he
  unfold perA
  rw [hu.1, hu.2]
  show cond (!(odd (LibMod.dv (m + 1) k))) (-(b (LibMod.md (m + 1) k))) (b (LibMod.md (m + 1) k))
    = -(cond (odd (LibMod.dv (m + 1) k)) (-(b (LibMod.md (m + 1) k))) (b (LibMod.md (m + 1) k)))
  generalize odd (LibMod.dv (m + 1) k) = s
  generalize b (LibMod.md (m + 1) k) = z
  cases s with
  | true => show z = -(-z); lib_int
  | false => rfl

theorem perA_lt (q : Nat) (b : Nat → Int) (k : Nat) (hk : k < q) : perA q b k = b k := by
  have hu := LibMod.md_unique hk (show k = q * 0 + k by lib_nat)
  unfold perA
  rw [hu.1, hu.2]
  rfl

theorem ble_false : ∀ a b : Nat, Nat.ble a b = false → b < a
  | 0, 0, h => Bool.noConfusion h
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_false a b h)

theorem add_sub_of_le' : ∀ x m : Nat, x ≤ m → x + (m - x) = m
  | 0, m, _ => by rw [Nat.zero_add]; rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x + 1, m + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_add, add_sub_of_le' x m (Nat.le_of_succ_le_succ h)]

theorem add_lt_add' (a b c d : Nat) (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Nat.lt_trans (Nat.add_lt_add_right h1 c) (Nat.add_lt_add_left h2 b)

/-- On [0, 2q) the extension is the closed form aT. -/
theorem perA_aT (m : Nat) (b : Nat → Int) (k : Nat) (hk : k < (m + 1) + (m + 1)) :
    perA (m + 1) b k = aT (m + 1) b k := by
  unfold aT
  cases e : Nat.blt k (m + 1) with
  | true =>
    have hlt : k + 1 ≤ m + 1 := Nat.le_of_ble_eq_true (show Nat.ble (k + 1) (m + 1) = true from e)
    exact perA_lt (m + 1) b k hlt
  | false =>
    have hle : m + 1 ≤ k := Nat.le_of_lt_succ (ble_false (k + 1) (m + 1) (show Nat.ble (k + 1) (m + 1) = false from e))
    have hk' : k = (k - (m + 1)) + (m + 1) := (add_sub_of_le' (m + 1) k hle).symm.trans (Nat.add_comm _ _)
    have hj : k - (m + 1) < m + 1 :=
      Nat.lt_of_add_lt_add_left (show (m + 1) + (k - (m + 1)) < (m + 1) + (m + 1) by
        rw [add_sub_of_le' _ _ hle]; exact hk)
    show perA (m + 1) b k = -(b (k - (m + 1)))
    calc perA (m + 1) b k = perA (m + 1) b ((k - (m + 1)) + (m + 1)) := congrArg (perA (m + 1) b) hk'
      _ = -(perA (m + 1) b (k - (m + 1))) := per_neg m b _
      _ = -(b (k - (m + 1))) := by rw [perA_lt (m + 1) b _ hj]

/-- a nonzero count gives a preimage. -/
theorem exists_of_ne (τ : Nat → Nat) (x : Nat) : ∀ n, isum (fun j => 1 * ind τ x j) n ≠ 0 → ∃ j, j < n ∧ τ j = x
  | 0, h => (h rfl).elim
  | n + 1, h => by
    cases e : Nat.beq (τ n) x with
    | true => exact ⟨n, Nat.lt_succ_self n, beq_true _ _ e⟩
    | false =>
      have h' : isum (fun j => 1 * ind τ x j) n ≠ 0 := fun hz => h (by
        show isum (fun j => 1 * ind τ x j) n + 1 * ind τ x n = 0
        rw [hz]
        unfold ind
        rw [e]
        rfl)
      have ⟨j, hj, hjx⟩ := exists_of_ne τ x n h'
      exact ⟨j, Nat.lt_succ_of_lt hj, hjx⟩

theorem cancel_unit (c X : Int) (hc : c * c = 1) (h : c * X = 0) : X = 0 := by
  have e1 : X = (c * c) * X := by rw [hc]; lib_int
  have e2 : (c * c) * X = c * (c * X) := by lib_int
  rw [e1, e2, h]
  lib_int

theorem one_ne_zero' : (1 : Int) ≠ 0 := fun e => Nat.noConfusion (Int.ofNat.inj e)

/-- **Row transfer**: the row of t = τ i + 1 in negacyclic form. -/
theorem row_transfer (p m : Nat) (τ : Nat → Nat) (e b G : Nat → Int) (i : Nat) (hi : i < m + 1)
    (hrange : ∀ j, j < m + 1 → τ j < m + 1)
    (hcnt : ∀ x, x < m + 1 → isum (fun j => 1 * ind τ x j) (m + 1) = 1)
    (hF : ∀ i j, i < m + 1 → j < m + 1 → F p ((τ i + 1) * (τ j + 1)) = e i * e j * aT (m + 1) b (i + j)) :
    isum (fun x => F p ((τ i + 1) * (x + 1)) * G x) (m + 1)
      = e i * isum (fun j => perA (m + 1) b (i + j) * (e j * G (τ j))) (m + 1) := by
  rw [reindex_sum (m + 1) τ (fun x => F p ((τ i + 1) * (x + 1)) * G x) hrange hcnt, ← isum_mul_left]
  exact isum_congr_lt _ _ (m + 1) (fun j hj => by
    show F p ((τ i + 1) * (τ j + 1)) * G (τ j) = e i * (perA (m + 1) b (i + j) * (e j * G (τ j)))
    rw [hF i j hi hj, perA_aT m b (i + j) (add_lt_add' _ _ _ _ hi hj)]
    generalize e i = A
    generalize e j = B
    generalize aT (m + 1) b (i + j) = C
    generalize G (τ j) = D
    lib_int)

/-- **All rows vanish ⇒ G = 0**, from one negacyclic certificate row u (checked against aT). -/
theorem rows_zero (p m : Nat) (τ : Nat → Nat) (e b G u : Nat → Int) (d : Int) (hd : d ≠ 0)
    (hrange : ∀ j, j < m + 1 → τ j < m + 1)
    (hcnt : ∀ x, x < m + 1 → isum (fun j => 1 * ind τ x j) (m + 1) = 1)
    (hF : ∀ i j, i < m + 1 → j < m + 1 → F p ((τ i + 1) * (τ j + 1)) = e i * e j * aT (m + 1) b (i + j))
    (he : ∀ i, i < m + 1 → e i * e i = 1)
    (hu0 : S (m + 1) (aT (m + 1) b) u 0 = d)
    (hu : ∀ j, 0 < j → j < m + 1 → S (m + 1) (aT (m + 1) b) u j = 0)
    (hrow : ∀ i, i < m + 1 → isum (fun x => F p ((τ i + 1) * (x + 1)) * G x) (m + 1) = 0) :
    ∀ x, x < m + 1 → G x = 0 := by
  have hSeq : ∀ j, j < m + 1 → S (m + 1) (perA (m + 1) b) u j = S (m + 1) (aT (m + 1) b) u j := fun j hj =>
    isum_congr_lt _ _ (m + 1) (fun i hi => by
      show u i * perA (m + 1) b (i + j) = u i * aT (m + 1) b (i + j)
      rw [perA_aT m b (i + j) (add_lt_add' _ _ _ _ hi hj)])
  have hk := neg_kernel m (perA (m + 1) b) (per_neg m b) u (fun j => e j * G (τ j)) d hd
    ((hSeq 0 (Nat.succ_pos m)).trans hu0)
    (fun j hj0 hj => (hSeq j hj).trans (hu j hj0 hj))
    (fun i hi => cancel_unit (e i) _ (he i hi)
      ((row_transfer p m τ e b G i hi hrange hcnt hF).symm.trans (hrow i hi)))
  intro x hx
  have hne : isum (fun j => 1 * ind τ x j) (m + 1) ≠ 0 := by rw [hcnt x hx]; exact one_ne_zero'
  have ⟨j, hj, hjx⟩ := exists_of_ne τ x (m + 1) hne
  rw [← hjx]
  exact cancel_unit (e j) (G (τ j)) (he j hj) (hk j hj)

end RowTransfer

#print axioms RowTransfer.per_neg
#print axioms RowTransfer.perA_lt
#print axioms RowTransfer.ble_false
#print axioms RowTransfer.add_sub_of_le'
#print axioms RowTransfer.add_lt_add'
#print axioms RowTransfer.perA_aT
#print axioms RowTransfer.exists_of_ne
#print axioms RowTransfer.cancel_unit
#print axioms RowTransfer.one_ne_zero'
#print axioms RowTransfer.row_transfer
#print axioms RowTransfer.rows_zero
