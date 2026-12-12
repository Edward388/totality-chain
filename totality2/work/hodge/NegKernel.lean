/-
  hodge/NegKernel.lean — T41 (goal G529e1b): the kernel corollary of hodge/NegCyc. Let q = m + 1, a (k + q) = −a k and
  A[i][j] = a (i + j). If a single row u satisfies S u 0 = d ≠ 0 and S u j = 0 for 0 < j < q (one row identity of
  q² arithmetic), then A g = 0 (rows i < q, columns j < q) forces g j = 0 for every j < q (neg_kernel): the rows
  sh^k u of the certificate give B·A = ±d times a signed reversal (NegCyc.shN_S, NegCyc.S_period).
  Lean 4 core plus hodge/NegCyc, hand proofs, no axioms.
-/
import hodge.NegCyc

namespace NegKernel
open LibInt NegCyc

theorem isum_zero (g : Nat → Int) : ∀ n, isum (fun j => 0 * g j) n = 0
  | 0 => rfl
  | n + 1 => by
    show isum (fun j => 0 * g j) n + 0 * g n = 0
    rw [isum_zero g n]
    lib_int

theorem isum_add (f g : Nat → Int) : ∀ n, isum (fun j => f j + g j) n = isum f n + isum g n
  | 0 => rfl
  | n + 1 => by
    show isum (fun j => f j + g j) n + (f n + g n) = (isum f n + f n) + (isum g n + g n)
    rw [isum_add f g n]
    lib_int

theorem isum_mul_left (c : Int) (f : Nat → Int) : ∀ n, isum (fun j => c * f j) n = c * isum f n
  | 0 => by
    show (0 : Int) = c * 0
    lib_int
  | n + 1 => by
    show isum (fun j => c * f j) n + c * f n = c * (isum f n + f n)
    rw [isum_mul_left c f n]
    lib_int

theorem isum_congr_lt (f g : Nat → Int) : ∀ n, (∀ i, i < n → f i = g i) → isum f n = isum g n
  | 0, _ => rfl
  | n + 1, h => by
    show isum f n + f n = isum g n + g n
    rw [isum_congr_lt f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- Σ_i c i · Σ_j M i j · g j = Σ_j (Σ_i c i · M i j) · g j. -/
theorem isum_swap (c : Nat → Int) (M : Nat → Nat → Int) (g : Nat → Int) (n : Nat) : ∀ n',
    isum (fun i => c i * isum (fun j => M i j * g j) n) n' = isum (fun j => isum (fun i => c i * M i j) n' * g j) n
  | 0 => (isum_zero g n).symm
  | n' + 1 => by
    show isum (fun i => c i * isum (fun j => M i j * g j) n) n' + c n' * isum (fun j => M n' j * g j) n
      = isum (fun j => (isum (fun i => c i * M i j) n' + c n' * M n' j) * g j) n
    rw [isum_swap c M g n n', ← isum_mul_left]
    rw [← isum_add]
    exact isum_congr _ _ (fun j => by lib_int) n

/-- one nonzero term. -/
theorem isum_single (f : Nat → Int) (r : Nat) : ∀ n, r < n → (∀ j, j < n → j ≠ r → f j = 0) → isum f n = f r
  | 0, h, _ => absurd h (Nat.not_lt_zero r)
  | n + 1, h, hz => by
    show isum f n + f n = f r
    cases Nat.lt_or_ge r n with
    | inl hr =>
      rw [isum_single f r n hr (fun j hj hjr => hz j (Nat.lt_succ_of_lt hj) hjr),
        hz n (Nat.lt_succ_self n) (fun e => absurd hr (by rw [e]; exact Nat.lt_irrefl r))]
      lib_int
    | inr hr =>
      have e : r = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hr
      have z : isum f n = 0 :=
        (isum_congr_lt f (fun _ => 0 * 1) n (fun j hj =>
          (hz j (Nat.lt_succ_of_lt hj) (fun ej => Nat.lt_irrefl j (by
            have h2 := hj
            rw [← e, ← ej] at h2
            exact h2))).trans (by lib_int))).trans (isum_zero (fun _ => 1) n)
      rw [z, e]
      lib_int

/-- a ≤ b gives b = a + k (hand proof). -/
theorem le_ex {a : Nat} {b : Nat} (h : a ≤ b) : ∃ k, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    cases ih with
    | intro k e => exact ⟨k + 1, by rw [e]; rfl⟩

/-- (x + t) + k = t + (x + k). -/
theorem idx3 (x t k : Nat) : x + t + k = t + (x + k) :=
  (Nat.add_assoc x t k).trans ((congrArg (fun y => x + y) (Nat.add_comm t k)).trans
    ((Nat.add_assoc x k t).symm.trans (Nat.add_comm (x + k) t)))

theorem mul_cancel (d x : Int) (hd : d ≠ 0) (h : d * x = 0) : x = 0 :=
  match int_noZD d x h with
  | Or.inl e => absurd e hd
  | Or.inr e => e

/-- The combined row sum for the k-th shifted certificate row. -/
theorem row_sum (m : Nat) (a : Nat → Int) (ha : ∀ k, a (k + (m + 1)) = -(a k)) (u g : Nat → Int)
    (hrow : ∀ i, i < m + 1 → isum (fun j => a (i + j) * g j) (m + 1) = 0) (k : Nat) :
    isum (fun j => S (m + 1) a u (j + k) * g j) (m + 1) = 0 := by
  have h1 : isum (fun i => shN m u k i * isum (fun j => a (i + j) * g j) (m + 1)) (m + 1) = 0 :=
    (isum_congr_lt _ (fun _ => 0 * 1) (m + 1) (fun i hi => by
      show shN m u k i * isum (fun j => a (i + j) * g j) (m + 1) = 0 * 1
      rw [hrow i hi]
      lib_int)).trans (isum_zero (fun _ => 1) _)
  have sw := isum_swap (shN m u k) (fun i j => a (i + j)) g (m + 1) (m + 1)
  calc isum (fun j => S (m + 1) a u (j + k) * g j) (m + 1)
      = isum (fun j => S (m + 1) a (shN m u k) j * g j) (m + 1) :=
        isum_congr _ _ (fun j => congrArg (fun x => x * g j) (shN_S m a ha u k j).symm) (m + 1)
    _ = isum (fun i => shN m u k i * isum (fun j => a (i + j) * g j) (m + 1)) (m + 1) := sw.symm
    _ = 0 := h1

/-- **Kernel**: one certificate row u with S u 0 = d ≠ 0, S u j = 0 (0 < j < q) gives A g = 0 ⇒ g = 0 on j < q. -/
theorem neg_kernel (m : Nat) (a : Nat → Int) (ha : ∀ k, a (k + (m + 1)) = -(a k)) (u g : Nat → Int) (d : Int)
    (hd : d ≠ 0) (hu0 : S (m + 1) a u 0 = d) (hu : ∀ j, 0 < j → j < m + 1 → S (m + 1) a u j = 0)
    (hrow : ∀ i, i < m + 1 → isum (fun j => a (i + j) * g j) (m + 1) = 0) :
    ∀ r, r < m + 1 → g r = 0 := by
  intro r hr
  cases r with
  | zero =>
    have h0 := row_sum m a ha u g hrow 0
    rw [isum_single (fun j => S (m + 1) a u (j + 0) * g j) 0 (m + 1) hr (fun j hj hj0 => by
      cases j with
      | zero => exact absurd rfl hj0
      | succ j' =>
        show S (m + 1) a u (j' + 1) * g (j' + 1) = 0
        rw [hu (j' + 1) (Nat.succ_pos j') hj]
        lib_int)] at h0
    have h0' : S (m + 1) a u 0 * g 0 = 0 := h0
    rw [hu0] at h0'
    exact mul_cancel d _ hd h0'
  | succ r' =>
    have ⟨k, hk0⟩ := le_ex (Nat.le_of_lt hr)
    have hk : r' + 1 + k = m + 1 := hk0.symm
    have hk1 : 0 < k := by
      cases k with
      | zero => exact absurd hr (by rw [← hk]; exact Nat.lt_irrefl _)
      | succ k' => exact Nat.succ_pos k'
    have h0 := row_sum m a ha u g hrow k
    have hval : ∀ j, j < m + 1 → j ≠ r' + 1 → (fun j => S (m + 1) a u (j + k) * g j) j = 0 := by
      intro j hj hjr
      show S (m + 1) a u (j + k) * g j = 0
      cases Nat.lt_or_ge j (r' + 1) with
      | inl hlt =>
        have hpos : 0 < j + k := Nat.lt_of_lt_of_le hk1 (Nat.le_add_left k j)
        have hlt2 : j + k < m + 1 := by rw [← hk]; exact Nat.add_lt_add_right hlt k
        rw [hu (j + k) hpos hlt2]
        lib_int
      | inr hge =>
        have ⟨t, ht⟩ := le_ex hge
        have e : j + k = t + (m + 1) := by
          rw [ht, ← hk]
          exact idx3 (r' + 1) t k
        have ht0 : 0 < t := by
          cases t with
          | zero => exact absurd (ht.trans (Nat.add_zero _)) hjr
          | succ t' => exact Nat.succ_pos t'
        have htq : t < m + 1 := Nat.lt_of_le_of_lt (by rw [ht]; exact Nat.le_add_left t (r' + 1)) hj
        rw [e, S_period m a ha u t, hu t ht0 htq]
        lib_int
    rw [isum_single (fun j => S (m + 1) a u (j + k) * g j) (r' + 1) (m + 1) hr hval] at h0
    have h0' : S (m + 1) a u (r' + 1 + k) * g (r' + 1) = 0 := h0
    have e2 : r' + 1 + k = 0 + (m + 1) := hk.trans (Nat.zero_add _).symm
    rw [e2, S_period m a ha u 0, hu0] at h0'
    have hnd : -d ≠ 0 := fun e => hd (by
      have dd : d = -(-d) := by lib_int
      rw [dd, e]
      rfl)
    exact mul_cancel (-d) _ hnd h0'

end NegKernel

#print axioms NegKernel.isum_zero
#print axioms NegKernel.isum_add
#print axioms NegKernel.isum_mul_left
#print axioms NegKernel.isum_congr_lt
#print axioms NegKernel.isum_swap
#print axioms NegKernel.isum_single
#print axioms NegKernel.le_ex
#print axioms NegKernel.idx3
#print axioms NegKernel.mul_cancel
#print axioms NegKernel.row_sum
#print axioms NegKernel.neg_kernel
