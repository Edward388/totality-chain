/-
  hodge/MailletNeg.lean — T41 (goal G529e2 d): the Maillet bridge (MailletBridge.pairs_of_bal) with the negacyclic
  certificate of hodge/RowTransfer in place of B·A = d·I. For p and h = m + 1, a list c with entries in (0, p) that is
  balanced for 1 ≤ t ≤ h has #x = #(p − x) for 1 ≤ x ≤ h, given
    the log tables τ, e, b with the h² table check of RowTransfer.rows_zero,
    one certificate row u (h² arithmetic),
    hΔ: the row of t against the indicator of y is F_p(t y) (1 ≤ t ≤ h, 0 < y < p).
    row_cnt           Σ_{x<h} F_p(t(x + 1)) (#(x + 1) − #(p − x − 1)) = Σ_{y∈c} F_p(t y)
    all_rng_of        a pointwise check gives the Boolean (rng s k).all
    pairs_of_bal_neg  the bridge.
  Lean 4 core plus hodge/RowTransfer and hodge/MailletBridge, hand proofs, no axioms.
-/
import hodge.RowTransfer
import hodge.MailletBridge

namespace MailletNeg
open LibInt NegCyc NegKernel

/-- G(x) = #(x + 1) − #(p − (x + 1)). -/
def Gf (p : Nat) (c : List Nat) (x : Nat) : Int :=
  (MailletBridge.cnt (x + 1) c : Int) - (MailletBridge.cnt (p - (x + 1)) c : Int)

/-- the row of t against the indicator vector of y. -/
def dRow (p h t y : Nat) : Int :=
  isum (fun x => RowTransfer.F p (t * (x + 1)) *
    (MailletBridge.ind (Nat.beq (x + 1) y) - MailletBridge.ind (Nat.beq (p - (x + 1)) y))) h

theorem row_cnt (p h t : Nat) (hΔ : ∀ y, 0 < y → y < p → dRow p h t y = RowTransfer.F p (t * y)) :
    ∀ c : List Nat, (∀ y, y ∈ c → 0 < y ∧ y < p) →
      isum (fun x => RowTransfer.F p (t * (x + 1)) * Gf p c x) h = MailletBridge.sumT p t c
  | [], _ =>
    (isum_congr _ (fun _ => 0 * 1) (fun x => by
      show RowTransfer.F p (t * (x + 1)) * ((0 : Int) - 0) = 0 * 1
      generalize RowTransfer.F p (t * (x + 1)) = f0
      lib_int) h).trans (isum_zero (fun _ => 1) h)
  | y :: l, hc => by
    have hy := hc y (List.Mem.head l)
    have hl : ∀ z, z ∈ l → 0 < z ∧ z < p := fun z hz => hc z (List.Mem.tail y hz)
    have hterm : ∀ x, RowTransfer.F p (t * (x + 1)) * Gf p (y :: l) x
        = RowTransfer.F p (t * (x + 1)) * Gf p l x + RowTransfer.F p (t * (x + 1)) *
          (MailletBridge.ind (Nat.beq (x + 1) y) - MailletBridge.ind (Nat.beq (p - (x + 1)) y)) := fun x => by
      show RowTransfer.F p (t * (x + 1)) *
          (((cond (Nat.beq (x + 1) y) 1 0 + MailletBridge.cnt (x + 1) l : Nat) : Int)
            - ((cond (Nat.beq (p - (x + 1)) y) 1 0 + MailletBridge.cnt (p - (x + 1)) l : Nat) : Int))
        = RowTransfer.F p (t * (x + 1)) *
            ((MailletBridge.cnt (x + 1) l : Int) - (MailletBridge.cnt (p - (x + 1)) l : Int))
          + RowTransfer.F p (t * (x + 1)) *
            (MailletBridge.ind (Nat.beq (x + 1) y) - MailletBridge.ind (Nat.beq (p - (x + 1)) y))
      rw [MailletBridge.natCast_add, MailletBridge.natCast_add, MailletBridge.cond_cast, MailletBridge.cond_cast]
      generalize RowTransfer.F p (t * (x + 1)) = f0
      generalize MailletBridge.ind (Nat.beq (x + 1) y) = i1
      generalize MailletBridge.ind (Nat.beq (p - (x + 1)) y) = i2
      generalize ((MailletBridge.cnt (x + 1) l : Nat) : Int) = c1
      generalize ((MailletBridge.cnt (p - (x + 1)) l : Nat) : Int) = c2
      lib_int
    calc isum (fun x => RowTransfer.F p (t * (x + 1)) * Gf p (y :: l) x) h
        = isum (fun x => RowTransfer.F p (t * (x + 1)) * Gf p l x + RowTransfer.F p (t * (x + 1)) *
          (MailletBridge.ind (Nat.beq (x + 1) y) - MailletBridge.ind (Nat.beq (p - (x + 1)) y))) h :=
          isum_congr _ _ hterm h
      _ = isum (fun x => RowTransfer.F p (t * (x + 1)) * Gf p l x) h + dRow p h t y := isum_add _ _ h
      _ = MailletBridge.sumT p t l + RowTransfer.F p (t * y) := by
          rw [row_cnt p h t hΔ l hl, hΔ y hy.1 hy.2]
      _ = MailletBridge.sumT p t (y :: l) := by
          show MailletBridge.sumT p t l + RowTransfer.F p (t * y) = RowTransfer.F p (t * y) + MailletBridge.sumT p t l
          exact i_add_comm _ _

theorem all_rng_of (P : Nat → Bool) : ∀ (k s : Nat), (∀ y, s ≤ y → y < s + k → P y = true) →
    (MailletBridge.rng s k).all P = true
  | 0, _, _ => rfl
  | k + 1, s, h => by
    show (P s && (MailletBridge.rng (s + 1) k).all P) = true
    rw [h s (Nat.le_refl s) (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.succ_le_succ (Nat.le_add_right s k))),
      all_rng_of P k (s + 1) (fun y h1 h2 => h y (Nat.le_of_succ_le h1) (by rw [← MailletBridge.succ_add']; exact h2))]
    rfl

/-- **Bridge with a negacyclic certificate.** -/
theorem pairs_of_bal_neg (p m : Nat) (τ : Nat → Nat) (e b u : Nat → Int) (d : Int) (hd : d ≠ 0)
    (hrange : ∀ j, j < m + 1 → τ j < m + 1)
    (hcnt : ∀ x, x < m + 1 → isum (fun j => 1 * ReindexSum.ind τ x j) (m + 1) = 1)
    (hF : ∀ i j, i < m + 1 → j < m + 1 →
      RowTransfer.F p ((τ i + 1) * (τ j + 1)) = e i * e j * RowTransfer.aT (m + 1) b (i + j))
    (he : ∀ i, i < m + 1 → e i * e i = 1)
    (hu0 : S (m + 1) (RowTransfer.aT (m + 1) b) u 0 = d)
    (hu : ∀ j, 0 < j → j < m + 1 → S (m + 1) (RowTransfer.aT (m + 1) b) u j = 0)
    (hΔ : ∀ t y, 1 ≤ t → t < 1 + (m + 1) → 0 < y → y < p → dRow p (m + 1) t y = RowTransfer.F p (t * y))
    (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < p)
    (hb : ∀ t, 1 ≤ t → t < 1 + (m + 1) → MailletBridge.tsum p t c + MailletBridge.tsum p t c = c.length * p) :
    (MailletBridge.rng 1 (m + 1)).all
      (fun x => Nat.beq (MailletBridge.cnt x c) (MailletBridge.cnt (p - x) c)) = true := by
  have hrow : ∀ i, i < m + 1 →
      isum (fun x => RowTransfer.F p ((τ i + 1) * (x + 1)) * Gf p c x) (m + 1) = 0 := fun i hi => by
    have ht1 : 1 ≤ τ i + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have ht2 : τ i + 1 < 1 + (m + 1) := by
      rw [Nat.add_comm 1 (m + 1)]
      exact Nat.succ_lt_succ (hrange i hi)
    exact (row_cnt p (m + 1) (τ i + 1) (fun y h1 h2 => hΔ (τ i + 1) y ht1 ht2 h1 h2) c hr).trans
      (MailletBridge.sumT_zero p (τ i + 1) c (hb (τ i + 1) ht1 ht2))
  have hz := RowTransfer.rows_zero p m τ e b (Gf p c) u d hd hrange hcnt hF he hu0 hu hrow
  apply all_rng_of _ (m + 1) 1
  intro y h1 h2
  cases y with
  | zero => exact absurd h1 (Nat.not_succ_le_zero 0)
  | succ x =>
    rw [Nat.add_comm 1 (m + 1)] at h2
    have hx : x < m + 1 := Nat.lt_of_succ_lt_succ h2
    have h0 : (MailletBridge.cnt (x + 1) c : Int) - (MailletBridge.cnt (p - (x + 1)) c : Int) = 0 := hz x hx
    show Nat.beq (MailletBridge.cnt (x + 1) c) (MailletBridge.cnt (p - (x + 1)) c) = true
    rw [MailletBridge.sub_zero_eq _ _ h0]
    exact MailletBridge.beq_refl _

end MailletNeg

#print axioms MailletNeg.row_cnt
#print axioms MailletNeg.all_rng_of
#print axioms MailletNeg.pairs_of_bal_neg
