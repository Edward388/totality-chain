/-
  lib/acc/AccDavMask.lean — T46 shared library, P vs NP cell 5' (round 1388, ladder P1c of zs4 route Z1). The linear
  Davenport bound for (Z/6)^B inside a mask: if a mask M below n has at least 10B + 1 members, some nonempty
  subfamily of M sums to 0 mod 6 in every coordinate (dav_mask), so the hypothesis Dav n B (10B+1) g of AccZsLow holds
  (dav_holds) and n vectors of (Z/6)^B have at least 2^(n - 20B - 2) zero-sum subfamilies (zs_count_lin). Proof:
  compact the mask (pos: the member of rank i; lift: back from the compact family), apply AccDavLin.dav_lin to the
  compact family, and lift the subfamily back; sums and sizes are preserved by rank (sw_lift).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZsLow
import lib.acc.AccDavLin
namespace LibAccDavMask
set_option autoImplicit false
open LibMod (md)
open LibAccZsCount (sv F)
open LibAccZsLow (msz msz_agree Sub Dav zs_count msz_pos)

/-- weighted count: sum of w j over j < m with x j. -/
def sw (w : Nat → Nat) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => sw w x m + cond (x m) (w m) 0

theorem sv_sw (g : Nat → Nat → Nat) (x : Nat → Bool) (t : Nat) : ∀ m, sv g x t m = sw (fun j => g j t) x m
  | 0 => rfl
  | m + 1 => by show sv g x t m + _ = sw _ x m + _; rw [sv_sw g x t m]

theorem msz_sw (x : Nat → Bool) : ∀ m, msz x m = sw (fun _ => 1) x m
  | 0 => rfl
  | m + 1 => by show msz x m + _ = sw _ x m + _; rw [msz_sw x m]

theorem sumG_sw (g : Nat → Nat → Nat) (x : Nat → Bool) (t : Nat) : ∀ m, LibAccDavCover.sumG g x t m = sw (fun j => g j t) x m
  | 0 => rfl
  | m + 1 => by show LibAccDavCover.sumG g x t m + _ = sw _ x m + _; rw [sumG_sw g x t m]

/-- the member of M of rank i (below N). -/
def pos (M : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | N + 1, i => cond (M N && Nat.beq i (msz M N)) N (pos M N i)

theorem msz_mono (M : Nat → Bool) (j : Nat) : ∀ k, msz M j ≤ msz M (j + k)
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (msz_mono M j k) (Nat.le_add_right _ _)

theorem msz_lt (M : Nat → Bool) (j n : Nat) (hj : j < n) (hM : M j = true) : msz M j < msz M n := by
  have ⟨k, hk⟩ := Nat.le.dest hj
  have e : msz M (j + 1) = msz M j + 1 := by show msz M j + cond (M j) 1 0 = _; rw [hM]; rfl
  have := msz_mono M (j + 1) k
  rw [hk, e] at this
  exact this

theorem pos_spec (M : Nat → Bool) : ∀ N j, j < N → M j = true → pos M N (msz M j) = j
  | 0, j, hj, _ => absurd hj (Nat.not_lt_zero j)
  | N + 1, j, hj, hM => by
    show cond (M N && Nat.beq (msz M j) (msz M N)) N (pos M N (msz M j)) = j
    cases Nat.lt_or_ge j N with
    | inl hl =>
      have hne : Nat.beq (msz M j) (msz M N) = false := by
        cases e : Nat.beq (msz M j) (msz M N) with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true e) (Nat.ne_of_lt (msz_lt M j N hl hM))
      rw [hne, Bool.and_false]; exact pos_spec M N j hl hM
    | inr hg =>
      have hjN : j = N := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      subst hjN
      rw [hM, LibAccF2Enum.beq_self]; rfl

/-- lift a compact subfamily back to M. -/
def lift (M x : Nat → Bool) : Nat → Bool := fun j => M j && x (msz M j)

theorem sw_lift (M x : Nat → Bool) (w : Nat → Nat) (N : Nat) : ∀ m, m ≤ N →
    sw w (lift M x) m = sw (fun i => w (pos M N i)) x (msz M m)
  | 0, _ => rfl
  | m + 1, hm => by
    show sw w (lift M x) m + cond (M m && x (msz M m)) (w m) 0 = sw (fun i => w (pos M N i)) x (msz M m + cond (M m) 1 0)
    rw [sw_lift M x w N m (Nat.le_of_succ_le hm)]
    cases eM : M m with
    | false => show _ + 0 = sw _ x (msz M m + 0); rfl
    | true =>
      show sw _ x (msz M m) + cond (x (msz M m)) (w m) 0 = sw _ x (msz M m) + cond (x (msz M m)) (w (pos M N (msz M m))) 0
      rw [pos_spec M N m hm eM]

theorem allZ6_t (v : Nat → Nat) : ∀ B, LibAccChar6.allZ6 v B = true → ∀ t, t < B → md 6 (v t) = 0
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | B + 1, h, t, ht => by
    have h' : (LibAccChar6.allZ6 v B && Nat.beq (md 6 (v B)) 0) = true := h
    cases e : LibAccChar6.allZ6 v B with
    | false => rw [e] at h'; exact Bool.noConfusion h'
    | true =>
      rw [e] at h'
      cases Nat.lt_or_ge t B with
      | inl hl => exact allZ6_t v B e t hl
      | inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ ht) hg]; exact Nat.eq_of_beq_eq_true h'

theorem anyT_msz (x : Nat → Bool) : ∀ m, LibAccDavCover.anyT x m = true → 1 ≤ msz x m
  | 0, h => Bool.noConfusion h
  | m + 1, h => by
    have h' : (LibAccDavCover.anyT x m || x m) = true := h
    show 1 ≤ msz x m + cond (x m) 1 0
    cases ex : x m with
    | true => exact Nat.le_add_left 1 _
    | false =>
      rw [ex] at h'
      exact Nat.le_trans (anyT_msz x m (by revert h'; cases LibAccDavCover.anyT x m <;> intro q <;> first | rfl | exact Bool.noConfusion q)) (Nat.le_refl _)

theorem msz_ex (x : Nat → Bool) : ∀ m, 1 ≤ msz x m → Exists fun j => j < m ∧ x j = true
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | m + 1, h => by
    cases ex : x m with
    | true => exact ⟨m, Nat.lt_succ_self m, ex⟩
    | false =>
      have h' : 1 ≤ msz x m + cond (x m) 1 0 := h
      rw [ex] at h'
      have ⟨j, hj, hx⟩ := msz_ex x m h'
      exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩

/-- **dav_mask**. -/
theorem dav_mask (n B : Nat) (g : Nat → Nat → Nat) (M : Nat → Bool) (hM : 10 * B + 1 ≤ msz M n) :
    Exists fun T : Nat → Bool => Sub n T M ∧ (Exists fun j => j < n ∧ T j = true) ∧
      ∀ t, t < B → md 6 (sv g T t n) = 0 := by
  have ⟨x, hx, hz⟩ := LibAccDavLin.dav_lin (msz M n) B (fun i t => g (pos M n i) t) hM
  refine ⟨lift M x, fun j _ h => ?_, ?_, fun t ht => ?_⟩
  · have h' : (M j && x (msz M j)) = true := h
    revert h'; cases M j <;> intro q <;> first | rfl | exact Bool.noConfusion q
  · apply msz_ex
    rw [msz_sw, sw_lift M x (fun _ => 1) n n (Nat.le_refl n), ← msz_sw]
    exact anyT_msz x _ hx
  · have := allZ6_t _ B hz t ht
    rw [sumG_sw] at this
    rw [sv_sw, sw_lift M x (fun j => g j t) n n (Nat.le_refl n)]
    exact this

theorem dav_holds (n B : Nat) (g : Nat → Nat → Nat) : Dav n B (10 * B + 1) g :=
  fun M hM => dav_mask n B g M hM

/-- **zs_count_lin**: n vectors of (Z/6)^B have at least 2^(n - 20B - 2) zero-sum subfamilies. -/
theorem zs_count_lin (n B : Nat) (g : Nat → Nat → Nat) :
    2 ^ n ≤ 2 ^ (2 * (10 * B + 1)) * F B g (fun _ => true) n (fun _ => 0) :=
  zs_count n B (10 * B + 1) g (dav_holds n B g)

end LibAccDavMask

#print axioms LibAccDavMask.zs_count_lin
#print axioms LibAccDavMask.dav_holds
#print axioms LibAccDavMask.dav_mask
#print axioms LibAccDavMask.sw_lift
#print axioms LibAccDavMask.pos_spec
#print axioms LibAccDavMask.msz_lt
#print axioms LibAccDavMask.msz_mono
#print axioms LibAccDavMask.allZ6_t
#print axioms LibAccDavMask.anyT_msz
#print axioms LibAccDavMask.msz_ex
#print axioms LibAccDavMask.sv_sw
#print axioms LibAccDavMask.msz_sw
#print axioms LibAccDavMask.sumG_sw
