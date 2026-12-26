/-
  lib/acc/AccW60d3orTw.lean — T46 shared library, P vs NP cell 5' (round 1043, wall W60d3or: the tower).
  The hypotheses of AccW60d3or.w60d3or are met by the explicit tower tw L 0 = 0, tw L (j+1) = 80 L 2^(80 L (1+tw L j)+2)
  read downward (D k = tw L (2 L - k)), so the statement is not vacuous: a depth-3 MOD_6 circuit computing OR_n on
  n >= 2 tw L (2 L) inputs has more than L n bottom wires or more than L n middle wires (w60d3or_tw). Since tw L (2L)
  is a tower of height 2 L, this is total wires >= n log* n / c.
    tw (definition); lt_pow2, tw_step, tw_mono, sub_self', sub_big, sub_kd, sub_kd1, w60d3or_tw
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW60d3or
namespace LibAccW60d3orTw
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up outT)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns pow2_mono)
open LibAccDep3Fail (dg)

/-- the tower of thresholds: tw L 0 = 0, tw L (j+1) = 80 L 2^(80 L (1 + tw L j) + 2). -/
def tw (L : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => 80 * L * 2 ^ (80 * L * (1 + tw L j) + 2)

theorem lt_pow2 : ∀ x : Nat, x < 2 ^ x
  | 0 => by decide
  | x + 1 => by
    show x + 1 < 2 ^ x * 2
    have h := lt_pow2 x
    have e : 2 ^ x * 2 = 2 ^ x + 2 ^ x := by lib_nat
    rw [e]
    exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ h) (Nat.add_le_add_left (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le x) h)) _)

theorem tw_step (L : Nat) (hL : 0 < L) (j : Nat) : tw L j ≤ tw L (j + 1) := by
  show tw L j ≤ 80 * L * 2 ^ (80 * L * (1 + tw L j) + 2)
  have a : tw L j ≤ 80 * L * (1 + tw L j) + 2 := by
    refine Nat.le_trans ?_ (Nat.le_add_right _ 2)
    refine Nat.le_trans (Nat.le_add_left (tw L j) 1) ?_
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 80) hL))
  match Nat.le.dest a with
  | ⟨d, hd⟩ =>
    have b : 2 ^ tw L j ≤ 2 ^ (80 * L * (1 + tw L j) + 2) := by rw [← hd]; exact pow2_mono _ d
    refine Nat.le_trans (Nat.le_of_lt (lt_pow2 _)) (Nat.le_trans b ?_)
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 80) hL))

theorem tw_mono (L : Nat) (hL : 0 < L) (j : Nat) : ∀ d, tw L j ≤ tw L (j + d)
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (tw_mono L hL j d) (tw_step L hL (j + d))

theorem sub_self' : ∀ M : Nat, M - M = 0
  | 0 => rfl
  | M + 1 => by rw [Nat.succ_sub_succ]; exact sub_self' M

theorem sub_big (M : Nat) : ∀ d, M - (M + d) = 0
  | 0 => sub_self' M
  | d + 1 => by
    show Nat.pred (M - (M + d)) = 0
    rw [sub_big M d]; rfl

theorem sub_kd : ∀ k d : Nat, (k + d + 1) - k = d + 1
  | 0, d => by show 0 + d + 1 = d + 1; rw [Nat.zero_add]
  | k + 1, d => by
    have e : k + 1 + d + 1 = (k + d + 1) + 1 := by lib_nat
    rw [e, Nat.succ_sub_succ]
    exact sub_kd k d

theorem sub_kd1 (k d : Nat) : (k + d + 1) - (k + 1) = d := by
  have e : k + d + 1 = (k + d) + 1 := rfl
  rw [e, Nat.succ_sub_succ]
  have e2 := sub_kd k d
  have e3 : k + d - k = d := by
    cases d with
    | zero => rw [Nat.add_zero]; exact sub_self' k
    | succ d' => exact sub_kd k d'
  exact e3

/-- **W60d3or with the tower: n >= 2 tw L (2 L).** A depth-3 MOD_6 circuit computing OR_n on n = m + 1 >= 2 tw_L(2L)
    inputs has more than L n bottom wires or more than L n middle wires. -/
theorem w60d3or_tw (m R r L : Nat) (ab hb w h : Nat → Nat → Nat) (T : Nat → Bool) (hL : 0 < L)
    (hn : 2 * tw L (2 * L) ≤ m + 1)
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv (m + 1) ab hb t x) = LibAccDavCover.anyT x (m + 1))
    (hWb : gsum (fun t => dg (m + 1) ab t) R ≤ L * (m + 1))
    (hWm : gsum (fun i => cX (Ns w i) R) r ≤ L * (m + 1)) : False := by
  refine LibAccW60d3or.w60d3or m R r L (2 * L) ab hb w h T (fun k => tw L (2 * L - k)) hL (Nat.le_refl _) ?_ ?_ ?_ hc hWb hWm
  · intro k
    show tw L (2 * L - (k + 1)) ≤ tw L (2 * L - k)
    match Nat.lt_or_ge k (2 * L) with
    | .inl l =>
      match Nat.le.dest l with
      | ⟨d, hd⟩ =>
        rw [← hd, show k + 1 + d = k + d + 1 by lib_nat, sub_kd, sub_kd1]
        exact tw_step L hL d
    | .inr g =>
      match Nat.le.dest g with
      | ⟨d, hd⟩ =>
        rw [← hd, sub_big, show 2 * L + d + 1 = 2 * L + (d + 1) by lib_nat, sub_big]
        exact Nat.le_refl _
  · intro k hk
    match Nat.le.dest hk with
    | ⟨d, hd⟩ =>
      show 80 * L * 2 ^ (80 * L * (1 + tw L (2 * L - (k + 1))) + 2) ≤ tw L (2 * L - k) + 1
      rw [← hd, show k + 1 + d = k + d + 1 by lib_nat, sub_kd, sub_kd1]
      exact Nat.le_succ _
  · intro k hk
    match Nat.le.dest hk with
    | ⟨d, hd⟩ =>
      show 160 * 2 ^ (80 * L * (1 + tw L (2 * L - (k + 1))) + 2) ≤ m + 1
      rw [← hd, show k + 1 + d = k + d + 1 by lib_nat, sub_kd1]
      have a : 160 * 2 ^ (80 * L * (1 + tw L d) + 2) ≤ 2 * tw L (d + 1) := by
        show 160 * 2 ^ (80 * L * (1 + tw L d) + 2) ≤ 2 * (80 * L * 2 ^ (80 * L * (1 + tw L d) + 2))
        have e : 2 * (80 * L * 2 ^ (80 * L * (1 + tw L d) + 2)) = (160 * 2 ^ (80 * L * (1 + tw L d) + 2)) * L := by
          generalize 2 ^ (80 * L * (1 + tw L d) + 2) = p; lib_nat
        rw [e]
        exact Nat.le_mul_of_pos_right _ hL
      have b : tw L (d + 1) ≤ tw L (2 * L) := by
        have e : 2 * L = (d + 1) + k := by rw [← hd]; lib_nat
        rw [e]; exact tw_mono L hL (d + 1) k
      exact Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul_left 2 b) hn)

end LibAccW60d3orTw

#print axioms LibAccW60d3orTw.lt_pow2
#print axioms LibAccW60d3orTw.tw_step
#print axioms LibAccW60d3orTw.tw_mono
#print axioms LibAccW60d3orTw.sub_self'
#print axioms LibAccW60d3orTw.sub_big
#print axioms LibAccW60d3orTw.sub_kd
#print axioms LibAccW60d3orTw.sub_kd1
#print axioms LibAccW60d3orTw.w60d3or_tw
