/-
  lib/acc/AccPairManyCount.lean — T46 shared library, P vs NP cell 5' (round 513). Weighted pair counting: if every
  pair of distinct blocks is touched together by at least D gates, D*k*k <= D*k + sum_g t_g^2 (pair_countD). With
  AccPairAndSplit.pair_many: a top T(sum_u c_u [AND_u] mod m) over literal ANDs computing fkM B, with
  m * 2^j < 2^B for all j < D, has D*k*k <= D*k + sum_u t_u^2 (dep_symand_many) — about (B - log2 m) times the
  plain block-pair bound.
    one_le_pairD, pair_countD, jR_ind, and_comm_ind, dep_symand_many
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairAndSplit
namespace LibAccPairManyCount
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccPairCount (sum_diag sq_sum)
open LibAccPairModM (fkM)
open LibAccPairSymAnd (touchL CSA)
open LibAccPairAbsC (jR)
open LibAccPairAndSplit (pair_many)

theorem one_le_pairD (k r D : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → D ≤ gsum (fun g => ind (T g b && T g c)) r) (b c : Nat) (hb : b < k) (hc : c < k) :
    D ≤ D * ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r := by
  cases q : Nat.beq b c
  · exact Nat.le_trans (h b c hb hc (fun e => by rw [e, LibMod.beq_self] at q; exact Bool.noConfusion q)) (Nat.le_add_left _ _)
  · show D ≤ D * 1 + _
    rw [Nat.mul_one]; exact Nat.le_add_right D _

/-- **Weighted pair counting.** -/
theorem pair_countD (k r D : Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → D ≤ gsum (fun g => ind (T g b && T g c)) r) :
    k * (k * D) ≤ k * D + gsum (fun g => gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k) r := by
  have s1 : gsum (fun _ => gsum (fun _ => D) k) k ≤
      gsum (fun b => gsum (fun c => D * ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r) k) k :=
    gsum_le _ _ k (fun b hb => gsum_le _ _ k (fun c hc => one_le_pairD k r D T h b c hb hc))
  have c1 : gsum (fun _ => gsum (fun _ => D) k) k = k * (k * D) := by
    rw [gsum_const D k, gsum_const]
  have s2 : gsum (fun b => gsum (fun c => D * ind (Nat.beq b c) + gsum (fun g => ind (T g b && T g c)) r) k) k
      = gsum (fun b => gsum (fun c => D * ind (Nat.beq b c)) k) k
        + gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k := by
    rw [← LibAccHashSum.gsum_add]
    apply gsum_congr
    intro b _
    exact LibAccHashSum.gsum_add _ _ k
  have s3 : gsum (fun b => gsum (fun c => D * ind (Nat.beq b c)) k) k ≤ k * D := by
    have w := gsum_le (fun b => gsum (fun c => D * ind (Nat.beq b c)) k) (fun _ => D) k (fun b _ => by
      show gsum (fun c => D * ind (Nat.beq b c)) k ≤ D
      rw [gsum_mul]
      have := Nat.mul_le_mul_left D (sum_diag b k)
      rw [Nat.mul_one] at this; exact this)
    rw [gsum_const] at w
    exact w
  have s4 : gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k
      = gsum (fun g => gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k) r := by
    have i1 : gsum (fun b => gsum (fun c => gsum (fun g => ind (T g b && T g c)) r) k) k
        = gsum (fun b => gsum (fun g => gsum (fun c => ind (T g b && T g c)) k) r) k := by
      apply gsum_congr
      intro b _
      exact gsum_swap (fun c g => ind (T g b && T g c)) r k
    rw [i1, gsum_swap (fun b g => gsum (fun c => ind (T g b && T g c)) k) r k]
    apply gsum_congr
    intro g _
    exact sq_sum k (T g)
  rw [c1, s2, s4] at s1
  exact Nat.le_trans s1 (Nat.add_le_add_right s3 _)

theorem jR_ind (p q : Nat → Bool) : ∀ U, jR (fun u => !p u || !q u) U = gsum (fun u => ind (q u && p u)) U
  | 0 => rfl
  | U + 1 => by
    show jR (fun u => !p u || !q u) U + cond (!p U || !q U) 0 1 = gsum (fun u => ind (q u && p u)) U + ind (q U && p U)
    rw [jR_ind p q U]
    cases p U <;> cases q U <;> rfl

theorem and_comm_ind (a b : Bool) : ind (a && b) = ind (b && a) := by cases a <;> cases b <;> rfl

/-- **SYM_m o AND for fkM B: about (B - log2 m) ANDs per block pair.** -/
theorem dep_symand_many (m B : Nat) (hpos : 0 < m) (n U k D : Nat) (P Q : Nat → Nat → Bool) (cf : Nat → Nat)
    (T : Nat → Bool) (hC : ∀ x, CSA m n U P Q cf T x = fkM B x k)
    (hD : ∀ j, j < D → m * Nat.pow 2 j < Nat.pow 2 B) :
    k * (k * D) ≤ k * D + gsum (fun u => gsum (fun b => ind (touchL B n (P u) (Q u) b)) k
      * gsum (fun b => ind (touchL B n (P u) (Q u) b)) k) U := by
  have many : ∀ b c, b < c → c < k → D ≤ gsum (fun u => ind (touchL B n (P u) (Q u) b && touchL B n (P u) (Q u) c)) U := by
    intro b c hbc hck
    have p := pair_many m B hpos n U k P Q cf T hC b c hbc hck
    rw [jR_ind] at p
    match Nat.lt_or_ge (gsum (fun u => ind (touchL B n (P u) (Q u) b && touchL B n (P u) (Q u) c)) U) D with
    | .inr g => exact g
    | .inl l => exact absurd p (Nat.not_le_of_gt (hD _ l))
  apply pair_countD k U D (fun u b => touchL B n (P u) (Q u) b)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l => exact many b c l hck
  | .inr g =>
    have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
    have w := many c b l hbk
    have e : gsum (fun u => ind (touchL B n (P u) (Q u) c && touchL B n (P u) (Q u) b)) U
        = gsum (fun u => ind (touchL B n (P u) (Q u) b && touchL B n (P u) (Q u) c)) U :=
      gsum_congr _ _ U (fun u _ => and_comm_ind _ _)
    rw [e] at w; exact w

end LibAccPairManyCount

#print axioms LibAccPairManyCount.one_le_pairD
#print axioms LibAccPairManyCount.pair_countD
#print axioms LibAccPairManyCount.jR_ind
#print axioms LibAccPairManyCount.and_comm_ind
#print axioms LibAccPairManyCount.dep_symand_many
