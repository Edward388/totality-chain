/-
  lib/acc/AccBlkZsQPart.lean — T46 shared library, P vs NP cell 5' (round 459, wall W60: blocks for the depth induction
  from zero-sum subsets of size 1 mod q). Cut the n inputs into K0 = n div M chunks of M = p B inputs (B = (2s+1)(s+1),
  s = number of bad gates Bd, q = p + 1 prime, B <= p); in chunk c keep the subset Y c of AccBlkZsQ.blk_zs_q for the
  bad columns as block c and discard the rest (blZ). Then n < (K0+1) M and the four block hypotheses of the depth
  induction (as in AccDep4Pred.blocks_pred, with q in place of 6u) hold: labels at most K0, kt t < K0, column sums of
  every gate vanish mod 6 off block kt t (bad gates: zero-sum; good gates: their one nonzero input), and every block
  has size 1 mod q (blocks_zsq). Loss M = p (2s+1)(s+1) instead of 6^s 6u.
    colsum_sw, dm, dv_lt, blZ, blZ_in, blZ_out, natS_single, sw_md6, colsum_chunk, Mz, blocks_zsq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlkZsQ
import lib.acc.AccBlockSub
import lib.acc.AccDep3Pred
namespace LibAccBlkZsQPart
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccDepModP (natS)
open LibAccDep2Sep (gsum cntS selF sel_spec cnt_lt)
open LibAccDep2Sub (lnz lnz_lt lnz_spec)
open LibAccBlockSub (colsum)
open LibAccOrDav (sw_false sw_blocks natS_eq)

theorem colsum_sw (a bl : Nat → Nat) (k : Nat) : ∀ n, colsum a bl n k = sw a (fun j => Nat.beq (bl j) (k + 1)) n
  | 0 => rfl
  | n + 1 => by
    show gsum (fun j => cond (Nat.beq (bl j) (k + 1)) (a j) 0) n + cond (Nat.beq (bl n) (k + 1)) (a n) 0
      = sw a (fun j => Nat.beq (bl j) (k + 1)) n + cond (Nat.beq (bl n) (k + 1)) (a n) 0
    rw [← colsum_sw a bl k n]; rfl

theorem dm (M c t : Nat) (ht : t < M) : dv M (c * M + t) = c ∧ md M (c * M + t) = t :=
  have hu := md_unique ht (show c * M + t = M * c + t by lib_nat)
  ⟨hu.2, hu.1⟩

theorem dv_lt (M K j : Nat) (hj : j < K * M) : dv M j < K := by
  match Nat.lt_or_ge (dv M j) K with
  | .inl h => exact h
  | .inr h =>
    have s := LibMod.spec M j
    have h1 : K * M ≤ M * dv M j := by rw [Nat.mul_comm K M]; exact Nat.mul_le_mul_left M h
    have h2 : M * dv M j ≤ j := Nat.le_trans (Nat.le_add_right _ (md M j)) (Nat.le_of_eq s.symm)
    exact absurd (Nat.lt_of_lt_of_le hj (Nat.le_trans h1 h2)) (Nat.lt_irrefl j)

/-- block label: chunk c + 1 if kept by Y c, else 0. -/
def blZ (M : Nat) (Y : Nat → Nat → Bool) (n j : Nat) : Nat :=
  cond (Nat.blt j (dv M n * M) && Y (dv M j) (md M j)) (dv M j + 1) 0

theorem blZ_in (M : Nat) (Y : Nat → Nat → Bool) (n c t : Nat) (hc : c < dv M n) (ht : t < M) :
    blZ M Y n (c * M + t) = cond (Y c t) (c + 1) 0 := by
  have hl : c * M + t < dv M n * M := by
    have h1 : c * M + t < c * M + M := Nat.add_lt_add_left ht _
    rw [← Nat.succ_mul] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hc)
  show cond (Nat.blt (c * M + t) (dv M n * M) && Y (dv M (c * M + t)) (md M (c * M + t))) (dv M (c * M + t) + 1) 0 = _
  rw [LibAccSignQ.blt_lt hl, (dm M c t ht).1, (dm M c t ht).2]; rfl

theorem blZ_out (M : Nat) (Y : Nat → Nat → Bool) (n e : Nat) : blZ M Y n (dv M n * M + e) = 0 := by
  show cond (Nat.blt (dv M n * M + e) (dv M n * M) && _) _ 0 = 0
  rw [LibAccSignQ.blt_ge]; rfl

theorem natS_single (G : Nat → Nat) (k : Nat) : ∀ N, k < N → natS (fun c => cond (Nat.beq c k) (G c) 0) (LibSum.rng N) = G k
  | 0, h => absurd h (Nat.not_lt_zero k)
  | N + 1, h => by
    show natS _ (LibSum.rng N ++ [N]) = G k
    rw [LibAccSDav6.natS_app]
    have e1 : natS (fun c => cond (Nat.beq c k) (G c) 0) [N] = cond (Nat.beq N k) (G N) 0 := Nat.add_zero _
    rw [e1]
    match Nat.lt_or_ge k N with
    | .inl l =>
      rw [natS_single G k N l, LibAccMod2Affine.beq_ne (Nat.ne_of_gt l)]; rfl
    | .inr g =>
      have e : k = N := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [← e, LibMod.beq_self k]
      have z : natS (fun c => cond (Nat.beq c k) (G c) 0) (LibSum.rng k) = 0 := by
        rw [natS_eq _ (fun _ => 0) k (fun c hc => by rw [LibAccMod2Affine.beq_ne (Nat.ne_of_lt hc)]; rfl)]
        exact LibAccSDav6.natS_zero _
      rw [z, Nat.zero_add]; rfl

theorem sw_md6 (a : Nat → Nat) (x : Nat → Bool) : ∀ L, (∀ i, i < L → x i = true → md 6 (a i) = 0) → md 6 (sw a x L) = 0
  | 0, _ => rfl
  | L + 1, h => by
    show md 6 (sw a x L + cond (x L) (a L) 0) = 0
    rw [md_add (by decide : 0 < 6), sw_md6 a x L (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    cases hx : x L
    · rfl
    · show md 6 (0 + md 6 (a L)) = 0
      rw [h L (Nat.lt_succ_self L) hx]; rfl

/-- column sum over block k = the selected part of chunk k. -/
theorem colsum_chunk (M : Nat) (_hM : 0 < M) (Y : Nat → Nat → Bool) (a : Nat → Nat) (n k : Nat) (hk : k < dv M n) :
    colsum a (blZ M Y n) n k = sw (fun t => a (k * M + t)) (Y k) M := by
  rw [colsum_sw]
  have hn : dv M n * M + md M n = n :=
    (show dv M n * M + md M n = M * dv M n + md M n by lib_nat).trans (LibMod.spec M n).symm
  have e1 : sw a (fun j => Nat.beq (blZ M Y n j) (k + 1)) n
      = sw a (fun j => Nat.beq (blZ M Y n j) (k + 1)) (dv M n * M + md M n) := by rw [hn]
  rw [e1, LibAccSignQ.sw_add, sw_blocks]
  have tail : sw (fun t => a (dv M n * M + t)) (fun t => Nat.beq (blZ M Y n (dv M n * M + t)) (k + 1)) (md M n) = 0 := by
    rw [sw_congr _ _ (fun _ => false) _ (fun t _ => by rw [blZ_out]; rfl)]
    exact sw_false _ _
  rw [tail, Nat.add_zero]
  rw [natS_eq _ (fun c => cond (Nat.beq c k) (sw (fun t => a (c * M + t)) (Y c) M) 0) (dv M n) (fun c hc => by
    show sw _ (fun t => Nat.beq (blZ M Y n (c * M + t)) (k + 1)) M = _
    rw [sw_congr _ _ (fun t => Nat.beq c k && Y c t) M (fun t ht => by
      rw [blZ_in M Y n c t hc ht]
      cases Y c t
      · show Nat.beq 0 (k + 1) = (Nat.beq c k && false)
        rw [Bool.and_false]; rfl
      · show Nat.beq (c + 1) (k + 1) = (Nat.beq c k && true)
        rw [Bool.and_true]; rfl), LibAccBlkZsQ.sw_and])]
  exact natS_single _ k _ hk

/-- chunk length p (2s+1)(s+1). -/
def Mz (p s : Nat) : Nat := p * ((2 * s + 1) * (s + 1))

/-- **Blocks of size 1 mod q with zero-sum bad columns, loss p (2s+1)(s+1).** -/
theorem blocks_zsq (p : Nat) (hp : LibZp.Prime1 p) (n R : Nat) (ab : Nat → Nat → Nat) (Bd : Nat → Bool)
    (hB : (2 * cntS Bd R + 1) * (cntS Bd R + 1) ≤ p)
    (hgood : ∀ t, Bd t = false → t < R → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j') :
    ∃ Y : Nat → Nat → Bool, ∃ kt : Nat → Nat,
      n < (dv (Mz p (cntS Bd R)) n + 1) * (Mz p (cntS Bd R)) ∧
      (∀ j, blZ (Mz p (cntS Bd R)) Y n j ≤ dv (Mz p (cntS Bd R)) n) ∧ (0 < dv (Mz p (cntS Bd R)) n → ∀ t, t < R → kt t < dv (Mz p (cntS Bd R)) n) ∧
      (∀ t, t < R → ∀ k, k < dv (Mz p (cntS Bd R)) n → k ≠ kt t → md 6 (colsum (ab t) (blZ (Mz p (cntS Bd R)) Y n) n k) = 0) ∧
      (∀ k, k < dv (Mz p (cntS Bd R)) n → md (p + 1) (colsum (fun _ => 1) (blZ (Mz p (cntS Bd R)) Y n) n k) = md (p + 1) 1) := by
  have ppos : 0 < p := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hB
  have Mpos : 0 < (Mz p (cntS Bd R)) := Nat.mul_pos ppos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  obtain ⟨Y, hY⟩ := LibAccSDav6.famT (fun c (y : Nat → Bool) =>
      (∀ j, j < cntS Bd R → md 6 (sw (fun i => ab (selF Bd R j) (c * (Mz p (cntS Bd R)) + i)) y (Mz p (cntS Bd R))) = 0) ∧
      md (p + 1) (sw (fun _ => 1) y (Mz p (cntS Bd R))) = md (p + 1) 1)
    (fun c => LibAccBlkZsQ.blk_zs_q p hp (cntS Bd R) hB (fun i j => ab (selF Bd R j) (c * (Mz p (cntS Bd R)) + i))) (fun _ => false)
    (dv (Mz p (cntS Bd R)) n)
  have s := LibMod.spec (Mz p (cntS Bd R)) n
  have hKn : dv (Mz p (cntS Bd R)) n * (Mz p (cntS Bd R)) ≤ n :=
    Nat.le_trans (Nat.le_of_eq (show dv (Mz p (cntS Bd R)) n * (Mz p (cntS Bd R)) = (Mz p (cntS Bd R)) * dv (Mz p (cntS Bd R)) n by lib_nat))
      (Nat.le_trans (Nat.le_add_right _ (md (Mz p (cntS Bd R)) n)) (Nat.le_of_eq s.symm))
  refine ⟨Y, fun t => cond (Bd t) 0 (cond (Nat.blt (dv (Mz p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) (dv (Mz p (cntS Bd R)) n))
      (dv (Mz p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) 0), ?_, ?_, ?_, ?_, ?_⟩
  · have h := Nat.add_lt_add_left (md_lt Mpos n) ((Mz p (cntS Bd R)) * dv (Mz p (cntS Bd R)) n)
    rw [← s] at h
    rw [Nat.succ_mul, Nat.mul_comm (dv (Mz p (cntS Bd R)) n) (Mz p (cntS Bd R))]; exact h
  · intro j
    show cond (Nat.blt j (dv (Mz p (cntS Bd R)) n * (Mz p (cntS Bd R))) && Y (dv (Mz p (cntS Bd R)) j) (md (Mz p (cntS Bd R)) j)) (dv (Mz p (cntS Bd R)) j + 1) 0 ≤ dv (Mz p (cntS Bd R)) n
    cases hb : Nat.blt j (dv (Mz p (cntS Bd R)) n * (Mz p (cntS Bd R)))
    · exact Nat.zero_le _
    · cases Y (dv (Mz p (cntS Bd R)) j) (md (Mz p (cntS Bd R)) j)
      · exact Nat.zero_le _
      · exact dv_lt (Mz p (cntS Bd R)) _ j (Nat.le_of_ble_eq_true hb)
  · intro hK t _
    show cond (Bd t) 0 (cond (Nat.blt (dv (Mz p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) (dv (Mz p (cntS Bd R)) n))
      (dv (Mz p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) 0) < dv (Mz p (cntS Bd R)) n
    cases Bd t
    · cases hb2 : Nat.blt (dv (Mz p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) (dv (Mz p (cntS Bd R)) n)
      · exact hK
      · exact Nat.le_of_ble_eq_true hb2
    · exact hK
  · intro t ht k hk hne
    have hne' : k ≠ cond (Bd t) 0 (cond (Nat.blt (dv (Mz p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) (dv (Mz p (cntS Bd R)) n))
      (dv (Mz p (cntS Bd R)) (lnz (fun _ => true) (ab t) n)) 0) := hne
    rw [colsum_chunk (Mz p (cntS Bd R)) Mpos Y (ab t) n k hk]
    cases hBd : Bd t
    · rw [hBd] at hne'
      apply sw_md6
      intro i hi _
      have hlt : k * (Mz p (cntS Bd R)) + i < n := by
        have h1 : k * (Mz p (cntS Bd R)) + i < k * (Mz p (cntS Bd R)) + (Mz p (cntS Bd R)) := Nat.add_lt_add_left hi _
        rw [← Nat.succ_mul] at h1
        exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_right _ hk) hKn)
      refine lnz_spec (fun _ => true) (ab t) n (fun j j' hj hj' _ _ => hgood t hBd ht j j' hj hj') (k * (Mz p (cntS Bd R)) + i) hlt rfl ?_
      intro e
      have d1 := (dm (Mz p (cntS Bd R)) k i hi).1
      rw [e] at d1
      rw [d1, LibAccSignQ.blt_lt hk] at hne'
      exact hne' rfl
    · have c := (hY k hk).1 (cntS Bd t) (cnt_lt Bd t R hBd ht)
      have c' : md 6 (sw (fun i => ab (selF Bd R (cntS Bd t)) (k * (Mz p (cntS Bd R)) + i)) (Y k) (Mz p (cntS Bd R))) = 0 := c
      rw [sel_spec Bd t hBd R ht] at c'
      exact c'
  · intro k hk
    rw [colsum_chunk (Mz p (cntS Bd R)) Mpos Y _ n k hk]
    exact (hY k hk).2

end LibAccBlkZsQPart

#print axioms LibAccBlkZsQPart.colsum_sw
#print axioms LibAccBlkZsQPart.dm
#print axioms LibAccBlkZsQPart.dv_lt
#print axioms LibAccBlkZsQPart.blZ_in
#print axioms LibAccBlkZsQPart.blZ_out
#print axioms LibAccBlkZsQPart.natS_single
#print axioms LibAccBlkZsQPart.sw_md6
#print axioms LibAccBlkZsQPart.colsum_chunk
#print axioms LibAccBlkZsQPart.blocks_zsq
