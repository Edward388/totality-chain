/-
  lib/acc/AccPairMany3Count.lean — T46 shared library, P vs NP cell 5' (round 521). Summing the depth-3 block-pair
  bound (AccPairMany3D) over all block pairs with gate weights (pair_countW): if m * m^j < 2^B for j < D, a depth-3
  MOD_m circuit computing fkM B on k blocks has k*(k*D) <= k*D + sum_g (1 + F_g) R_g^2 (dep3_many), F_g the fan-in of
  middle gate g (bottom gates with nonzero weight) and R_g the blocks it reaches.
    one_le_pairW, pair_countW, jR_mono, cross_nz, ind_comm, pt3, dep3_many
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairMany3D
import lib.acc.AccPairManyCount
namespace LibAccPairMany3Count
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccPairCount (sum_diag sq_sum)
open LibAccPairModM (fkM)
open LibAccPairModM3 (C3M nzM)
open LibAccPairAbsC (jR)
open LibAccPairMany3 (crossS reachB)
open LibAccPairMany3D (pair_many3D)

theorem one_le_pairW (k r D : Nat) (wt : Nat → Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → D ≤ gsum (fun g => wt g * ind (T g b && T g c)) r) (b c : Nat) (hb : b < k) (hc : c < k) :
    D ≤ D * ind (Nat.beq b c) + gsum (fun g => wt g * ind (T g b && T g c)) r := by
  cases q : Nat.beq b c
  · exact Nat.le_trans (h b c hb hc (fun e => by rw [e, LibMod.beq_self] at q; exact Bool.noConfusion q)) (Nat.le_add_left _ _)
  · show D ≤ D * 1 + _
    rw [Nat.mul_one]; exact Nat.le_add_right D _

/-- **Pair counting with gate weights.** -/
theorem pair_countW (k r D : Nat) (wt : Nat → Nat) (T : Nat → Nat → Bool)
    (h : ∀ b c, b < k → c < k → b ≠ c → D ≤ gsum (fun g => wt g * ind (T g b && T g c)) r) :
    k * (k * D) ≤ k * D + gsum (fun g => wt g * (gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k)) r := by
  have s1 : gsum (fun _ => gsum (fun _ => D) k) k ≤
      gsum (fun b => gsum (fun c => D * ind (Nat.beq b c) + gsum (fun g => wt g * ind (T g b && T g c)) r) k) k :=
    gsum_le _ _ k (fun b hb => gsum_le _ _ k (fun c hc => one_le_pairW k r D wt T h b c hb hc))
  have c1 : gsum (fun _ => gsum (fun _ => D) k) k = k * (k * D) := by
    rw [gsum_const D k, gsum_const]
  have s2 : gsum (fun b => gsum (fun c => D * ind (Nat.beq b c) + gsum (fun g => wt g * ind (T g b && T g c)) r) k) k
      = gsum (fun b => gsum (fun c => D * ind (Nat.beq b c)) k) k
        + gsum (fun b => gsum (fun c => gsum (fun g => wt g * ind (T g b && T g c)) r) k) k := by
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
  have s4 : gsum (fun b => gsum (fun c => gsum (fun g => wt g * ind (T g b && T g c)) r) k) k
      = gsum (fun g => wt g * (gsum (fun b => ind (T g b)) k * gsum (fun b => ind (T g b)) k)) r := by
    have i1 : gsum (fun b => gsum (fun c => gsum (fun g => wt g * ind (T g b && T g c)) r) k) k
        = gsum (fun b => gsum (fun g => gsum (fun c => wt g * ind (T g b && T g c)) k) r) k := by
      apply gsum_congr
      intro b _
      exact gsum_swap (fun c g => wt g * ind (T g b && T g c)) r k
    rw [i1, gsum_swap (fun b g => gsum (fun c => wt g * ind (T g b && T g c)) k) r k]
    apply gsum_congr
    intro g _
    show gsum (fun b => gsum (fun c => wt g * ind (T g b && T g c)) k) k = _
    have i2 : gsum (fun b => gsum (fun c => wt g * ind (T g b && T g c)) k) k
        = gsum (fun b => wt g * gsum (fun c => ind (T g b && T g c)) k) k :=
      gsum_congr _ _ k (fun b _ => gsum_mul (wt g) _ k)
    rw [i2, gsum_mul, sq_sum k (T g)]
  rw [c1, s2, s4] at s1
  exact Nat.le_trans s1 (Nat.add_le_add_right s3 _)

theorem jR_mono (S S' : Nat → Bool) : ∀ r, (∀ j, j < r → S j = false → S' j = false) → jR S r ≤ jR S' r
  | 0, _ => Nat.le_refl 0
  | r + 1, h => by
    have ih := jR_mono S S' r (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self r)))
    show jR S r + cond (S r) 0 1 ≤ jR S' r + cond (S' r) 0 1
    cases e : S r
    · rw [h r (Nat.lt_succ_self r) e]
      exact Nat.succ_le_succ ih
    · exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem cross_nz (m B n b c : Nat) (a cw : Nat → Nat → Nat) (g j : Nat) (h : crossS m B n b c a cw g j = false) :
    (!nzM m (cw g j)) = false := by
  have h' : (!(LibAccPairManyMod.tB m B n (a j) b && LibAccPairManyMod.tB m B n (a j) c && nzM m (cw g j))) = false := h
  cases en : nzM m (cw g j)
  · rw [en, Bool.and_false] at h'; exact Bool.noConfusion h'
  · rfl

theorem ind_comm (x y : Bool) : ind (x && y) = ind (y && x) := by
  cases x <;> cases y <;> rfl

theorem pt3 (m B n r b c : Nat) (a cw : Nat → Nat → Nat) (g : Nat) :
    cond (!reachB m B n r c a cw g || !reachB m B n r b a cw g) 0 (jR (crossS m B n b c a cw g) r + 1)
      ≤ (jR (fun j => !nzM m (cw g j)) r + 1) * ind (reachB m B n r b a cw g && reachB m B n r c a cw g) := by
  cases e1 : reachB m B n r b a cw g
  · cases reachB m B n r c a cw g <;> exact Nat.zero_le _
  · cases e2 : reachB m B n r c a cw g
    · exact Nat.zero_le _
    · show jR (crossS m B n b c a cw g) r + 1 ≤ (jR (fun j => !nzM m (cw g j)) r + 1) * 1
      rw [Nat.mul_one]
      exact Nat.succ_le_succ (jR_mono _ _ r (fun j _ hj => cross_nz m B n b c a cw g j hj))

/-- **Depth-3 MOD_m for fkM B: k*(k*D) <= k*D + sum_g (1 + F_g) R_g^2.** -/
theorem dep3_many (m B : Nat) (hpos : 0 < m) (n r q k D : Nat) (a hb cw hm : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C3M m n r q a hb cw hm T x = fkM B x k) (hD : ∀ j, j < D → m * Nat.pow m j < Nat.pow 2 B) :
    k * (k * D) ≤ k * D + gsum (fun g => (jR (fun j => !nzM m (cw g j)) r + 1)
      * (gsum (fun b => ind (reachB m B n r b a cw g)) k * gsum (fun b => ind (reachB m B n r b a cw g)) k)) q := by
  apply pair_countW k q D (fun g => jR (fun j => !nzM m (cw g j)) r + 1) (fun g b => reachB m B n r b a cw g)
  intro b c hbk hck hne
  match Nat.lt_or_ge b c with
  | .inl l =>
    exact Nat.le_trans (pair_many3D m B hpos n r q k D a hb cw hm T hC hD b c l hck)
      (gsum_le _ _ q (fun g _ => pt3 m B n r b c a cw g))
  | .inr gg =>
    have l : c < b := Nat.lt_of_le_of_ne gg (fun e => hne e.symm)
    exact Nat.le_trans (pair_many3D m B hpos n r q k D a hb cw hm T hC hD c b l hbk)
      (gsum_le _ _ q (fun g _ => (Nat.le_trans (pt3 m B n r c b a cw g)
        (Nat.le_of_eq (congrArg (fun v => (jR (fun j => !nzM m (cw g j)) r + 1) * v) (ind_comm _ _))))))

end LibAccPairMany3Count

#print axioms LibAccPairMany3Count.one_le_pairW
#print axioms LibAccPairMany3Count.pair_countW
#print axioms LibAccPairMany3Count.jR_mono
#print axioms LibAccPairMany3Count.cross_nz
#print axioms LibAccPairMany3Count.ind_comm
#print axioms LibAccPairMany3Count.pt3
#print axioms LibAccPairMany3Count.dep3_many
