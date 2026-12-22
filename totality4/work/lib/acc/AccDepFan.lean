import lib.acc.AccDepInd
/-
  lib/acc/AccDepFan.lean — T46 shared library, P vs NP cell 5' (round 420, wall W60: every depth, bounded fan-in).
  If every bottom gate has at most θ nonzero weights, no gate is big (Bth count 0, bth_none), so the 6^s loss of
  AccDepInd disappears; after a block substitution the new bottom gates have at most as many nonzero weights as the
  gates of the first layer (zwires_le), so a fan-in bound on each layer passes down. TrF is the resulting recursion:
  for every D with 2θW ≤ (D+1)n there is K0 with n ≤ 2(D+1)(6uK0+6u) and, if K0 > 0, TrF for the remaining layers
  on K0 inputs under any fan-in bound θ' of the next layer. dep_indF proves it for every depth.
    blt_false, cnt_false, bth_none, trF_mono, dep_indF
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDepFan
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns)
open LibAccDep3Red (bv)
open LibAccDep3Wire (Nm zwires_le)
open LibAccDep3Big (cnt_le_of)
open LibAccDep3Fan (Bth)
open LibAccDep4Red (WzA hbZ zw_le)
open LibAccDepGen (Lay outT red_gen)
open LibAccDepBlk (blk_exist)
open LibAccDepInd (rb dep2_base)

/-- the trade-off with fan-in bounds, by recursion on the layers. -/
def TrF (c u : Nat) : List Lay → Nat → Nat → Nat → Nat → Prop
  | [], _, n, W, _ => ∀ J, c * 2 ^ J ≤ n → 2 * n * J ≤ c * W + n
  | (R, w, _) :: L, r, n, W, θ => ∀ D, 2 * (θ * W) ≤ (D + 1) * n → ∃ K0,
      n ≤ 2 * ((D + 1) * (K0 * (6 * u) + 6 * u)) ∧
      (0 < K0 → ∀ θ', (∀ i, i < rb L r → cX (Nm (w i)) R ≤ θ') →
        TrF c u L r K0 (gsum (fun i => cX (Nm (w i)) R) (rb L r)) θ')

theorem blt_false (θ x : Nat) (h : x ≤ θ) : Nat.blt θ x = false := by
  cases e : Nat.blt θ x with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl θ)

theorem cnt_false : ∀ R, cntS (fun _ => false) R = 0
  | 0 => rfl
  | R + 1 => by
    show cntS (fun _ => false) R + 0 = 0
    rw [Nat.add_zero]
    exact cnt_false R

theorem bth_none (ab : Nat → Nat → Nat) (n θ R : Nat) (h : ∀ t, t < R → cX (Ns ab t) n ≤ θ) :
    cntS (Bth ab n θ) R = 0 := by
  have := cnt_le_of (Bth ab n θ) (fun _ => false) R (fun t ht hb => by
    have e : Nat.blt θ (cX (Ns ab t) n) = false := blt_false θ _ (h t ht)
    have hb' : Nat.blt θ (cX (Ns ab t) n) = true := hb
    rw [e] at hb'
    exact hb')
  rw [cnt_false] at this
  exact Nat.le_zero.mp this

theorem trF_mono (c u : Nat) : ∀ (L : List Lay) (r n W W' θ : Nat), W ≤ W' → TrF c u L r n W θ → TrF c u L r n W' θ
  | [], _, _, _, _, _, hle, h => fun J hJ => Nat.le_trans (h J hJ) (Nat.add_le_add_right (Nat.mul_le_mul_left c hle) _)
  | (_, _, _) :: _, _, _, _, _, _, hle, h => fun D hW =>
    h D (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hle)) hW)

/-- **Every depth, bounded fan-in.** -/
theorem dep_indF (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (u r : Nat) (T : Nat → Bool) (hu0 : 0 < u)
    (hu : md (Q + 1) (6 * u) = md (Q + 1) 1) :
    ∀ (L : List Lay) (n θ : Nat) (ab hb : Nat → Nat → Nat),
      (∀ x, outT T r L (fun t => bv n ab hb t x) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) →
      (∀ t, t < rb L r → cX (Ns ab t) n ≤ θ) →
      TrF (8 * (12 + 2 * Q)) u L r n (gsum (fun t => cX (Ns ab t) n) (rb L r)) θ
  | [], n, _, ab, hb, hc, _ => dep2_base Q h6 u n r ab hb T hc
  | (R, w, h) :: L, n, θ, ab, hb, hc, hf => fun D hW =>
    match blk_exist Q n R r u D θ ab hb ((R, w, h) :: L) T hu0 hu hW hc with
    | ⟨_, n', ab', K0, bl, kt, hc', hn, hb4⟩ =>
      ⟨K0, by
        have e := bth_none ab n θ R hf
        rw [e, Nat.pow_zero, Nat.one_mul] at hn
        exact hn,
       fun hpos θ' hθ' =>
        match hb4 hpos with
        | ⟨hK, hkt, h0, h1⟩ =>
          trF_mono _ u L r K0 _ _ θ' (zw_le n' R (rb L r) K0 ab' hb w bl kt hkt)
            (dep_indF Q h6 u r T hu0 hu L K0 θ' (WzA n' R ab' hb w bl kt) (hbZ R hb w h)
              (red_gen Q n' R r K0 ab' hb w h L T bl kt hc' hK hkt h0 h1)
              (fun i1 hi1 => Nat.le_trans (zwires_le n' R K0 ab' hb w (fun _ _ => 0) bl kt hkt i1) (hθ' i1 hi1)))⟩

end LibAccDepFan

#print axioms LibAccDepFan.blt_false
#print axioms LibAccDepFan.cnt_false
#print axioms LibAccDepFan.bth_none
#print axioms LibAccDepFan.trF_mono
#print axioms LibAccDepFan.dep_indF
