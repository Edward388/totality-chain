import lib.acc.AccDep3Red
/-
  lib/acc/AccDep3Wire.lean — T46 shared library, P vs NP cell 5' (round 393, wall W60/depth 3: z-wires vs middle wires).
  In the reduced circuit Gz, the coefficient of z_k in middle gate i is a sum over the bottom gates reading block k of
  wm i t times a value, so it vanishes mod 6 unless some such t has wm i t ≢ 0 (wz_ind); summing over k, the z-wires
  of gate i are at most its middle wires cX (Nm (wm i)) R (wz_le, zwires_le). With AccDep3Red.red_modq this gives the
  depth-3 bound in terms of middle wires only (dep3_mid).
    gsum_eq0, ind_and, wz_ind, wz_le, zwires_le, dep3_mid
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Wire
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashSum (gsum_swap gsum_pt)
open LibAccHashAvg (cX gsum_le gsum_zero)
open LibAccBlockSub (colsum)
open LibAccMidRed (md_gsum_congr)
open LibAccMixSub (supp)
open LibAccDep3Red (mv Gz Wz)

def Nm (w : Nat → Nat) (t : Nat) : Bool := !(Nat.beq (md 6 (w t)) 0)

theorem gsum_eq0 (f : Nat → Nat) : ∀ R, gsum f R = 0 → ∀ t, t < R → f t = 0
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | R + 1, h, t, ht => by
    have h' : gsum f R + f R = 0 := h
    have a : gsum f R = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ (f R)) (Nat.le_of_eq h')) (Nat.zero_le _)
    have b : f R = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left (f R) _) (Nat.le_of_eq h')) (Nat.zero_le _)
    match Nat.lt_or_ge t R with
    | .inl l => exact gsum_eq0 f R a t l
    | .inr g =>
      have e : t = R := Nat.le_antisymm (Nat.le_of_lt_succ ht) g
      rw [e]; exact b

theorem ind_and (b c : Bool) : ind (b && c) = cond b (ind c) 0 := by cases b <;> rfl

theorem wz_ind (c w kt : Nat → Nat) (R k : Nat) (hc : ∀ t, md 6 (w t) = 0 → md 6 (c t) = 0) :
    ind (!(Nat.beq (md 6 (colsum c (fun t => kt t + 1) R k)) 0)) ≤ gsum (fun t => ind (Nat.beq (kt t) k && Nm w t)) R := by
  match Nat.decEq (gsum (fun t => ind (Nat.beq (kt t) k && Nm w t)) R) 0 with
  | isTrue h0 =>
    have z : md 6 (colsum c (fun t => kt t + 1) R k) = 0 := by
      show md 6 (gsum (fun t => cond (Nat.beq (kt t + 1) (k + 1)) (c t) 0) R) = 0
      rw [md_gsum_congr 6 (by decide) _ (fun _ => 0) R (fun t ht => by
        have e := gsum_eq0 _ R h0 t ht
        show md 6 (cond (Nat.beq (kt t) k) (c t) 0) = md 6 0
        cases hb : Nat.beq (kt t) k
        · rfl
        · rw [hb] at e
          cases hn : Nm w t
          · have w0 : md 6 (w t) = 0 := by
              have q : (!(Nat.beq (md 6 (w t)) 0)) = false := hn
              cases q2 : Nat.beq (md 6 (w t)) 0
              · rw [q2] at q; exact absurd q (fun z => Bool.noConfusion z)
              · exact Nat.eq_of_beq_eq_true q2
            show md 6 (c t) = md 6 0
            rw [hc t w0]; rfl
          · rw [hn] at e; exact absurd e (by decide)), gsum_zero]
      rfl
    rw [z]
    exact Nat.zero_le _
  | isFalse h =>
    exact Nat.le_trans (LibAccScaleSum.ind_le_one _) (Nat.pos_of_ne_zero h)

theorem wz_le (c w kt : Nat → Nat) (R K : Nat) (hkt : ∀ t, t < R → kt t < K)
    (hc : ∀ t, md 6 (w t) = 0 → md 6 (c t) = 0) :
    cX (fun k => !(Nat.beq (md 6 (colsum c (fun t => kt t + 1) R k)) 0)) K ≤ cX (Nm w) R := by
  refine Nat.le_trans (gsum_le _ (fun k => gsum (fun t => ind (Nat.beq (kt t) k && Nm w t)) R) K
    (fun k _ => wz_ind c w kt R k hc)) (Nat.le_of_eq ?_)
  rw [gsum_swap (fun k t => ind (Nat.beq (kt t) k && Nm w t)) R K]
  apply gsum_congr
  intro t ht
  rw [gsum_congr _ (fun k => cond (Nat.beq (kt t) k) ((fun _ => ind (Nm w t)) k) 0) K (fun k _ => ind_and _ _),
    gsum_pt (fun _ => ind (Nm w t)) (kt t) K (hkt t ht)]

/-- **z-wires of a reduced middle gate are at most its middle wires.** -/
theorem zwires_le (n R K : Nat) (ab hb wm hm : Nat → Nat → Nat) (bl kt : Nat → Nat) (hkt : ∀ t, t < R → kt t < K)
    (i : Nat) : cX (supp (Gz n R ab hb wm hm bl kt i)) K ≤ cX (Nm (wm i)) R :=
  wz_le _ (wm i) kt R K hkt (fun t w0 => by
    rw [← md_mul_l (by decide : 0 < 6), w0]
    rw [Nat.zero_mul]
    exact md_of_lt (by decide) (by decide : 0 < 6))

/-- **Depth-3 bound in middle wires.** -/
theorem dep3_mid (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r m : Nat) (ab hb wm hm : Nat → Nat → Nat) (T : Nat → Bool)
    (bl kt : Nat → Nat) (J : Nat) (hJ : 8 * (12 + 2 * Q) * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (hK : ∀ j, j < n → bl j ≤ m + 1) (hkt : ∀ t, t < R → kt t < m + 1)
    (h0 : ∀ t, t < R → ∀ k, k < m + 1 → k ≠ kt t → md 6 (colsum (ab t) bl n k) = 0)
    (h1 : ∀ k, k < m + 1 → md (Q + 1) (colsum (fun _ => 1) bl n k) = md (Q + 1) 1) :
    2 * (m + 1) * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + (m + 1) :=
  Nat.le_trans (LibAccDep3Red.red_modq Q h6 n R r m ab hb wm hm T bl kt J hJ hc hK hkt h0 h1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (gsum_le _ _ r (fun i _ => zwires_le n R (m + 1) ab hb wm hm bl kt hkt i))) _)

end LibAccDep3Wire

#print axioms LibAccDep3Wire.gsum_eq0
#print axioms LibAccDep3Wire.ind_and
#print axioms LibAccDep3Wire.wz_ind
#print axioms LibAccDep3Wire.wz_le
#print axioms LibAccDep3Wire.zwires_le
#print axioms LibAccDep3Wire.dep3_mid
