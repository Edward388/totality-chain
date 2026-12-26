import lib.acc.AccBlockSub
import lib.acc.AccHashSum
/-
  lib/acc/AccMidRed.lean — T46 shared library, P vs NP cell 5' (round 390, wall W60/depth 3: middle-layer reduction).
  If every bottom gate is, on substituted inputs, a single-variable function cond (z (kt t)) (u t) (v t), then the
  middle MOD_6 sum of weights w t times bottom values is, mod 6, a constant plus a form in z whose coefficient at z_k
  is the sum of w t (u t + 5 v t) over the bottom gates reading z_k (mid_red). A bottom form whose block column sums
  vanish mod 6 except at block k0 is such a single-variable function (bottom_single).
    md_gsum_congr, term_split, sw_gsum, mid_red, bottom_single
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccMidRed
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum)
open LibAccHashSum (gsum_add)
open LibAccBlockSub (sub colsum sw_sub md_sw_congr sw_ind)

theorem md_gsum_congr (m : Nat) (hm : 0 < m) (f g : Nat → Nat) : ∀ R, (∀ t, t < R → md m (f t) = md m (g t)) →
    md m (gsum f R) = md m (gsum g R)
  | 0, _ => rfl
  | R + 1, h => by
    show md m (gsum f R + f R) = md m (gsum g R + g R)
    rw [md_add hm, md_add hm (gsum g R), md_gsum_congr m hm f g R (fun t ht => h t (Nat.lt_trans ht (Nat.lt_succ_self R))),
      h R (Nat.lt_succ_self R)]

theorem term_split (w u v : Nat) (b : Bool) :
    md 6 (w * cond b u v) = md 6 (w * v + cond b (w * (u + 5 * v)) 0) := by
  cases b
  · show md 6 (w * v) = md 6 (w * v + 0)
    rfl
  · show md 6 (w * u) = md 6 (w * v + w * (u + 5 * v))
    rw [show w * v + w * (u + 5 * v) = w * u + 6 * (w * v) by lib_nat, md_add_mul (by decide : 0 < 6)]

theorem sw_gsum (c : Nat → Nat) (x : Nat → Bool) : ∀ R, sw c x R = gsum (fun t => cond (x t) (c t) 0) R
  | 0 => rfl
  | R + 1 => by
    show sw c x R + cond (x R) (c R) 0 = gsum (fun t => cond (x t) (c t) 0) R + cond (x R) (c R) 0
    rw [sw_gsum c x R]

/-- **Middle-layer reduction.** -/
theorem mid_red (w u v kt : Nat → Nat) (z : Nat → Bool) (R K : Nat) (hk : ∀ t, t < R → kt t < K) :
    md 6 (gsum (fun t => w t * cond (z (kt t)) (u t) (v t)) R)
      = md 6 (gsum (fun t => w t * v t) R + sw (colsum (fun t => w t * (u t + 5 * v t)) (fun t => kt t + 1) R) z K) := by
  rw [md_gsum_congr 6 (by decide) _ (fun t => w t * v t + cond (z (kt t)) (w t * (u t + 5 * v t)) 0) R
      (fun t _ => term_split (w t) (u t) (v t) (z (kt t))),
    gsum_add, ← sw_sub (fun t => w t * (u t + 5 * v t)) (fun t => kt t + 1) z K R (fun t ht => hk t ht),
    sw_gsum]
  rfl

/-- **A bottom form with one live block is a single-variable function mod 6.** -/
theorem bottom_single (a : Nat → Nat) (bl : Nat → Nat) (n K k0 : Nat) (hK : ∀ j, j < n → bl j ≤ K) (hk0 : k0 < K)
    (h0 : ∀ k, k < K → k ≠ k0 → md 6 (colsum a bl n k) = 0) (z : Nat → Bool) :
    md 6 (sw a (sub bl z) n) = md 6 (cond (z k0) (colsum a bl n k0) 0) := by
  rw [sw_sub a bl z K n hK, ← sw_ind z (colsum a bl n k0) k0 K hk0]
  apply md_sw_congr 6 (by decide) _ _ z K
  intro k hk
  match Nat.decEq k k0 with
  | isTrue e =>
    rw [e]
    show md 6 (colsum a bl n k0) = md 6 (cond (Nat.beq (k0 + 1) (k0 + 1)) (colsum a bl n k0) 0)
    rw [beq_self]; rfl
  | isFalse ne =>
    rw [h0 k hk ne]
    show 0 = md 6 (cond (Nat.beq (k0 + 1) (k + 1)) (colsum a bl n k0) 0)
    rw [LibAccMod2Affine.beq_ne (fun e => ne (Nat.succ.inj e).symm)]
    exact (md_of_lt (by decide) (by decide : 0 < 6)).symm

end LibAccMidRed

#print axioms LibAccMidRed.md_gsum_congr
#print axioms LibAccMidRed.term_split
#print axioms LibAccMidRed.sw_gsum
#print axioms LibAccMidRed.mid_red
#print axioms LibAccMidRed.bottom_single
