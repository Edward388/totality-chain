import lib.acc.AccDep2Sep
import lib.acc.AccMod2Affine
/-
  lib/acc/AccBlockSub.lean — T46 shared library, P vs NP cell 5' (round 387, wall W60/depth 3: block substitution).
  A block map bl (bl j = 0: input j fixed to 0; bl j = k + 1: input j copies the new variable z_k) turns a form a on
  n inputs into the form of column sums colsum a bl n on the K new variables (sw_sub). If every block has column sum
  0 mod m, the form is 0 mod m on every substituted input (md_sub_zero); a form mod m depends only on its
  coefficients mod m (md_sw_congr). Used to make bad bottom gates of a depth-3 circuit constant.
    sw_addc, sw_ind, sw_sub, md_sw_zero, md_sub_zero, md_sw_congr, md_sub_congr
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccBlockSub
open LibMod
open LibAccMod2Affine (sw beq_ne)
open LibAccDep2Sep (gsum)

/-- substituted input. -/
def sub (bl : Nat → Nat) (z : Nat → Bool) (j : Nat) : Bool := cond (Nat.beq (bl j) 0) false (z (Nat.pred (bl j)))

/-- column sum of block k. -/
def colsum (a : Nat → Nat) (bl : Nat → Nat) (n k : Nat) : Nat := gsum (fun j => cond (Nat.beq (bl j) (k + 1)) (a j) 0) n

theorem sw_addc (a c : Nat → Nat) (z : Nat → Bool) : ∀ K, sw (fun k => a k + c k) z K = sw a z K + sw c z K
  | 0 => rfl
  | K + 1 => by
    show sw (fun k => a k + c k) z K + cond (z K) (a K + c K) 0 = sw a z K + cond (z K) (a K) 0 + (sw c z K + cond (z K) (c K) 0)
    rw [sw_addc a c z K]
    generalize sw a z K = A
    generalize sw c z K = B
    cases z K
    · rfl
    · show A + B + (a K + c K) = A + a K + (B + c K)
      lib_nat

theorem sw_zero (z : Nat → Bool) : ∀ K, sw (fun _ => 0) z K = 0
  | 0 => rfl
  | K + 1 => by
    show sw (fun _ => 0) z K + cond (z K) 0 0 = 0
    rw [sw_zero z K]; cases z K <;> rfl

/-- a single nonzero coefficient. -/
theorem sw_ind (z : Nat → Bool) (w k0 : Nat) : ∀ K, k0 < K →
    sw (fun k => cond (Nat.beq (k0 + 1) (k + 1)) w 0) z K = cond (z k0) w 0
  | 0, h => absurd h (Nat.not_lt_zero k0)
  | K + 1, h => by
    show sw (fun k => cond (Nat.beq (k0 + 1) (k + 1)) w 0) z K + cond (z K) (cond (Nat.beq (k0 + 1) (K + 1)) w 0) 0
      = cond (z k0) w 0
    match Nat.lt_or_ge k0 K with
    | .inl l =>
      rw [sw_ind z w k0 K l, beq_ne (fun e => Nat.ne_of_lt l (Nat.succ.inj e))]
      cases z K <;> exact Nat.add_zero _
    | .inr g =>
      have e : k0 = K := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      subst e
      have z0 : sw (fun k => cond (Nat.beq (k0 + 1) (k + 1)) w 0) z k0 = 0 := by
        have zz : ∀ t, t ≤ k0 → sw (fun k => cond (Nat.beq (k0 + 1) (k + 1)) w 0) z t = 0 := by
          intro t
          induction t with
          | zero => intro _; rfl
          | succ t ih =>
            intro ht
            show sw (fun k => cond (Nat.beq (k0 + 1) (k + 1)) w 0) z t + cond (z t) (cond (Nat.beq (k0 + 1) (t + 1)) w 0) 0 = 0
            rw [ih (Nat.le_of_succ_le ht), beq_ne (k := k0 + 1) (t := t + 1) (fun e => Nat.ne_of_gt ht (Nat.succ.inj e))]
            cases z t <;> rfl
        exact zz k0 (Nat.le_refl k0)
      rw [z0, beq_self]
      exact Nat.zero_add _

/-- **Substitution identity.** -/
theorem sw_sub (a : Nat → Nat) (bl : Nat → Nat) (z : Nat → Bool) (K : Nat) :
    ∀ n, (∀ j, j < n → bl j ≤ K) → sw a (sub bl z) n = sw (fun k => colsum a bl n k) z K
  | 0, _ => (sw_zero z K).symm
  | n + 1, h => by
    show sw a (sub bl z) n + cond (sub bl z n) (a n) 0
      = sw (fun k => colsum a bl n k + cond (Nat.beq (bl n) (k + 1)) (a n) 0) z K
    rw [sw_addc, sw_sub a bl z K n (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))]
    have hb := h n (Nat.lt_succ_self n)
    cases e : bl n with
    | zero =>
      show _ + cond (cond (Nat.beq (bl n) 0) false (z (Nat.pred (bl n)))) (a n) 0 = _ + sw (fun k => cond (Nat.beq 0 (k + 1)) (a n) 0) z K
      rw [e]
      have : sw (fun k => cond (Nat.beq 0 (k + 1)) (a n) 0) z K = sw (fun _ => 0) z K := rfl
      rw [this, sw_zero]
      rfl
    | succ k0 =>
      show _ + cond (cond (Nat.beq (bl n) 0) false (z (Nat.pred (bl n)))) (a n) 0 = _ + sw (fun k => cond (Nat.beq (k0 + 1) (k + 1)) (a n) 0) z K
      rw [e, sw_ind z (a n) k0 K (by rw [e] at hb; exact hb)]
      rfl

theorem md_sw_zero (m : Nat) (hm : 0 < m) (c : Nat → Nat) (z : Nat → Bool) : ∀ K, (∀ k, k < K → md m (c k) = 0) →
    md m (sw c z K) = 0
  | 0, _ => md_of_lt hm hm
  | K + 1, h => by
    show md m (sw c z K + cond (z K) (c K) 0) = 0
    rw [md_add hm, md_sw_zero m hm c z K (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self K)))]
    cases z K
    · exact md_of_lt hm hm
    · show md m (0 + md m (c K)) = 0
      rw [h K (Nat.lt_succ_self K)]
      exact md_of_lt hm hm

/-- **Zero block sums make the form vanish.** -/
theorem md_sub_zero (m : Nat) (hm : 0 < m) (a : Nat → Nat) (bl : Nat → Nat) (n K : Nat) (hK : ∀ j, j < n → bl j ≤ K)
    (h0 : ∀ k, k < K → md m (colsum a bl n k) = 0) (z : Nat → Bool) : md m (sw a (sub bl z) n) = 0 := by
  rw [sw_sub a bl z K n hK]
  exact md_sw_zero m hm _ z K h0

theorem md_sw_congr (m : Nat) (hm : 0 < m) (c c' : Nat → Nat) (z : Nat → Bool) : ∀ K,
    (∀ k, k < K → md m (c k) = md m (c' k)) → md m (sw c z K) = md m (sw c' z K)
  | 0, _ => rfl
  | K + 1, h => by
    show md m (sw c z K + cond (z K) (c K) 0) = md m (sw c' z K + cond (z K) (c' K) 0)
    rw [md_add hm, md_add hm (sw c' z K), md_sw_congr m hm c c' z K (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self K)))]
    cases z K
    · rfl
    · show md m (md m (sw c' z K) + md m (c K)) = md m (md m (sw c' z K) + md m (c' K))
      rw [h K (Nat.lt_succ_self K)]

/-- **Block sizes ≡ 1 mod m turn the count into the count of the new variables.** -/
theorem md_sub_congr (m : Nat) (hm : 0 < m) (bl : Nat → Nat) (n K : Nat) (hK : ∀ j, j < n → bl j ≤ K)
    (h1 : ∀ k, k < K → md m (colsum (fun _ => 1) bl n k) = md m 1) (z : Nat → Bool) :
    md m (sw (fun _ => 1) (sub bl z) n) = md m (sw (fun _ => 1) z K) := by
  rw [sw_sub _ bl z K n hK]
  exact md_sw_congr m hm _ _ z K h1

end LibAccBlockSub

#print axioms LibAccBlockSub.sw_addc
#print axioms LibAccBlockSub.sw_zero
#print axioms LibAccBlockSub.sw_ind
#print axioms LibAccBlockSub.sw_sub
#print axioms LibAccBlockSub.md_sw_zero
#print axioms LibAccBlockSub.md_sub_zero
#print axioms LibAccBlockSub.md_sw_congr
#print axioms LibAccBlockSub.md_sub_congr
