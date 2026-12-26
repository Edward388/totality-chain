/-
  lib/acc/AccW66Blocks.lean — T46 shared library, P vs NP cell 5' (round 1313, unit bound from a family of blocks).
  w66_blocks: blocks B beta (sets of inputs below n, pairwise disjoint, at most S inputs each) such that the blocks
  B (W j + C) (j < m, C < W = 2k+1) have odd size and weight sum 0 mod 2 at every large gate give the unit bound
  m (t+1) <= sumDeg G ps + 11 (t D + 2)(t + 1) for the depth-2 MOD_6 circuit computing the second count bit.
  The placement posB puts the p-th element of the block (supp, descending) in slot p of its window and pads the
  remaining slots with n + i; it is injective, and AccUnitW66S.w66_unitsS applies. slot_sum, sL_supp turn window sums
  into block sums. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitW66S
import lib.acc.AccF2Shrink
namespace LibAccW66Blocks
open LibMod (md dv)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (Nodup LtL)
open LibAccUnitMk (Inj)
open LibAccUnitBlk (nthW)
open LibAccIndepGreedy (FanL sumDeg)
open LibAccF2Shrink (supp nthD cntX supp_all supp_desc len_supp nth_all nth_inj)
open LibAccF2Dep (sumN_congr)

def sl (p l : Nat) : Bool := Nat.ble (p + 1) l

def sL (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: l => f a + sL f l

theorem sumN_shift (g : Nat → Nat) : ∀ n : Nat, sumN g (n + 1) = g 0 + sumN (fun p => g (p + 1)) n
  | 0 => by show 0 + g 0 = g 0 + 0; rw [Nat.zero_add, Nat.add_zero]
  | n + 1 => by
    show sumN g (n + 1) + g (n + 1) = g 0 + (sumN (fun p => g (p + 1)) n + g (n + 1))
    rw [sumN_shift g n, Nat.add_assoc]

theorem sumN_zero (g : Nat → Nat) (h : ∀ p, g p = 0) : ∀ n : Nat, sumN g n = 0
  | 0 => rfl
  | n + 1 => by show sumN g n + g n = 0; rw [sumN_zero g h n, h n]

theorem slot_sum (f : Nat → Nat) : ∀ (L : List Nat) (S : Nat), L.length ≤ S →
    sumN (fun p => cond (sl p L.length) 1 0 * f (nthD L p)) S = sL f L
  | [], S, _ => sumN_zero _ (fun p => by show cond (Nat.ble (p + 1) 0) 1 0 * _ = 0; rw [show Nat.ble (p + 1) 0 = false from rfl]; exact Nat.zero_mul _) S
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a :: l, S + 1, h => by
    rw [sumN_shift]
    show cond (sl 0 (l.length + 1)) 1 0 * f a + sumN (fun p => cond (sl (p + 1) (l.length + 1)) 1 0 * f (nthD l p)) S = f a + sL f l
    have ih := slot_sum f l S (Nat.le_of_succ_le_succ h)
    show cond (sl 0 (l.length + 1)) 1 0 * f a + sumN (fun p => cond (sl p l.length) 1 0 * f (nthD l p)) S = f a + sL f l
    rw [ih]
    show 1 * f a + sL f l = f a + sL f l
    rw [Nat.one_mul]

theorem sL_supp (f : Nat → Nat) (x : Nat → Bool) : ∀ n : Nat, sL f (supp x n) = sumN (fun q => cond (x q) 1 0 * f q) n
  | 0 => rfl
  | n + 1 => by
    show sL f (cond (x n) (n :: supp x n) (supp x n)) = sumN (fun q => cond (x q) 1 0 * f q) n + cond (x n) 1 0 * f n
    cases x n
    · show sL f (supp x n) = _ + 0 * f n; rw [Nat.zero_mul, Nat.add_zero, sL_supp f x n]
    · show f n + sL f (supp x n) = _ + 1 * f n; rw [Nat.one_mul, sL_supp f x n, Nat.add_comm]

theorem sumN_congr_lt (f g : Nat → Nat) : ∀ S : Nat, (∀ p, p < S → f p = g p) → sumN f S = sumN g S
  | 0, _ => rfl
  | S + 1, h => by
    show sumN f S + f S = sumN g S + g S
    rw [sumN_congr_lt f g S (fun p hp => h p (Nat.lt_succ_of_lt hp)), h S (Nat.lt_succ_self S)]

def posB (n S : Nat) (B : Nat → Nat → Bool) (i : Nat) : Nat :=
  cond (sl (md S i) (supp (B (dv S i)) n).length) (nthD (supp (B (dv S i)) n) (md S i)) (n + i)

def bkB (n W : Nat) (B : Nat → Nat → Bool) (j C p : Nat) : Nat := cond (sl p (supp (B (W * j + C)) n).length) 1 0

theorem sl_lt (p l : Nat) (h : sl p l = true) : p < l := Nat.le_of_ble_eq_true h

theorem posB_real (n S : Nat) (B : Nat → Nat → Bool) (i : Nat) (h : sl (md S i) (supp (B (dv S i)) n).length = true) :
    posB n S B i = nthD (supp (B (dv S i)) n) (md S i) ∧ posB n S B i < n ∧ B (dv S i) (posB n S B i) = true := by
  have e : posB n S B i = nthD (supp (B (dv S i)) n) (md S i) := by unfold posB; rw [h]; rfl
  have a := nth_all (supp (B (dv S i)) n) (md S i) (supp_all (B (dv S i)) n) (sl_lt _ _ h)
  rw [e]; exact ⟨rfl, a.1, a.2⟩

theorem posB_fake (n S : Nat) (B : Nat → Nat → Bool) (i : Nat) (h : sl (md S i) (supp (B (dv S i)) n).length = false) :
    posB n S B i = n + i := by unfold posB; rw [h]; rfl

theorem add_cancel (b c : Nat) : ∀ a : Nat, a + b = a + c → b = c
  | 0, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, h => add_cancel b c a (Nat.succ.inj (by rw [← Nat.succ_add, ← Nat.succ_add]; exact h))

theorem posB_inj (n S : Nat) (B : Nat → Nat → Bool)
    (hdisj : ∀ b b' q, b ≠ b' → B b q = true → B b' q = false) (M : Nat) : Inj (posB n S B) M := by
  intro i i' _ _ e
  cases h1 : sl (md S i) (supp (B (dv S i)) n).length <;> cases h2 : sl (md S i') (supp (B (dv S i')) n).length
  · rw [posB_fake n S B i h1, posB_fake n S B i' h2] at e; exact add_cancel _ _ n e
  · have r := posB_real n S B i' h2
    rw [posB_fake n S B i h1] at e
    exact absurd (e ▸ r.2.1) (Nat.not_lt_of_le (Nat.le_add_right n i))
  · have r := posB_real n S B i h1
    rw [posB_fake n S B i' h2] at e
    exact absurd (e.symm ▸ r.2.1) (Nat.not_lt_of_le (Nat.le_add_right n i'))
  · have r := posB_real n S B i h1
    have r' := posB_real n S B i' h2
    cases Nat.decEq (dv S i) (dv S i') with
    | isFalse hne =>
      have z := hdisj _ _ _ hne r.2.2
      rw [e, r'.2.2] at z; exact Bool.noConfusion z
    | isTrue heq =>
      rw [r.1, r'.1] at e
      have hl : md S i < (supp (B (dv S i)) n).length := sl_lt _ _ h1
      have hl' : md S i' < (supp (B (dv S i)) n).length := by rw [heq]; exact sl_lt _ _ h2
      rw [← heq] at e
      have hm := nth_inj _ (supp_desc (B (dv S i)) n) _ _ hl hl' e
      rw [LibMod.spec S i, LibMod.spec S i', heq, hm]

theorem idx_eq (S W j C p : Nat) : S * W * j + (S * C + p) = S * (W * j + C) + p := by lib_nat

/-- **w66_blocks.** -/
theorem w66_blocks (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G)
    (S m : Nat) (hS : 0 < S) (B : Nat → Nat → Bool)
    (hdisj : ∀ b b' q, b ≠ b' → B b q = true → B b' q = false)
    (hcard : ∀ b, cntX (B b) n ≤ S)
    (hz : ∀ j C t, j < m → C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun q => cond (B ((2 * L.length + 1) * j + C) q) 1 0 * wAt (nthW L t) q) n) = 0)
    (ho : ∀ j C, j < m → C < 2 * L.length + 1 → md 2 (cntX (B ((2 * L.length + 1) * j + C)) n) = 1) :
    ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧
      ∀ t : Nat, m * (t + 1) ≤ sumDeg G ps + 11 * (t * D + 2) * (t + 1) := by
  let W := 2 * L.length + 1
  have hlen : ∀ b, (supp (B b) n).length ≤ S := fun b => by rw [len_supp]; exact hcard b
  have hslot : ∀ j C p, p < S → posB n S B (S * W * j + (S * C + p)) =
      cond (sl p (supp (B (W * j + C)) n).length) (nthD (supp (B (W * j + C)) n) p) (n + (S * W * j + (S * C + p))) := by
    intro j C p hp
    unfold posB
    rw [idx_eq, LibAccBlkSum.blk_md S _ p hp, LibAccBlkSum.blk_dv S _ p hp]
  refine LibAccUnitW66S.w66_unitsS n L G psi hc x hx D hfan S m (posB n S B) (posB_inj n S B hdisj _)
    (bkB n W B) (fun j C p => by unfold bkB; cases sl p _ <;> first | exact Nat.zero_le 1 | exact Nat.le_refl 1)
    (fun j C t hj hC ht => ?_) (fun j C hj hC => ?_) (fun j i hj hi hb0 => ?_)
  · have e : sumN (fun p => bkB n W B j C p * wAt (nthW L t) (posB n S B (S * (2 * L.length + 1) * j + (S * C + p)))) S =
        sumN (fun p => cond (sl p (supp (B (W * j + C)) n).length) 1 0 * wAt (nthW L t) (nthD (supp (B (W * j + C)) n) p)) S := by
      refine sumN_congr_lt _ _ S (fun p hp => ?_)
      show cond (sl p (supp (B (W * j + C)) n).length) 1 0 * wAt (nthW L t) (posB n S B (S * W * j + (S * C + p))) = _
      rw [hslot j C p hp]
      cases sl p (supp (B (W * j + C)) n).length
      · show 0 * _ = 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
      · rfl
    rw [e, slot_sum _ _ S (hlen _), sL_supp]
    exact hz j C t hj hC ht
  · have e : sumN (bkB n W B j C) S = sumN (fun p => cond (sl p (supp (B (W * j + C)) n).length) 1 0 * (fun _ => 1) (nthD (supp (B (W * j + C)) n) p)) S :=
      sumN_congr _ _ (fun p => (Nat.mul_one _).symm) S
    rw [e, slot_sum (fun _ => 1) _ S (hlen _), sL_supp]
    have := ho j C hj hC
    unfold cntX at this
    rw [sumN_congr _ (fun q => cond (B (W * j + C) q) 1 0) (fun q => Nat.mul_one _) n]
    exact this
  · have hmd : md S i < S := LibMod.md_lt hS i
    have hi2 : S * W * j + i = S * W * j + (S * dv S i + md S i) := by rw [← LibMod.spec S i]
    rw [hi2, hslot j (dv S i) (md S i) hmd]
    have hb1 : sl (md S i) (supp (B (W * j + dv S i)) n).length = true := by
      cases e : sl (md S i) (supp (B (W * j + dv S i)) n).length
      · exact absurd (show bkB n W B j (dv S i) (md S i) = 0 by unfold bkB; rw [e]; rfl) hb0
      · rfl
    rw [hb1]
    exact (nth_all _ _ (supp_all (B (W * j + dv S i)) n) (sl_lt _ _ hb1)).1

end LibAccW66Blocks

#print axioms LibAccW66Blocks.sumN_shift
#print axioms LibAccW66Blocks.sumN_zero
#print axioms LibAccW66Blocks.slot_sum
#print axioms LibAccW66Blocks.sL_supp
#print axioms LibAccW66Blocks.sumN_congr_lt
#print axioms LibAccW66Blocks.sl_lt
#print axioms LibAccW66Blocks.posB_real
#print axioms LibAccW66Blocks.posB_fake
#print axioms LibAccW66Blocks.add_cancel
#print axioms LibAccW66Blocks.posB_inj
#print axioms LibAccW66Blocks.idx_eq
#print axioms LibAccW66Blocks.w66_blocks
