/-
  lib/acc/AccSelSum.lean — T46 shared library, P vs NP cell 5' (round 738). **Counting tools for the top-degree
  partner argument.** (1) sub_eq: if P is contained in Q on [0, n) and |Q| <= |P| there, then P = Q on [0, n).
  (2) len_le_sz: a duplicate-free list of inputs < n all in P has length at most |P|. (3) inj_sum: if g i (i < q) are
  pairwise distinct indices < r with d <= w (g i), then q * d <= sum over x < r of w x.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubPeriod
namespace LibAccSelSum
set_option autoImplicit false
open LibAccDep2Sep (gsum)
open LibAccFacetCount (cntS)
open LibAccFacetList (memB nd cntL cnt_split Pm)
open LibAccMod3Gates (sz)
open LibAccDegCancel (allB allB_mem)

theorem cnt_mono (P Q : Nat → Bool) (y : Nat → Bool) : ∀ n, (∀ j, j < n → P j = true → Q j = true) →
    cntS P y n ≤ cntS Q y n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    show cntS P y n + cond (P n && y n) 1 0 ≤ cntS Q y n + cond (Q n && y n) 1 0
    have ih := cnt_mono P Q y n (fun j hj => h j (Nat.lt_succ_of_lt hj))
    cases a : P n
    · exact Nat.add_le_add ih (Nat.zero_le _)
    · rw [h n (Nat.lt_succ_self n) a]; exact Nat.add_le_add_right ih _

/-- **Contained and not larger means equal.** -/
theorem sub_eq (P Q : Nat → Bool) : ∀ n, (∀ j, j < n → P j = true → Q j = true) → sz Q n ≤ sz P n →
    ∀ j, j < n → P j = Q j
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, hs, j, hj => by
    have h' : ∀ j, j < n → P j = true → Q j = true := fun j hj => h j (Nat.lt_succ_of_lt hj)
    have mono := cnt_mono P Q (fun _ => true) n h'
    have hs' : cntS Q (fun _ => true) n + cond (Q n && true) 1 0 ≤ cntS P (fun _ => true) n + cond (P n && true) 1 0 := hs
    have key : sz Q n ≤ sz P n ∧ P n = Q n := by
      cases a : P n
      · cases b : Q n
        · rw [a, b] at hs'; exact ⟨hs', rfl⟩
        · rw [a, b] at hs'
          exact absurd (Nat.le_trans hs' mono) (Nat.not_succ_le_self _)
      · rw [h n (Nat.lt_succ_self n) a] at hs' ⊢
        rw [a] at hs'
        exact ⟨Nat.le_of_succ_le_succ hs', rfl⟩
    cases Nat.lt_or_ge j n with
    | inl hl => exact sub_eq P Q n h' key.1 j hl
    | inr hg =>
      have e : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) hg
      rw [e]; exact key.2

theorem cntL_true : ∀ L : List Nat, cntL L (fun _ => true) = L.length
  | [] => rfl
  | _ :: L => by
    show 1 + cntL L (fun _ => true) = L.length + 1
    rw [cntL_true L, Nat.add_comm]

/-- **A duplicate-free list inside P is no longer than |P|.** -/
theorem len_le_sz (P : Nat → Bool) (n : Nat) (L : List Nat) (hnd : nd L = true)
    (hm : ∀ j, memB L j = true → j < n) (hin : allB L P = true) : L.length ≤ sz P n := by
  have e := cnt_split (fun _ => true) n L P hnd (fun j hj => ⟨allB_mem P L hin j hj, hm j hj⟩)
  show L.length ≤ cntS P (fun _ => true) n
  rw [e, cntL_true]
  exact Nat.le_add_left _ _

def zat (w : Nat → Nat) (x : Nat) : Nat → Nat := fun y => cond (Nat.beq y x) 0 (w y)

theorem gsum_zat (w : Nat → Nat) (x : Nat) : ∀ r, x < r → gsum w r = gsum (zat w x) r + w x
  | 0, h => absurd h (Nat.not_lt_zero x)
  | r + 1, h => by
    show gsum w r + w r = gsum (zat w x) r + cond (Nat.beq r x) 0 (w r) + w x
    cases Nat.lt_or_ge x r with
    | inl hl =>
      rw [gsum_zat w x r hl, LibAccMod2Affine.beq_ne (Nat.ne_of_gt hl)]
      show gsum (zat w x) r + w x + w r = gsum (zat w x) r + w r + w x
      rw [Nat.add_right_comm]
    | inr hg =>
      have e : x = r := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [← e, LibMod.beq_self]
      have z : ∀ m, m ≤ x → gsum (zat w x) m = gsum w m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro hm
          show gsum (zat w x) m + cond (Nat.beq m x) 0 (w m) = gsum w m + w m
          rw [ih (Nat.le_of_succ_le hm), LibAccMod2Affine.beq_ne (Nat.ne_of_lt (Nat.lt_of_succ_le hm))]
          rfl
      rw [z x (Nat.le_refl x)]
      rfl

/-- **Distinct selected indices: the sum is at least q * d.** -/
theorem inj_sum (r d : Nat) (g : Nat → Nat) : ∀ (q : Nat) (w : Nat → Nat), (∀ i, i < q → g i < r) →
    (∀ i j, i < q → j < q → g i = g j → i = j) → (∀ i, i < q → d ≤ w (g i)) → q * d ≤ gsum w r
  | 0, _, _, _, _ => by rw [Nat.zero_mul]; exact Nat.zero_le _
  | q + 1, w, hr, hi, hd => by
    have ih := inj_sum r d g q (zat w (g q)) (fun i h => hr i (Nat.lt_succ_of_lt h))
      (fun i j a b e => hi i j (Nat.lt_succ_of_lt a) (Nat.lt_succ_of_lt b) e)
      (fun i h => by
        show d ≤ cond (Nat.beq (g i) (g q)) 0 (w (g i))
        rw [LibAccMod2Affine.beq_ne (fun e => Nat.ne_of_lt h (hi i q (Nat.lt_succ_of_lt h) (Nat.lt_succ_self q) e))]
        exact hd i (Nat.lt_succ_of_lt h))
    rw [gsum_zat w (g q) r (hr q (Nat.lt_succ_self q)), Nat.succ_mul]
    exact Nat.add_le_add ih (hd q (Nat.lt_succ_self q))

end LibAccSelSum

#print axioms LibAccSelSum.cnt_mono
#print axioms LibAccSelSum.sub_eq
#print axioms LibAccSelSum.cntL_true
#print axioms LibAccSelSum.len_le_sz
#print axioms LibAccSelSum.zat
#print axioms LibAccSelSum.gsum_zat
#print axioms LibAccSelSum.inj_sum
