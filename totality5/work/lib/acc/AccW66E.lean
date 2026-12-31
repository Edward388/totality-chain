/-
  lib/acc/AccW66E.lean — T46 shared library, P vs NP cell 5' (round 950, joint statement W66mix with window 5).
  **The quadratic wire count of AccW65Proof over any set of cross pairs.** main_genE: for every Boolean marking e of
  the cross pairs (x, hh + k), x < hh, k < n - hh, if the product functional of the target is nonzero at
  Jb x (hh + k) beta for every beta and every marked pair, then the number of marked pairs is at most 48 W, W the
  number of wires of any XOR-of-MOD_6 circuit computing the target. Used with one marking per parity class of the
  inputs (route U1 of round 949). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW65Proof
namespace LibAccW66E
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf)
open LibAccSurvDP (Jb sv)
open LibAccW65Sum (gs_le gs_mulr gs_swap gs_pos S gate_sum add_sub_l)
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW65Stmt (wiresM)
open LibAccW65Proof (cover_sum)

theorem ind_mul_le (b : Bool) (P Q : Nat) (h : b = true → P ≤ Q) : ind b * P ≤ Q := by
  cases b
  · show 0 * P ≤ Q
    rw [Nat.zero_mul]; exact Nat.zero_le Q
  · show 1 * P ≤ Q
    rw [Nat.one_mul]; exact h rfl

/-- **The wire count over a marked set of cross pairs.** -/
theorem main_genE (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n hh : Nat)
    (ha : ∀ g i, a g i < 6) (hhn : hh ≤ n) (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = T y)
    (e : Nat → Nat → Bool)
    (hT : ∀ x k β, x < hh → k < n - hh → e x k = true → Lf (Jb x (hh + k) β) n T ≠ .z) :
    gsum (fun x => gsum (fun k => ind (e x k)) (n - hh)) hh ≤ 48 * wiresM a r n := by
  obtain ⟨m, hm⟩ := Nat.le.dest hhn
  have hnm : n - hh = m := by rw [← hm]; exact add_sub_l hh m
  rw [hnm] at hT ⊢
  have cnt : gsum (fun x => gsum (fun k => ind (e x k) * 2 ^ n) m) hh
      = gsum (fun x => gsum (fun k => ind (e x k)) m) hh * 2 ^ n := by
    rw [gsum_congr _ (fun x => gsum (fun k => ind (e x k)) m * 2 ^ n) hh
      (fun x _ => gs_mulr (fun k => ind (e x k)) (2 ^ n) m)]
    exact gs_mulr (fun x => gsum (fun k => ind (e x k)) m) (2 ^ n) hh
  have big : gsum (fun x => gsum (fun k => ind (e x k) * 2 ^ n) m) hh
      ≤ gsum (fun x => gsum (fun k => gsum (fun g => gsum (fun j => sv (a g) j x (hh + k) n) 3) r) m) hh :=
    gs_le _ _ hh (fun x hx => gs_le _ _ m (fun k hk => ind_mul_le _ _ _ (fun he =>
      cover_sum T h a r n ha hC x (hh + k) (fun β => hT x k β hx hk he))))
  have swp : gsum (fun x => gsum (fun k => gsum (fun g => gsum (fun j => sv (a g) j x (hh + k) n) 3) r) m) hh
      = gsum (fun g => gsum (fun x => gsum (fun k => gsum (fun j => sv (a g) j x (hh + k) n) 3) m) hh) r := by
    rw [gsum_congr _ (fun x => gsum (fun g => gsum (fun k => gsum (fun j => sv (a g) j x (hh + k) n) 3) m) r) hh
      (fun x _ => gs_swap (fun k g => gsum (fun j => sv (a g) j x (hh + k) n) 3) r m)]
    exact gs_swap (fun x g => gsum (fun k => gsum (fun j => sv (a g) j x (hh + k) n) 3) m) r hh
  have per : gsum (fun g => gsum (fun x => gsum (fun k => gsum (fun j => sv (a g) j x (hh + k) n) 3) m) hh) r
      ≤ gsum (fun g => 48 * S (a g) n * 2 ^ n) r :=
    gs_le _ _ r (fun g _ => by
      have q := gate_sum (a g) (ha g) hh n hhn
      rw [hnm] at q; exact q)
  have tot : gsum (fun g => 48 * S (a g) n * 2 ^ n) r = 48 * wiresM a r n * 2 ^ n := by
    rw [gs_mulr (fun g => 48 * S (a g) n) (2 ^ n) r, LibAccW65Sum.gs_mull (fun g => S (a g) n) 48 r]
    rfl
  have fin : gsum (fun x => gsum (fun k => ind (e x k)) m) hh * 2 ^ n ≤ 48 * wiresM a r n * 2 ^ n := by
    rw [← cnt, ← tot]
    exact Nat.le_trans big (Nat.le_trans (Nat.le_of_eq swp) per)
  have fin' : 2 ^ n * gsum (fun x => gsum (fun k => ind (e x k)) m) hh ≤ 2 ^ n * (48 * wiresM a r n) := by
    rw [Nat.mul_comm (2 ^ n), Nat.mul_comm (2 ^ n)]; exact fin
  exact Nat.le_of_mul_le_mul_left fin' (gs_pos n)

end LibAccW66E

#print axioms LibAccW66E.ind_mul_le
#print axioms LibAccW66E.main_genE
