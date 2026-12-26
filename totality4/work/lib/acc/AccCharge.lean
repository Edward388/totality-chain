/-
  lib/acc/AccCharge.lean — T46 shared library, P vs NP cell 5' (round 758). **Charging won pairs to partner gates.**
  Every pair is won by at most one gate (sum_win_le1), so for any set G the pairs won by all gates inside G number at
  most |G|^2 (y_disj). If each gate g has distinct partners pt g 0 .. pt g (q g - 1) among the r gates, the charges
  floor(6 Y(g, G) / (|G| + 1)) over all g and their partners G add up to at most 6 times the total size of the sets
  (charge).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFloor
namespace LibAccCharge
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccHashSum (gsum_add gsum_swap)
open LibAccMod3Gates (sz sz_gsum)
open LibAccOneFacet (exB exB_f)
open LibAccAssign (win win_spec sum_win sum_zero)
open LibAccAsgBound (prod_sum)
open LibAccSelSum (zat gsum_zat)
open LibAccFloor (gsum_dv dv_mono_num dv_mul_self)

theorem sum_win_le1 (p : Nat → Bool) (w : Nat → Nat) (r : Nat) : gsum (fun g => ind (win p w r g)) r ≤ 1 := by
  cases e : exB p r
  · rw [sum_zero (fun g => win p w r g) r (fun g hg => by
      cases a : win p w r g
      · rfl
      · have h1 := (win_spec p w r g a).1
        rw [exB_f p r e g hg] at h1
        exact Bool.noConfusion h1)]
    exact Nat.zero_le 1
  · rw [sum_win p w r e]; exact Nat.le_refl 1

/-- Pairs won by g inside the set T. -/
def Y (n r : Nat) (P : Nat → Nat → Nat → Bool) (w : Nat → Nat) (g : Nat) (T : Nat → Bool) : Nat :=
  gsum (fun x => gsum (fun y => ind ((!Nat.beq x y && win (P x y) w r g) && (T x && T y))) n) n

theorem y_disj (n r : Nat) (P : Nat → Nat → Nat → Bool) (w : Nat → Nat) (T : Nat → Bool) :
    gsum (fun g => Y n r P w g T) r ≤ sz T n * sz T n := by
  have s1 : gsum (fun g => Y n r P w g T) r
      = gsum (fun x => gsum (fun y => gsum (fun g => ind ((!Nat.beq x y && win (P x y) w r g) && (T x && T y))) r) n) n := by
    show gsum (fun g => gsum (fun x => gsum (fun y => ind ((!Nat.beq x y && win (P x y) w r g) && (T x && T y))) n) n) r = _
    rw [gsum_swap (fun g x => gsum (fun y => ind ((!Nat.beq x y && win (P x y) w r g) && (T x && T y))) n) n r]
    exact gsum_congr _ _ n (fun x _ => gsum_swap (fun g y => ind ((!Nat.beq x y && win (P x y) w r g) && (T x && T y))) n r)
  rw [s1]
  refine Nat.le_trans (gsum_le _ (fun x => gsum (fun y => ind (T x) * ind (T y)) n) n (fun x _ =>
    gsum_le _ _ n (fun y _ => ?_))) ?_
  · cases tx : T x
    · exact Nat.le_trans (Nat.le_of_eq (sum_zero (fun g => (!Nat.beq x y && win (P x y) w r g) && (false && T y)) r
        (fun g _ => by rw [Bool.false_and, Bool.and_false]))) (Nat.zero_le _)
    · cases ty : T y
      · exact Nat.le_trans (Nat.le_of_eq (sum_zero (fun g => (!Nat.beq x y && win (P x y) w r g) && (true && false)) r
          (fun g _ => by rw [Bool.and_false, Bool.and_false]))) (Nat.zero_le _)
      · refine Nat.le_trans (gsum_le _ (fun g => ind (win (P x y) w r g)) r (fun g _ => ?_)) (sum_win_le1 _ w r)
        cases Nat.beq x y <;> cases win (P x y) w r g <;> decide
  · rw [prod_sum (fun x => ind (T x)) (fun y => ind (T y)) n n, sz_gsum T n]
    exact Nat.le_refl _

/-- **Injective reindexing.** -/
theorem inj_le (r : Nat) (h : Nat → Nat) : ∀ (q : Nat) (f : Nat → Nat), (∀ i, i < q → h i < r) →
    (∀ i j, i < q → j < q → h i = h j → i = j) → gsum (fun i => f (h i)) q ≤ gsum f r
  | 0, _, _, _ => Nat.zero_le _
  | q + 1, f, hr, hi => by
    show gsum (fun i => f (h i)) q + f (h q) ≤ gsum f r
    rw [gsum_zat f (h q) r (hr q (Nat.lt_succ_self q))]
    refine Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq (gsum_congr _ (fun i => zat f (h q) (h i)) q (fun i hi' => ?_)))
      (inj_le r h q (zat f (h q)) (fun i hi' => hr i (Nat.lt_succ_of_lt hi'))
        (fun i j a b e => hi i j (Nat.lt_succ_of_lt a) (Nat.lt_succ_of_lt b) e))) _
    show f (h i) = cond (Nat.beq (h i) (h q)) 0 (f (h i))
    rw [LibAccMod2Affine.beq_ne (fun e => Nat.ne_of_lt hi' (hi i q (Nat.lt_succ_of_lt hi') (Nat.lt_succ_self q) e))]
    rfl

/-- **Charging to partners.** -/
theorem charge (n r : Nat) (P : Nat → Nat → Nat → Bool) (w : Nat → Nat) (S : Nat → Nat → Bool)
    (q : Nat → Nat) (pt : Nat → Nat → Nat)
    (hr : ∀ g i, g < r → i < q g → pt g i < r)
    (hd : ∀ g i j, g < r → i < q g → j < q g → pt g i = pt g j → i = j) :
    gsum (fun g => gsum (fun i => LibMod.dv (sz (S (pt g i)) n + 1) (6 * Y n r P w g (S (pt g i)))) (q g)) r
      ≤ 6 * gsum (fun G => sz (S G) n) r := by
  let f : Nat → Nat → Nat := fun g G => LibMod.dv (sz (S G) n + 1) (6 * Y n r P w g (S G))
  have s1 : gsum (fun g => gsum (fun i => f g (pt g i)) (q g)) r ≤ gsum (fun g => gsum (fun G => f g G) r) r :=
    gsum_le _ _ r (fun g hg => inj_le r (pt g) (q g) (f g) (fun i hi => hr g i hg hi) (fun i j a b e => hd g i j hg a b e))
  have s2 : gsum (fun g => gsum (fun G => f g G) r) r = gsum (fun G => gsum (fun g => f g G) r) r :=
    gsum_swap (fun g G => f g G) r r
  have s3 : ∀ G, G < r → gsum (fun g => f g G) r ≤ 6 * sz (S G) n := by
    intro G _
    refine Nat.le_trans (gsum_dv (sz (S G) n + 1) (Nat.succ_pos _) (fun g => 6 * Y n r P w g (S G)) r) ?_
    rw [gsum_mul]
    refine Nat.le_trans (dv_mono_num _ _ ((6 * sz (S G) n) * (sz (S G) n + 1)) (Nat.succ_pos _) ?_)
      (dv_mul_self (sz (S G) n + 1) (6 * sz (S G) n) (Nat.succ_pos _))
    have yd := y_disj n r P w (S G)
    have e : 6 * sz (S G) n * (sz (S G) n + 1) = 6 * (sz (S G) n * sz (S G) n) + 6 * sz (S G) n := by lib_nat
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left 6 yd) (Nat.le_add_right _ _)
  refine Nat.le_trans s1 ?_
  rw [s2, ← gsum_mul]
  exact gsum_le _ _ r s3

end LibAccCharge

#print axioms LibAccCharge.sum_win_le1
#print axioms LibAccCharge.Y
#print axioms LibAccCharge.y_disj
#print axioms LibAccCharge.inj_le
#print axioms LibAccCharge.charge
