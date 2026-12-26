/-
  lib/acc/AccSep3D.lean — T46 shared library, P vs NP cell 5' (round 1037, wall W60d3: separation at depth 3 for
  OR-type targets). CGPT Thm 3 needs a (c,6)-hard target: a nonzero 0/1 solution of c n homogeneous forms mod 6 on
  which F differs from F(0^n). For any F separating 0^n from every nonzero input (OR; AND at the base point 1^n) this is
  the Davenport constant, and AccDavLin.dav_lin (D(Z_6^B) <= 10 B + 1) makes it linear: a depth-3 MOD_6 circuit
  separated by S1 (bottom) and S2 (middle) cannot compute such F on n >= 10 (|S1| + |S2| + 1) + 1 inputs (sep3D).
  sumG_sw: AccDavCover.sumG is the weighted sum sw.
    sumG_sw, sep3D
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSep3
import lib.acc.AccDavLin
import lib.acc.AccTB6Z
namespace LibAccSep3D
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS selF sel_spec cnt_lt)
open LibAccDep2Sub (sw_wcongr)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up outT)
open LibAccSep3 (Mf TopC G0 Af top_aff sw_false md6_zero add_sub_l)

theorem sumG_sw (g : Nat → Nat → Nat) (x : Nat → Bool) (b : Nat) : ∀ n, LibAccDavCover.sumG g x b n = sw (fun l => g l b) x n
  | 0 => rfl
  | n + 1 => by
    show LibAccDavCover.sumG g x b n + cond (x n) (g n b) 0 = sw (fun l => g l b) x n + cond (x n) (g n b) 0
    rw [sumG_sw g x b n]

/-- **Separation at depth 3 against any function that separates 0 from every nonzero input (OR, and AND at 1^n).**
    Same separation hypotheses as AccSep3.sep3; the linear Davenport bound (AccDavLin.dav_lin) gives a nonzero 0/1
    input with all s = |S1| + |S2| + 1 forms zero mod 6 as soon as n >= 10 s + 1. -/
theorem sep3D (n R r : Nat) (ab hb w h : Nat → Nat → Nat) (T : Nat → Bool) (S1 S2 : Nat → Bool)
    (f : (Nat → Bool) → Bool)
    (hs1 : ∀ t, t < R → S1 t = false → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hs2 : ∀ i, i < r → S2 i = false → ∀ t t', t < R → t' < R → S1 t = false → S1 t' = false →
      Nat.beq (md 6 (w i t)) 0 = false → Nat.beq (md 6 (w i t')) 0 = false →
      ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false → Nat.beq (md 6 (ab t' j')) 0 = false → j = j')
    (hn : 10 * (cntS S1 R + cntS S2 r + 1) + 1 ≤ n)
    (hf : ∀ x, (∃ j, j < n ∧ x j = true) → f x ≠ f (fun _ => false))
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv n ab hb t x) = f x) : False := by
  obtain ⟨x, hx1, hx0⟩ := LibAccDavLin.dav_lin n (cntS S1 R + cntS S2 r + 1) (Af R r S1 S2 ab hb w h) hn
  have hz : ∀ j, j < cntS S1 R + cntS S2 r + 1 → md 6 (sw (fun i => Af R r S1 S2 ab hb w h i j) x n) = 0 := by
    intro j hj
    have q := LibAccTB6Z.allZ6_t _ _ hx0 j hj
    rw [sumG_sw] at q
    exact q
  have f1 : ∀ t, t < R → S1 t = true → md 6 (sw (ab t) x n) = 0 := by
    intro t ht e
    have lt := cnt_lt S1 t R e ht
    have q := hz (cntS S1 t) (Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_add_right _ (cntS S2 r)) (Nat.le_add_right _ 1)))
    have eq : sw (fun i => Af R r S1 S2 ab hb w h i (cntS S1 t)) x n = sw (ab t) x n :=
      sw_wcongr _ _ x n (fun i _ => by
        show cond (decide (cntS S1 t < cntS S1 R)) (ab (selF S1 R (cntS S1 t)) i) _ = ab t i
        rw [decide_eq_true lt, sel_spec S1 t e R ht]; rfl)
    rw [← eq]; exact q
  have f2 : ∀ i, i < r → S2 i = true → md 6 (sw (Mf R S1 ab hb w i) x n) = 0 := by
    intro i hi e
    have lt := cnt_lt S2 i r e hi
    have l2 : cntS S1 R + cntS S2 i < cntS S1 R + cntS S2 r := Nat.add_lt_add_left lt _
    have q := hz (cntS S1 R + cntS S2 i) (Nat.lt_succ_of_lt l2)
    have eq : sw (fun i' => Af R r S1 S2 ab hb w h i' (cntS S1 R + cntS S2 i)) x n = sw (Mf R S1 ab hb w i) x n :=
      sw_wcongr _ _ x n (fun i' _ => by
        show cond (decide (cntS S1 R + cntS S2 i < cntS S1 R)) _
          (cond (decide (cntS S1 R + cntS S2 i < cntS S1 R + cntS S2 r))
            (Mf R S1 ab hb w (selF S2 r (cntS S1 R + cntS S2 i - cntS S1 R)) i') _) = Mf R S1 ab hb w i i'
        rw [decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right _ _)), decide_eq_true l2,
          add_sub_l, sel_spec S2 i e r hi]; rfl)
    rw [← eq]; exact q
  have f3 : md 6 (sw (TopC R r S1 S2 ab hb w h) x n) = 0 := by
    have q := hz (cntS S1 R + cntS S2 r) (Nat.lt_succ_self _)
    have eq : sw (fun i' => Af R r S1 S2 ab hb w h i' (cntS S1 R + cntS S2 r)) x n = sw (TopC R r S1 S2 ab hb w h) x n :=
      sw_wcongr _ _ x n (fun i' _ => by
        show cond (decide (cntS S1 R + cntS S2 r < cntS S1 R)) _
          (cond (decide (cntS S1 R + cntS S2 r < cntS S1 R + cntS S2 r)) _ (TopC R r S1 S2 ab hb w h i')) = _
        rw [decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right _ _)), decide_eq_false (Nat.lt_irrefl _)]; rfl)
    rw [← eq]; exact q
  have ta := top_aff n R r ab hb w h S1 S2 x hs1 hs2 f1 f2
  have tz := top_aff n R r ab hb w h S1 S2 (fun _ => false) hs1 hs2
    (fun t _ _ => by rw [sw_false]; exact md6_zero) (fun i _ _ => by rw [sw_false]; exact md6_zero)
  rw [← md_add_r (by decide : 0 < 6), f3] at ta
  rw [sw_false] at tz
  have h1 : T (md 6 (gsum (up [(R, w, h)] (fun t => bv n ab hb t x)) r)) = f x := hc x
  have h2 : T (md 6 (gsum (up [(R, w, h)] (fun t => bv n ab hb t (fun _ => false))) r)) = f (fun _ => false) :=
    hc (fun _ => false)
  rw [ta] at h1
  rw [tz] at h2
  exact hf x (LibAccTB6Z.anyT_t x n hx1) (h1.symm.trans h2)

end LibAccSep3D

#print axioms LibAccSep3D.sumG_sw
#print axioms LibAccSep3D.sep3D
