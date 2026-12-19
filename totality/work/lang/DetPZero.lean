/-
  lang/DetPZero — vanishing and triangular determinants for the Laplace determinant GalRep.detP on square tables
  (LGL P2d-0, K7c, MG9d-3c-3h: tools for charPoly (mulMatZ h θ) = G). Polynomial identities are coefficientwise,
  as congruences modulo 0 (PEqMod 0; Z0 p: p has only zero coefficients). With lang/DetPTab.detP_tab:
      a table whose column 0 vanishes has determinant 0                                         (det_zcol)
      an upper triangular table with diagonal d has determinant d^n                             (det_upper)
      tables congruent modulo m entry by entry (i, j < n) have congruent determinants             (pm_tab)
  The sign of the first-row expansion only enters at the column 0, where it is 1.
    Z0, mulZ_nil, z_mul_l, z_mul_r, sc_one, add_nil, lead_term, lap_zero, det_zcol, powZ, det_upper, lmod_lst,
    mmod_rows, pm_tab
  Lean 4 core plus lang/DetPTab, lang/CharPolyMod; proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.DetPTab
import lang.CharPolyMod
import lib.IntRing
import lib.Semi

namespace DetPZero

open NumField GalRep CharPolyMod DetPTab

/-- all coefficients vanish. -/
abbrev Z0 (p : ZP) : Prop := PEqMod 0 p []

theorem mulZ_nil : ∀ (c : ZP) (i : Nat), Exists fun k : Int => cf (mulZ c []) i - cf [] i = 0 * k
  | [], i => ⟨0, by
      show cf [] i - cf [] i = 0 * 0
      lib_int⟩
  | _ :: _, 0 => ⟨0, by
      show (0 : Int) - 0 = 0 * 0
      lib_int⟩
  | _ :: p, i + 1 => mulZ_nil p i

theorem z_mul_l (c d : ZP) (hc : Z0 c) : Z0 (mulZ c d) := IrrEx.pm_mul2 0 c [] d d hc (pm_refl 0 d)

theorem z_mul_r (c d : ZP) (hd : Z0 d) : Z0 (mulZ c d) :=
  IrrEx.pm_trans 0 _ _ _ (IrrEx.pm_mul2 0 c c d [] (pm_refl 0 c) hd) (fun i => mulZ_nil c i)

theorem sc_one (a : ZP) : PEqMod 0 (scZ 1 a) a := fun i => ⟨0, by
  rw [ZPDeg.cf_scZ]
  lib_int⟩

theorem add_nil (a : ZP) : PEqMod 0 (addZ a []) a := fun i => ⟨0, by
  rw [ZPDeg.cf_addZ, ZPDeg.cf_nil]
  lib_int⟩

/-- the leading term of an expansion whose other terms vanish. -/
theorem lead_term (a a' b : ZP) (ha : PEqMod 0 a a') (hb : Z0 b) : PEqMod 0 (addZ (scZ 1 a) b) a' :=
  IrrEx.pm_trans 0 _ _ _ (pm_add 0 _ _ _ _ (IrrEx.pm_trans 0 _ _ _ (sc_one a) ha) hb) (add_nil a')

/-- **an expansion along a row whose products all vanish vanishes.** -/
theorem lap_zero (mi : Nat → ZP) : ∀ (t : Nat) (f : Nat → ZP) (j0 : Nat),
    (∀ j, j < t → Z0 (mulZ (f j) (mi (j0 + j)))) → Z0 (lapSum mi (lst f t) j0)
  | 0, _, _, _ => pm_refl 0 []
  | t + 1, f, j0, h => by
    have h0 : Z0 (mulZ (f 0) (mi j0)) := h 0 (Nat.zero_lt_succ t)
    have ih : Z0 (lapSum mi (lst (fun k => f (k + 1)) t) (j0 + 1)) :=
      lap_zero mi t (fun k => f (k + 1)) (j0 + 1) (fun j hj => by
        have e : j0 + 1 + j = j0 + (j + 1) := by lib_nat
        rw [e]
        exact h (j + 1) (Nat.succ_lt_succ hj))
    show PEqMod 0 (addZ (scZ (if j0 % 2 == 0 then 1 else -1) (mulZ (f 0) (mi j0)))
        (lapSum mi (lst (fun k => f (k + 1)) t) (j0 + 1))) (addZ (scZ (if j0 % 2 == 0 then 1 else -1) []) [])
    exact pm_add 0 _ _ _ _ (pm_sc 0 _ _ [] h0) ih

/-- **a square table whose column 0 vanishes has determinant 0.** -/
theorem det_zcol : ∀ (k : Nat) (P : Nat → Nat → ZP), (∀ i, i < k + 1 → Z0 (P i 0)) →
    Z0 (detP (k + 1) (tab P (k + 1)))
  | 0, P, hP => by
    rw [detP_tab]
    exact lap_zero _ 1 (P 0) 0 (fun j hj => match j, hj with
      | 0, _ => z_mul_l _ _ (hP 0 (Nat.zero_lt_succ 0))
      | j + 1, hj => absurd (Nat.le_of_succ_le_succ hj) (Nat.not_succ_le_zero j))
  | k + 1, P, hP => by
    rw [detP_tab]
    exact lap_zero _ (k + 1 + 1) (P 0) 0 (fun j _ => match j with
      | 0 => z_mul_l _ _ (hP 0 (Nat.zero_lt_succ _))
      | j + 1 => z_mul_r _ _ (det_zcol k (fun i c => P (i + 1) (skip (0 + (j + 1)) c))
          (fun i hi => hP (i + 1) (Nat.succ_lt_succ hi))))

/-- d^n. -/
def powZ (d : ZP) : Nat → ZP
  | 0 => [1]
  | n + 1 => mulZ d (powZ d n)

/-- **an upper triangular square table with diagonal d has determinant d^n.** -/
theorem det_upper : ∀ (k : Nat) (P : Nat → Nat → ZP) (d : ZP), (∀ i, i < k + 1 → PEqMod 0 (P i i) d) →
    (∀ i j, i < k + 1 → j < i → Z0 (P i j)) → PEqMod 0 (detP (k + 1) (tab P (k + 1))) (powZ d (k + 1))
  | 0, P, d, hd, _ => by
    rw [detP_tab]
    show PEqMod 0 (addZ (scZ (if 0 % 2 == 0 then 1 else -1) (mulZ (P 0 0) [1])) []) (mulZ d [1])
    exact lead_term _ _ [] (IrrEx.pm_mul2 0 _ _ _ _ (hd 0 (Nat.zero_lt_succ 0)) (pm_refl 0 [1])) (pm_refl 0 [])
  | k + 1, P, d, hd, hl => by
    rw [detP_tab]
    have ih : PEqMod 0 (detP (k + 1) (tab (fun i c => P (i + 1) (skip 0 c)) (k + 1))) (powZ d (k + 1)) :=
      det_upper k (fun i c => P (i + 1) (skip 0 c)) d (fun i hi => hd (i + 1) (Nat.succ_lt_succ hi))
        (fun i j hi hj => hl (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj))
    have hz : Z0 (lapSum (fun j => detP (k + 1) (tab (fun i c => P (i + 1) (skip j c)) (k + 1)))
        (lst (fun c => P 0 (c + 1)) (k + 1)) (0 + 1)) :=
      lap_zero _ (k + 1) (fun c => P 0 (c + 1)) (0 + 1) (fun j _ => by
        have e : 0 + 1 + j = j + 1 := by lib_nat
        rw [e]
        exact z_mul_r _ _ (det_zcol k (fun i c => P (i + 1) (skip (j + 1) c))
          (fun i hi => hl (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.zero_lt_succ i))))
    show PEqMod 0 (addZ (scZ (if 0 % 2 == 0 then 1 else -1)
        (mulZ (P 0 0) (detP (k + 1) (tab (fun i c => P (i + 1) (skip 0 c)) (k + 1)))))
        (lapSum (fun j => detP (k + 1) (tab (fun i c => P (i + 1) (skip j c)) (k + 1)))
          (lst (fun c => P 0 (c + 1)) (k + 1)) (0 + 1)))
      (mulZ d (powZ d (k + 1)))
    exact lead_term _ _ _ (IrrEx.pm_mul2 0 _ _ _ _ (hd 0 (Nat.zero_lt_succ _)) ih) hz

theorem lmod_lst (m : Int) : ∀ (t : Nat) (f g : Nat → ZP), (∀ j, j < t → PEqMod m (f j) (g j)) →
    LMod m (lst f t) (lst g t)
  | 0, _, _, _ => True.intro
  | t + 1, f, g, h => ⟨h 0 (Nat.zero_lt_succ t),
      lmod_lst m t (fun j => f (j + 1)) (fun j => g (j + 1)) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))⟩

theorem mmod_rows (m : Int) : ∀ (t : Nat) (R S : Nat → List ZP), (∀ i, i < t → LMod m (R i) (S i)) →
    MMod m (lst R t) (lst S t)
  | 0, _, _, _ => True.intro
  | t + 1, R, S, h => ⟨h 0 (Nat.zero_lt_succ t),
      mmod_rows m t (fun i => R (i + 1)) (fun i => S (i + 1)) (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))⟩

/-- **entrywise congruent square tables have congruent determinants.** -/
theorem pm_tab (m : Int) (n : Nat) (P Q : Nat → Nat → ZP) (h : ∀ i j, i < n → j < n → PEqMod m (P i j) (Q i j)) :
    PEqMod m (detP n (tab P n)) (detP n (tab Q n)) :=
  pm_detP m n _ _ (mmod_rows m n _ _ (fun i hi => lmod_lst m n _ _ (fun j hj => h i j hi hj)))

end DetPZero

#print axioms DetPZero.Z0
#print axioms DetPZero.mulZ_nil
#print axioms DetPZero.z_mul_l
#print axioms DetPZero.z_mul_r
#print axioms DetPZero.sc_one
#print axioms DetPZero.add_nil
#print axioms DetPZero.lead_term
#print axioms DetPZero.lap_zero
#print axioms DetPZero.det_zcol
#print axioms DetPZero.powZ
#print axioms DetPZero.det_upper
#print axioms DetPZero.lmod_lst
#print axioms DetPZero.mmod_rows
#print axioms DetPZero.pm_tab
