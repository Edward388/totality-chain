/-
  ym/HeatL1All — T45, G60 piece (a1): the bond-moving LR comparison L1Full.l1 at every level n
  (the side condition (X·Y)_n ≠ 0 is discharged for n ≤ 2M+2, and beyond that X·X vanishes),
  and its application to a truncated heat list: if X = K_q·g (g nonincreasing, X v-good, same length L+2),
  then X·X ≼_LR K_q·K_q at every level. Lean 4 core only, no axioms.
-/
import ym.HeatGood

namespace HeatL1All

open YMChain LinkIntegral SU2Char QBinom HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem cgc_nn (a b : List R) (L : Nat) (ha : a.length = L + 1) (hA : ∀ j, O.le K.zero (co K a j))
    (hB : ∀ j, O.le K.zero (co K b j)) (t : Nat) : O.le K.zero (cgc K a b t) := by
  rw [OneStep.cgc_sum K a b L t ha]
  exact OneFactor.sum_nn K O _ (fun j => O.mul_nonneg _ _ (hA j) (OneStep.Psi_nn' K O b hB j t)) _

/-- **L1 at every level** (equal lengths M+2) -/
theorem l1_all (F : OField.OF K O) (Xl Yl : List R) (hXg : L1Full.Good K O Xl) (hYg : L1Full.Good K O Yl) (M : Nat)
    (hX : Xl.length = M + 2) (hYl : Yl.length = M + 2)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K Yl k) (g k)) (n : Nat) :
    O.le (K.mul (cgc K Xl Xl (n + 1)) (cgc K Yl Yl n)) (K.mul (cgc K Xl Xl n) (cgc K Yl Yl (n + 1))) := by
  have ⟨xb, xp, _, _⟩ := hXg
  have ⟨yb, yp, _, _⟩ := hYg
  cases Nat.lt_or_ge n (M + 2) with
  | inl h => exact L1Full.l1_in K O F Xl Yl hXg hYg (M + 1) hX hYl g hg hg0 hxy n (Nat.le_of_lt_succ h)
  | inr h =>
    cases Nat.lt_or_ge n (2 * M + 3) with
    | inl h2 =>
      obtain ⟨e, he⟩ := HeatAssemble.ex_add (M + 1) n (Nat.le_of_succ_le h)
      have heM : e < M + 2 := by
        have t : M + 1 + e < M + 1 + (M + 2) := by
          rw [← he, show M + 1 + (M + 2) = 2 * M + 3 by lib_nat]; exact h2
        exact Nat.lt_of_add_lt_add_left t
      have ps := (L1Full.Psi_ge K O Yl yb e n).1 (by rw [he]; exact Nat.le_add_left e (M + 1)) (M + 1)
        (by rw [he]; lib_nat)
      have tl := L1Full.term_le_sum K O (fun j => K.mul (co K Xl j) (CgWindow.Psi K Yl j n))
        (fun j => O.mul_nonneg _ _ (xb j) (OneStep.Psi_nn' K O Yl yb j n)) (M + 2) e heM
      rw [← OneStep.cgc_sum K Xl Yl (M + 1) n hX] at tl
      have lo := O.le_trans _ _ _ (HeatUpperLR.mul_le_l K O (co K Xl e) _ _ (xb e) ps) tl
      have pos : K.mul (co K Xl e) (co K Yl (M + 1)) ≠ K.zero := by
        intro z
        exact yp (M + 1) (by rw [hYl]; exact Nat.lt_succ_self _)
          (O.pos_mul_eq_zero _ _ (xb e) (xp e (by rw [hX]; exact heM)) z)
      exact L1Full.l1 K O F Xl Yl hXg hYg (M + 1) hX hYl g hg hg0 hxy n
        (L1Full.ne_of_ge K O _ _ (O.mul_nonneg _ _ (xb e) (yb (M + 1))) lo pos)
    | inr h2 =>
      rw [L1Full.cgc_far K Xl M hX (n + 1) (Nat.le_succ_of_le h2),
        show K.mul K.zero (cgc K Yl Yl n) = K.zero by lib_ring]
      exact O.mul_nonneg _ _ (cgc_nn K O Xl Xl (M + 1) hX xb xb n) (cgc_nn K O Yl Yl (M + 1) hYl yb yb (n + 1))

/-- **G60 (a)**: first product against a truncated heat list -/
theorem heat_first (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q)
    (hq1 : O.le q K.one) (hqne : q ≠ K.zero) (h2 : O.le (K.mul (cN K 2) (pwR K q 2)) K.one)
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K q 0 (M + 2)) k) (g k)) (n : Nat) :
    O.le (K.mul (cgc K Xl Xl (n + 1)) (cgc K (HeatDec.heat K q 0 (M + 2)) (HeatDec.heat K q 0 (M + 2)) n))
      (K.mul (cgc K Xl Xl n) (cgc K (HeatDec.heat K q 0 (M + 2)) (HeatDec.heat K q 0 (M + 2)) (n + 1))) :=
  l1_all K O F Xl _ hXg (HeatGood.heat_good K O h1 h10 q hq0 hq1 hqne h2 (M + 2)) M hX
    (SecondRing.len_heat K q (M + 2) 0) g hg hg0 hxy n

end HeatL1All

#print axioms HeatL1All.cgc_nn
#print axioms HeatL1All.l1_all
#print axioms HeatL1All.heat_first
