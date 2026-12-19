/-
  lib/GaugeColumn.lean — T46 shared library: column orthogonality of the character table, from a sphere with two punctures
  (lib/GaugeInt, lib/GaugeAnyR).  Characters have values in a commutative semiring K in which |G| can be cancelled.
    twist        the number of b with b a b⁻¹ y = 1, as a sum of delta functions
    column       Σ_s χ_s(a) χ_s(y) = #{b : b a b⁻¹ y = 1}
    column_stab  y = (g a g⁻¹)⁻¹  ->  Σ_s χ_s(a) χ_s(y) = order of the centralizer of a
    column_zero  a⁻¹ not conjugate to y  ->  Σ_s χ_s(a) χ_s(y) = 0
    class_size   (size of the class of a) Σ_s χ_s(a) χ_s(a⁻¹) = |G|
    separate     if all characters agree on a and c then a and c are conjugate
    a4_columns   A_4: Σ_s χ_s(a) χ_s(a⁻¹) is 12, 4, 3 on the classes of 1, of an involution, of an element of order three
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeA4

namespace LibGaugeColumn
open LibSum LibSemi LibGS LibLegSum LibRepOps LibGroupConv LibBurnside LibGaugeGenus LibGaugeDyck LibGaugeInt LibGaugeClass LibGaugeReal LibGaugeAnyR

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G) [DecidableEq G]

theorem twist (a y : G) : sum K (fun b => dlt K Gp (Gp.mul ((cjA Gp).act b a) y)) els
    = cst K (LibGS.S (fun b => ind (decide ((cjA Gp).act b a = Gp.inv y))) els) := by
  rw [← sum_cst]
  refine sum_ext K _ _ (fun b => ?_) els
  unfold dlt
  rw [decide_congr (q := (cjA Gp).act b a = Gp.inv y) (fun h => eq_inv Gp _ _ h) (fun h => by rw [h, Gp.inv_mul])]
  cases decide ((cjA Gp).act b a = Gp.inv y) with
  | false => rfl
  | true => exact (cst_one K).symm

section Main
variable (can : ∀ a b, K.mul (sum K (fun _ => K.one) els) a = K.mul (sum K (fun _ => K.one) els) b → a = b)
  {J : Type} (lr : List J) (χ : J → G → R) (d m : J → R)
  (A : ∀ s a y, sum K (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els = K.mul (m s) (K.mul (χ s a) (χ s y)))
  (reg : ∀ x, sum K (fun s => K.mul (d s) (χ s x)) lr = K.mul (sum K (fun _ => K.one) els) (indK K (decide (x = Gp.one))))
  (hm : ∀ s, K.mul (d s) (m s) = sum K (fun _ => K.one) els)

include can A reg hm in
/-- **Column orthogonality.** -/
theorem column (a y : G) : sum K (fun s => K.mul (χ s a) (χ s y)) lr
    = cst K (LibGS.S (fun b => ind (decide ((cjA Gp).act b a = Gp.inv y))) els) := by
  rw [← twist]
  refine can _ _ ?_
  rw [mul_sum, mul_sum, sum_ext K (fun b => K.mul (sum K (fun _ => K.one) els) (dlt K Gp (Gp.mul ((cjA Gp).act b a) y)))
    _ (fun b => (reg (Gp.mul ((cjA Gp).act b a) y)).symm) els, sum_swap]
  refine sum_ext K _ _ (fun s => ?_) lr
  rw [← mul_sum, ← hm s, K.mul_assoc]
  exact congrArg (K.mul (d s)) (A s a y).symm

variable (hG : ∀ z, OneHot els z)

include can A reg hm hG in
/-- **Conjugate columns: the order of the centralizer.** -/
theorem column_stab (a g : G) : sum K (fun s => K.mul (χ s a) (χ s (Gp.inv ((cjA Gp).act g a)))) lr
    = cst K (stabN Gp (cjA Gp) els a) := by
  rw [column K Gp els can lr χ d m A reg hm, inv_inv, ← reindex Gp els hG g]
  refine congrArg (cst K) (S_ext (fun b => congrArg ind (decide_congr (fun h => ?_) (fun h => ?_))) els)
  · have u : ∀ z, (cjA Gp).act (Gp.inv g) ((cjA Gp).act g z) = z := fun z => by
      rw [← (cjA Gp).act_mul, Gp.inv_mul, (cjA Gp).act_one]
    exact (u _).symm.trans ((congrArg ((cjA Gp).act (Gp.inv g)) (((cjA Gp).act_mul g b a).symm.trans h)).trans (u a))
  · exact ((cjA Gp).act_mul g b a).trans (congrArg ((cjA Gp).act g) h)

include can A reg hm in
/-- **Columns that are not conjugate.** -/
theorem column_zero (a y : G) (h : ∀ b, (cjA Gp).act b a ≠ Gp.inv y) : sum K (fun s => K.mul (χ s a) (χ s y)) lr = K.zero := by
  rw [column K Gp els can lr χ d m A reg hm, S_ext (fun b => congrArg ind (decide_eq_false (h b))) els]
  show cst K (LibGS.S (fun _ => 0) els) = cst K 0
  rw [S_const, Nat.mul_zero]

include can A reg hm hG in
/-- **The class equation for one class.** -/
theorem class_size (a : G) (O : List G) (hO1 : ∀ g, LibGS.S (fun y => ind (decide ((cjA Gp).act g a = y))) O = 1)
    (hO2 : ∀ y, y ∈ O → ∃ g0, y = (cjA Gp).act g0 a) :
    K.mul (cst K O.length) (sum K (fun s => K.mul (χ s a) (χ s (Gp.inv a))) lr) = cst K els.length := by
  have e := column_stab K Gp els can lr χ d m A reg hm hG a Gp.one
  rw [(cjA Gp).act_one] at e
  rw [e, ← cst_m, orbit_stabilizer Gp (cjA Gp) els hG a O hO1 hO2]

theorem stab_pos (a : G) : ∀ l : List G, Gp.one ∈ l → 0 < stabN Gp (cjA Gp) l a
  | b :: l, h => by
    show 0 < ind (decide ((cjA Gp).act b a = a)) + stabN Gp (cjA Gp) l a
    cases h with
    | head => rw [decide_eq_true ((cjA Gp).act_one a)]; exact Nat.le_trans (Nat.le_refl 1) (Nat.le_add_right 1 _)
    | tail _ h => exact Nat.le_trans (stab_pos a l h) (Nat.le_add_left _ _)

include can A reg hm hG in
/-- **Characters separate conjugacy classes.** -/
theorem separate (inj : ∀ a b, cst K a = cst K b → a = b) (mem : ∀ g, g ∈ els) (a c : G) (h : ∀ s, χ s a = χ s c) :
    exL (fun b => decide ((cjA Gp).act b a = c)) els = true := by
  cases e : exL (fun b => decide ((cjA Gp).act b a = c)) els with
  | true => rfl
  | false =>
    have no : ∀ l : List G, exL (fun b => decide ((cjA Gp).act b a = c)) l = false → ∀ b, b ∈ l → (cjA Gp).act b a ≠ c := by
      intro l
      induction l with
      | nil => intro _ b hb; exact nomatch hb
      | cons x l ih =>
        intro hx b hb hbc
        have hx' : cond (decide ((cjA Gp).act x a = c)) true (exL (fun b => decide ((cjA Gp).act b a = c)) l) = false := hx
        cases ex : decide ((cjA Gp).act x a = c) with
        | true => rw [ex] at hx'; exact Bool.noConfusion hx'
        | false =>
          rw [ex] at hx'
          cases hb with
          | head => exact Bool.noConfusion (ex.symm.trans (decide_eq_true hbc))
          | tail _ hb => exact ih hx' b hb hbc
    have z := column_zero K Gp els can lr χ d m A reg hm a (Gp.inv c) (fun b hb => no els e b (mem b) (hb.trans (inv_inv Gp c)))
    have st := column_stab K Gp els can lr χ d m A reg hm hG c Gp.one
    rw [(cjA Gp).act_one, ← sum_ext K _ _ (fun s => congrArg (fun u => K.mul u (χ s (Gp.inv c))) (h s)) lr, z] at st
    have p := stab_pos Gp c els (mem Gp.one)
    rw [← inj 0 _ st] at p
    exact absurd p (Nat.lt_irrefl 0)

end Main

/-- **Columns of the table of A_4.** -/
theorem a4_columns : ∀ x : LibGaugeA4.E4, sum LibGaugeA4.Zw (fun s => LibGaugeA4.Zw.mul (LibGaugeA4.cA4 s x) (LibGaugeA4.cA4 s (LibGaugeA4.A4.inv x))) LibGaugeA4.lA4
    = (match x.2 with | .z => cond (x.1.1 || x.1.2) 4 12 | .o => 3 | .t => 3, 0) := fun x =>
  of_decide_eq_true (LibGaugeA4.all1 (fun x => decide (sum LibGaugeA4.Zw (fun s => LibGaugeA4.Zw.mul (LibGaugeA4.cA4 s x) (LibGaugeA4.cA4 s (LibGaugeA4.A4.inv x))) LibGaugeA4.lA4
    = (match x.2 with | .z => cond (x.1.1 || x.1.2) 4 12 | .o => 3 | .t => 3, 0))) (by decide) x)

end LibGaugeColumn

#print axioms LibGaugeColumn.twist
#print axioms LibGaugeColumn.column
#print axioms LibGaugeColumn.column_stab
#print axioms LibGaugeColumn.column_zero
#print axioms LibGaugeColumn.class_size
#print axioms LibGaugeColumn.stab_pos
#print axioms LibGaugeColumn.separate
#print axioms LibGaugeColumn.a4_columns
