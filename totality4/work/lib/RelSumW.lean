/-
  lib/RelSumW.lean — T46 shared library: reindexing a sum along a relation in which every element of the first list
  has exactly one partner but elements of the second list may have several (or none): the terms are then counted
  with multiplicity c_y = Σ_x [r x y].
    rel_sum_count    Σ_{x ∈ la} g x = Σ_{y ∈ lb} c_y · h y      (weighted hypothesis on la as in LibRelSum.rel_sum')
    rel_sum_mem      weighted on la, exact count and term equality only for y ∈ lb
    rel_sum_const    the same when every c_y · h y equals a given k_y · h y (multiplicity computed elsewhere)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RelSum

namespace LibRelSumW
open LibSum LibSemi LibLegSum LibRelSum

variable {R : Type} (K : CSemi R) {A B : Type}

/-- **Reindexing with multiplicities.** -/
theorem rel_sum_count (r : A → B → Bool) (la : List A) (lb : List B) (g : A → R) (h : B → R)
    (hx : ∀ x, K.mul (sum K (fun y => indK K (r x y)) lb) (g x) = g x)
    (hgh : ∀ x y, r x y = true → g x = h y) :
    sum K g la = sum K (fun y => K.mul (sum K (fun x => indK K (r x y)) la) (h y)) lb := by
  calc sum K g la = sum K (fun x => K.mul (sum K (fun y => indK K (r x y)) lb) (g x)) la :=
        sum_ext K _ _ (fun x => (hx x).symm) la
    _ = sum K (fun x => sum K (fun y => K.mul (indK K (r x y)) (g x)) lb) la :=
        sum_ext K _ _ (fun x => sum_mul K (g x) _ lb) la
    _ = sum K (fun x => sum K (fun y => K.mul (indK K (r x y)) (h y)) lb) la :=
        sum_ext K _ _ (fun x => sum_ext K _ _ (fun y => ind_mul_eq K (r x y) _ _ (hgh x y)) lb) la
    _ = sum K (fun y => sum K (fun x => K.mul (indK K (r x y)) (h y)) la) lb := sum_swap K _ lb la
    _ = sum K (fun y => K.mul (sum K (fun x => indK K (r x y)) la) (h y)) lb :=
        sum_ext K _ _ (fun y => (sum_mul K (h y) _ la).symm) lb

/-- Multiplicities supplied pointwise. -/
theorem rel_sum_const (r : A → B → Bool) (la : List A) (lb : List B) (g : A → R) (h k : B → R)
    (hx : ∀ x, K.mul (sum K (fun y => indK K (r x y)) lb) (g x) = g x)
    (hk : ∀ y, K.mul (sum K (fun x => indK K (r x y)) la) (h y) = k y)
    (hgh : ∀ x y, r x y = true → g x = h y) : sum K g la = sum K k lb :=
  (rel_sum_count K r la lb g h hx hgh).trans (sum_ext K _ _ hk lb)

/-- Mixed form: weighted condition on the first list, exact count and term equality only for members of the second. -/
theorem rel_sum_mem (r : A → B → Bool) (la : List A) (lb : List B) (g : A → R) (h : B → R)
    (hx : ∀ x, K.mul (sum K (fun y => indK K (r x y)) lb) (g x) = g x)
    (hy : ∀ y, y ∈ lb → sum K (fun x => indK K (r x y)) la = K.one)
    (hgh : ∀ x y, y ∈ lb → r x y = true → g x = h y) : sum K g la = sum K h lb := by
  calc sum K g la = sum K (fun x => K.mul (sum K (fun y => indK K (r x y)) lb) (g x)) la :=
        sum_ext K _ _ (fun x => (hx x).symm) la
    _ = sum K (fun x => sum K (fun y => K.mul (indK K (r x y)) (g x)) lb) la :=
        sum_ext K _ _ (fun x => sum_mul K (g x) _ lb) la
    _ = sum K (fun x => sum K (fun y => K.mul (indK K (r x y)) (h y)) lb) la :=
        sum_ext K _ _ (fun x => sum_ext_mem K _ _ lb (fun y hm => ind_mul_eq K (r x y) _ _ (hgh x y hm))) la
    _ = sum K (fun y => sum K (fun x => K.mul (indK K (r x y)) (h y)) la) lb := sum_swap K _ lb la
    _ = sum K (fun y => K.mul (sum K (fun x => indK K (r x y)) la) (h y)) lb :=
        sum_ext K _ _ (fun y => (sum_mul K (h y) _ la).symm) lb
    _ = sum K h lb := sum_ext_mem K _ _ lb (fun y hm => by rw [hy y hm, K.one_mul])

end LibRelSumW

#print axioms LibRelSumW.rel_sum_count
#print axioms LibRelSumW.rel_sum_const
#print axioms LibRelSumW.rel_sum_mem
