/-
  lib/RelSum.lean — T46 shared library: reindexing a sum along a relation that is a bijection, without constructing
  the bijection as a function. r : A → B → Bool pairs la with lb; each x ∈ la has exactly one partner in lb and each
  y ∈ lb exactly one in la (counted by indicator sums), and g x = h y for partners. Then Σ_la g = Σ_lb h.
    ind_mul_eq     [r x y] g x = [r x y] h y when r x y ⇒ g x = h y
    rel_sum        Σ_{x ∈ la} g x = Σ_{y ∈ lb} h y            (any commutative semiring)
    rel_sum'       the same with weights: elements without a partner allowed when their term is 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LegSum

namespace LibRelSum
open LibSum LibSemi LibLegSum

variable {R : Type} (K : CSemi R) {A B : Type}

theorem ind_mul_eq (b : Bool) (u v : R) (h : b = true → u = v) :
    K.mul (indK K b) u = K.mul (indK K b) v := by
  cases b with
  | false => show K.mul K.zero u = K.mul K.zero v; rw [K.zero_mul, K.zero_mul]
  | true => rw [h rfl]

/-- **Reindexing along a bijective relation.** -/
theorem rel_sum (r : A → B → Bool) (la : List A) (lb : List B) (g : A → R) (h : B → R)
    (hx : ∀ x, x ∈ la → sum K (fun y => indK K (r x y)) lb = K.one)
    (hy : ∀ y, y ∈ lb → sum K (fun x => indK K (r x y)) la = K.one)
    (hgh : ∀ x y, r x y = true → g x = h y) : sum K g la = sum K h lb := by
  calc sum K g la = sum K (fun x => K.mul (sum K (fun y => indK K (r x y)) lb) (g x)) la :=
        sum_ext_mem K _ _ la (fun x hm => by rw [hx x hm, K.one_mul])
    _ = sum K (fun x => sum K (fun y => K.mul (indK K (r x y)) (g x)) lb) la :=
        sum_ext K _ _ (fun x => sum_mul K (g x) _ lb) la
    _ = sum K (fun x => sum K (fun y => K.mul (indK K (r x y)) (h y)) lb) la :=
        sum_ext K _ _ (fun x => sum_ext K _ _ (fun y => ind_mul_eq K (r x y) _ _ (hgh x y)) lb) la
    _ = sum K (fun y => sum K (fun x => K.mul (indK K (r x y)) (h y)) la) lb := sum_swap K _ lb la
    _ = sum K (fun y => K.mul (sum K (fun x => indK K (r x y)) la) (h y)) lb :=
        sum_ext K _ _ (fun y => (sum_mul K (h y) _ la).symm) lb
    _ = sum K h lb := sum_ext_mem K _ _ lb (fun y hm => by rw [hy y hm, K.one_mul])

/-- Weighted form: only Σ_y [r x y] · g x = g x and Σ_x [r x y] · h y = h y are needed, so elements with no partner
    may stay in the lists when their weight is 0. -/
theorem rel_sum' (r : A → B → Bool) (la : List A) (lb : List B) (g : A → R) (h : B → R)
    (hx : ∀ x, K.mul (sum K (fun y => indK K (r x y)) lb) (g x) = g x)
    (hy : ∀ y, K.mul (sum K (fun x => indK K (r x y)) la) (h y) = h y)
    (hgh : ∀ x y, r x y = true → g x = h y) : sum K g la = sum K h lb := by
  calc sum K g la = sum K (fun x => K.mul (sum K (fun y => indK K (r x y)) lb) (g x)) la :=
        sum_ext K _ _ (fun x => (hx x).symm) la
    _ = sum K (fun x => sum K (fun y => K.mul (indK K (r x y)) (g x)) lb) la :=
        sum_ext K _ _ (fun x => sum_mul K (g x) _ lb) la
    _ = sum K (fun x => sum K (fun y => K.mul (indK K (r x y)) (h y)) lb) la :=
        sum_ext K _ _ (fun x => sum_ext K _ _ (fun y => ind_mul_eq K (r x y) _ _ (hgh x y)) lb) la
    _ = sum K (fun y => sum K (fun x => K.mul (indK K (r x y)) (h y)) la) lb := sum_swap K _ lb la
    _ = sum K (fun y => K.mul (sum K (fun x => indK K (r x y)) la) (h y)) lb :=
        sum_ext K _ _ (fun y => (sum_mul K (h y) _ la).symm) lb
    _ = sum K h lb := sum_ext K _ _ (fun y => hy y) lb

end LibRelSum

#print axioms LibRelSum.ind_mul_eq
#print axioms LibRelSum.rel_sum
#print axioms LibRelSum.rel_sum'
