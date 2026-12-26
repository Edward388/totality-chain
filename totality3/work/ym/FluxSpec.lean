/-
  ym/FluxSpec — T45, CL1-b3, step 4b, route 3 (transfer matrix): doubling the time side for a ratio of traces, without volume constants.
  In the transfer matrix picture the partition function without the time-like flux is A_n + B_n and the one with it is A_n − B_n, where
  A_n = Σ x^n over the eigenvalues of the even sector of the centre flux and B_n = Σ y^n over those of the odd sector.
    dbl         Σ y^(2n) ≤ (Σ y^n)² for y ≥ 0
    flux_dbl    **l^(2n) B_(2n) ≤ A_(2n) B_n²** for every eigenvalue l of the even sector
    flux_ratio  **B_n ≤ θ l^n implies (1 − θ²)(A_(2n) + B_(2n)) ≤ (1 + θ²)(A_(2n) − B_(2n))**
  The number of eigenvalues does not occur: no constant proportional to the volume is lost.  This is a statement about finite lists of
  numbers; that the lattice partition functions are such traces is the next step and is not proved here.
  Lean 4 core only, no axioms.
-/
import ym.RatUni

namespace FluxSpec

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open LinkIntegral (pwR)

/-- Σ x^n over a list -/
def tr (n : Nat) : List Q → Q
  | [] => ratR.zero
  | x :: l => ratR.add (pwR ratR x n) (tr n l)

theorem pw_dbl (x : Q) (n : Nat) : ∀ m, pwR ratR x (n + m) = ratR.mul (pwR ratR x n) (pwR ratR x m)
  | 0 => by
    show pwR ratR x n = ratR.mul (pwR ratR x n) ratR.one
    lib_ring
  | m + 1 => by
    show ratR.mul (pwR ratR x (n + m)) x = ratR.mul (pwR ratR x n) (ratR.mul (pwR ratR x m) x)
    rw [pw_dbl x n m]
    lib_ring

theorem pw0 (x : Q) (h : ratO.le ratR.zero x) (n : Nat) : ratO.le ratR.zero (pwR ratR x n) := ExpProdTail.pw_nn ratR ratO x h one_nn n

theorem tr0 (n : Nat) : ∀ l : List Q, (∀ x, x ∈ l → ratO.le ratR.zero x) → ratO.le ratR.zero (tr n l)
  | [], _ => ratO.le_refl _
  | x :: l, h => UVRec.nn_add ratR ratO _ _ (pw0 x (h x (List.Mem.head _)) n) (tr0 n l (fun y hy => h y (List.Mem.tail _ hy)))

theorem dbl (n : Nat) : ∀ l : List Q, (∀ x, x ∈ l → ratO.le ratR.zero x) → ratO.le (tr (n + n) l) (ratR.mul (tr n l) (tr n l))
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.mul ratR.zero ratR.zero
      lib_ring)
  | x :: l, h => by
    have a := pw0 x (h x (List.Mem.head _)) n
    have b := tr0 n l (fun y hy => h y (List.Mem.tail _ hy))
    have c := UVRec.to_sub ratR ratO _ _ (dbl n l (fun y hy => h y (List.Mem.tail _ hy)))
    have d := ratO.mul_nonneg _ _ a b
    show ratO.le (ratR.add (pwR ratR x (n + n)) (tr (n + n) l)) (ratR.mul (ratR.add (pwR ratR x n) (tr n l)) (ratR.add (pwR ratR x n) (tr n l)))
    rw [pw_dbl x n n]
    generalize pwR ratR x n = p at *
    generalize tr n l = s at *
    generalize tr (n + n) l = t at *
    exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ c (UVRec.nn_add ratR ratO _ _ d d)) (by lib_ring)

theorem top (n : Nat) (l : Q) : ∀ xs : List Q, (∀ x, x ∈ xs → ratO.le ratR.zero x) → l ∈ xs → ratO.le (pwR ratR l n) (tr n xs)
  | [], _, h => nomatch h
  | x :: xs, h0, h => by
    have a := pw0 x (h0 x (List.Mem.head _)) n
    have b := tr0 n xs (fun y hy => h0 y (List.Mem.tail _ hy))
    show ratO.le (pwR ratR l n) (ratR.add (pwR ratR x n) (tr n xs))
    cases h with
    | head =>
      generalize pwR ratR l n = p at *
      generalize tr n xs = s at *
      exact UVRec.of_cert ratR ratO _ _ _ b (by lib_ring)
    | tail _ h =>
      have c := UVRec.to_sub ratR ratO _ _ (top n l xs (fun y hy => h0 y (List.Mem.tail _ hy)) h)
      generalize pwR ratR l n = p at *
      generalize pwR ratR x n = q at *
      generalize tr n xs = s at *
      exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a c) (by lib_ring)

/-- **doubling, without a constant** -/
theorem flux_dbl (n : Nat) (l : Q) (xs ys : List Q) (hx : ∀ x, x ∈ xs → ratO.le ratR.zero x) (hy : ∀ y, y ∈ ys → ratO.le ratR.zero y) (hl : l ∈ xs) :
    ratO.le (ratR.mul (pwR ratR l (n + n)) (tr (n + n) ys)) (ratR.mul (tr (n + n) xs) (ratR.mul (tr n ys) (tr n ys))) := by
  have a := UVRec.to_sub ratR ratO _ _ (dbl n ys hy)
  have b := UVRec.to_sub ratR ratO _ _ (top (n + n) l xs hx hl)
  have c := pw0 l (hx l hl) (n + n)
  have d := tr0 n ys hy
  generalize pwR ratR l (n + n) = p at *
  generalize tr (n + n) ys = y2 at *
  generalize tr (n + n) xs = x2 at *
  generalize tr n ys = y at *
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ c a) (ratO.mul_nonneg _ _ b (ratO.mul_nonneg _ _ d d))) (by lib_ring)

/-- **the ratio of the traces after one doubling** -/
theorem flux_ratio (n : Nat) (l θ : Q) (xs ys : List Q) (hx : ∀ x, x ∈ xs → ratO.le ratR.zero x) (hy : ∀ y, y ∈ ys → ratO.le ratR.zero y) (hl : l ∈ xs)
    (hθ : ratO.le ratR.zero θ) (h : ratO.le (tr n ys) (ratR.mul θ (pwR ratR l n))) :
    ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul θ θ))) (ratR.add (tr (n + n) xs) (tr (n + n) ys)))
      (ratR.mul (ratR.add ratR.one (ratR.mul θ θ)) (ratR.add (tr (n + n) xs) (ratR.neg (tr (n + n) ys)))) := by
  have a := UVRec.to_sub ratR ratO _ _ (dbl n ys hy)
  have b := UVRec.to_sub ratR ratO _ _ (top (n + n) l xs hx hl)
  have c := pw0 l (hx l hl) n
  have d := tr0 n ys hy
  have e := UVRec.to_sub ratR ratO _ _ h
  rw [pw_dbl l n n] at b
  generalize pwR ratR l n = p at *
  generalize tr (n + n) ys = y2 at *
  generalize tr (n + n) xs = x2 at *
  generalize tr n ys = y at *
  -- y2 ≤ y² ≤ θ² p² ≤ θ² x2
  have f1 := ratO.mul_nonneg _ _ e d
  have f2 := ratO.mul_nonneg _ _ e (ratO.mul_nonneg _ _ hθ c)
  have f3 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hθ hθ) b
  have g := UVRec.nn_add ratR ratO _ _ a (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ f1 f2) f3)
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ g g) (by lib_ring)

end FluxSpec

#print axioms FluxSpec.dbl
#print axioms FluxSpec.flux_dbl
#print axioms FluxSpec.flux_ratio
