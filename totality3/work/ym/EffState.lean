/-
  ym/EffState — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the loss as an effective number of states.
  T_n = Σ x^n over a finite list of numbers x ≥ 0 with largest element l; the loss at time n is T_n² / T_(2n).
    count_up    T_n ≤ u l^n gives T_n² ≤ u² T_(2n)
    count_low   **T_n² ≤ u T_(2n) gives T_n ≤ u l^n**, so the loss and the number of states T_n / l^n bound each other
    count_mono  the number of states does not grow with the time
    gap_of      **a loss at most u at time n gives y^n ≤ (u − 1) l^n for every other element y of the list**: a gap
    rest_dbl    **R_n ≤ ε l^n for the rest gives R_(2n) ≤ ε² l^(2n)**;  loss_dbl: the loss at time 2n is then at most (1 + ε²)²
  With u = 1.017 the second eigenvalue is at most the 0.017^(1/n) part of the first: the closing condition is a mass gap of the box
  in units of its time side.  A statement about finite lists of numbers; that the lattice partition functions are such sums is not
  proved here.  Lean 4 core only, no axioms.
-/
import ym.FluxSpec
import ym.TwistGrow
import ym.B3Box

namespace EffState

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open LinkIntegral (pwR)
open YMChain (Pos)
open FluxSpec (tr pw_dbl pw0 tr0 dbl top)

theorem pos_ge (a b : Q) (h : Pos ratR ratO a) (k : ratO.le a b) : Pos ratR ratO b :=
  ⟨ratO.le_trans _ _ _ h.1 k, fun e => h.2 (ratO.le_antisymm _ _ (by rw [e] at k; exact k) h.1)⟩

/-- T_(n+m) ≤ l^m T_n -/
theorem step (n m : Nat) (l : Q) : ∀ xs : List Q, (∀ x, x ∈ xs → ratO.le ratR.zero x) → (∀ x, x ∈ xs → ratO.le x l) →
    ratO.le (tr (n + m) xs) (ratR.mul (pwR ratR l m) (tr n xs))
  | [], _, _ => R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.mul _ ratR.zero
      lib_ring)
  | x :: xs, h0, h => by
    have a := pw0 x (h0 x (List.Mem.head _)) n
    have b := UVRec.to_sub ratR ratO _ _ (TwistGrow.pw_up x l (h0 x (List.Mem.head _)) (h x (List.Mem.head _)) m)
    have c := UVRec.to_sub ratR ratO _ _ (step n m l xs (fun y hy => h0 y (List.Mem.tail _ hy)) (fun y hy => h y (List.Mem.tail _ hy)))
    show ratO.le (ratR.add (pwR ratR x (n + m)) (tr (n + m) xs)) (ratR.mul (pwR ratR l m) (ratR.add (pwR ratR x n) (tr n xs)))
    rw [pw_dbl x n m]
    generalize pwR ratR x n = p at *
    generalize pwR ratR x m = q at *
    generalize pwR ratR l m = r at *
    generalize tr n xs = s at *
    generalize tr (n + m) xs = t at *
    exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a b) c) (by lib_ring)

/-- **few states, small loss** -/
theorem count_up (n : Nat) (l u : Q) (xs : List Q) (h0 : ∀ x, x ∈ xs → ratO.le ratR.zero x) (hl : l ∈ xs) (hu : ratO.le ratR.zero u)
    (h : ratO.le (tr n xs) (ratR.mul u (pwR ratR l n))) : ratO.le (ratR.mul (tr n xs) (tr n xs)) (ratR.mul (ratR.mul u u) (tr (n + n) xs)) := by
  have a := UVRec.to_sub ratR ratO _ _ h
  have b := UVRec.to_sub ratR ratO _ _ (top (n + n) l xs h0 hl)
  have c := tr0 n xs h0
  have d := pw0 l (h0 l hl) n
  rw [pw_dbl l n n] at b
  generalize pwR ratR l n = p at *
  generalize tr n xs = s at *
  generalize tr (n + n) xs = t at *
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ (UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a c) (ratO.mul_nonneg _ _ a (ratO.mul_nonneg _ _ hu d)))
    (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ hu hu) b)) (by lib_ring)

/-- **small loss, few states** -/
theorem count_low (n : Nat) (l u : Q) (xs : List Q) (h0 : ∀ x, x ∈ xs → ratO.le ratR.zero x) (hl : l ∈ xs) (hm : ∀ x, x ∈ xs → ratO.le x l)
    (hp : Pos ratR ratO (pwR ratR l n)) (hu : ratO.le ratR.zero u)
    (h : ratO.le (ratR.mul (tr n xs) (tr n xs)) (ratR.mul u (tr (n + n) xs))) : ratO.le (tr n xs) (ratR.mul u (pwR ratR l n)) := by
  have a := UVRec.to_sub ratR ratO _ _ h
  have b := ratO.mul_nonneg _ _ hu (UVRec.to_sub ratR ratO _ _ (step n n l xs h0 hm))
  have P := pos_ge _ _ hp (top n l xs h0 hl)
  refine B3Box.cancelN ratR ratO (tr n xs) _ _ P ?_
  generalize pwR ratR l n = p at *
  generalize tr n xs = s at *
  generalize tr (n + n) xs = t at *
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a b) (by lib_ring)

/-- the number of states does not grow -/
theorem count_mono (n m : Nat) (l u : Q) (xs : List Q) (h0 : ∀ x, x ∈ xs → ratO.le ratR.zero x) (hl : l ∈ xs) (hm : ∀ x, x ∈ xs → ratO.le x l)
    (h : ratO.le (tr n xs) (ratR.mul u (pwR ratR l n))) : ratO.le (tr (n + m) xs) (ratR.mul u (pwR ratR l (n + m))) := by
  have a := UVRec.to_sub ratR ratO _ _ (step n m l xs h0 hm)
  have b := ratO.mul_nonneg _ _ (pw0 l (h0 l hl) m) (UVRec.to_sub ratR ratO _ _ h)
  rw [pw_dbl l n m]
  generalize pwR ratR l n = p at *
  generalize pwR ratR l m = q at *
  generalize tr n xs = s at *
  generalize tr (n + m) xs = t at *
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a b) (by lib_ring)

section
variable (n : Nat) (l : Q) (rs : List Q) (hl : ratO.le ratR.zero l) (h0 : ∀ x, x ∈ rs → ratO.le ratR.zero x)
include hl h0

theorem all0 : ∀ x, x ∈ l :: rs → ratO.le ratR.zero x := fun x hx => by
  cases hx with
  | head => exact hl
  | tail _ h => exact h0 x h

/-- **the closing condition is a gap** -/
theorem gap_of (u : Q) (hm : ∀ x, x ∈ rs → ratO.le x l) (hp : Pos ratR ratO (pwR ratR l n)) (hu : ratO.le ratR.zero u)
    (h : ratO.le (ratR.mul (tr n (l :: rs)) (tr n (l :: rs))) (ratR.mul u (tr (n + n) (l :: rs)))) (y : Q) (hy : y ∈ rs) :
    ratO.le (pwR ratR y n) (ratR.mul (ratR.add u (ratR.neg ratR.one)) (pwR ratR l n)) := by
  have m : ∀ x, x ∈ l :: rs → ratO.le x l := fun x hx => by
    cases hx with
    | head => exact ratO.le_refl _
    | tail _ h => exact hm x h
  have a := UVRec.to_sub ratR ratO _ _ (count_low n l u (l :: rs) (all0 l rs hl h0) (List.Mem.head _) m hp hu h)
  have b := UVRec.to_sub ratR ratO _ _ (top n y rs h0 hy)
  have a' : ratO.le ratR.zero (ratR.add (ratR.mul u (pwR ratR l n)) (ratR.neg (ratR.add (pwR ratR l n) (tr n rs)))) := a
  generalize pwR ratR l n = p at *
  generalize pwR ratR y n = q at *
  generalize tr n rs = s at *
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a' b) (by lib_ring)

/-- **the rest is squared** -/
theorem rest_dbl (ε : Q) (he : ratO.le ratR.zero ε) (h : ratO.le (tr n rs) (ratR.mul ε (pwR ratR l n))) :
    ratO.le (tr (n + n) rs) (ratR.mul (ratR.mul ε ε) (pwR ratR l (n + n))) := by
  have a := UVRec.to_sub ratR ratO _ _ (dbl n rs h0)
  have b := UVRec.to_sub ratR ratO _ _ h
  have c := tr0 n rs h0
  have d := pw0 l hl n
  rw [pw_dbl l n n]
  generalize pwR ratR l n = p at *
  generalize tr n rs = s at *
  generalize tr (n + n) rs = t at *
  exact UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a (UVRec.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ b c) (ratO.mul_nonneg _ _ b (ratO.mul_nonneg _ _ he d)))) (by lib_ring)

/-- **the loss after one doubling of the time** -/
theorem loss_dbl (ε : Q) (he : ratO.le ratR.zero ε) (h : ratO.le (tr n rs) (ratR.mul ε (pwR ratR l n))) :
    ratO.le (ratR.mul (tr (n + n) (l :: rs)) (tr (n + n) (l :: rs)))
      (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul ε ε)) (ratR.add ratR.one (ratR.mul ε ε))) (tr (n + n + (n + n)) (l :: rs))) := by
  refine count_up (n + n) l _ (l :: rs) (all0 l rs hl h0) (List.Mem.head _) (UVRec.nn_add ratR ratO _ _ one_nn (ratO.mul_nonneg _ _ he he)) ?_
  have a := UVRec.to_sub ratR ratO _ _ (rest_dbl n l rs hl h0 ε he h)
  show ratO.le (ratR.add (pwR ratR l (n + n)) (tr (n + n) rs)) _
  generalize pwR ratR l (n + n) = p at *
  generalize tr (n + n) rs = t at *
  exact UVRec.of_cert ratR ratO _ _ _ a (by lib_ring)

end

end EffState

#print axioms EffState.step
#print axioms EffState.count_up
#print axioms EffState.count_low
#print axioms EffState.count_mono
#print axioms EffState.gap_of
#print axioms EffState.rest_dbl
#print axioms EffState.loss_dbl
