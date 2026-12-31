/-
  ym/ExpShift — T45, CL1-b3 (Band0, region of BandP, step 47m-15dv): **a constant in the exponent of the truncated exponential**.
  In ym/LinkNum the partition function is the mean of the truncated exponential of 2 λ nP − λ Ad, while ym/CellLat needs a larger constant, so that the exponent is ≥ 0.
    pair     |ex(x) ex(d) − ex(x + d)| ≤ ε at all large orders, for |x| ≤ M and |d| ≤ M of any sign
    aver     **the same for the means of a family of exponents**
    two      so if every x + d is ≥ 0, the mean of ex(x) times ex(d) lies between (1 − ε) and (1 + ε) times the mean of ex(x + d)
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ExpSwap
import ym.GridAve
import ym.ActLim
import ym.TrunProd

namespace ExpShift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open CubeMono (I I_cg)
open GaussSum (sm)
open ExpGain (ex)
open RadMom (ab)

/-- two numbers as a family -/
def tw (x y : Q) : Nat → Q
  | 0 => x
  | _ + 1 => y

/-- **a sum in the exponent** -/
theorem pair (M ε : Q) (hM : ratO.le ratR.zero M) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero) :
    ∃ N0, ∀ j x d, ab ratR ratO x M → ab ratR ratO d M → ab ratR ratO (ratR.add (ratR.mul (ex (N0 + j) x) (ex (N0 + j) d)) (ratR.neg (ex (N0 + j) (ratR.add x d)))) ε := by
  obtain ⟨N0, h⟩ := TruncErr.T_small M ε (BoxConv.nn0 hM) (BoxConv.nn0 hε) hε0 1
  refine ⟨N0, fun j x d hx hd => ?_⟩
  have t := h j
  have p := TrunProd.prod_close (N0 + j) 2 (tw x d) (fun _ => M) (fun i => by
    cases i with
    | zero => exact hx
    | succ i => exact hd)
  have e : ratR.add (ratR.mul (ex (N0 + j) x) (ex (N0 + j) d)) (ratR.neg (ex (N0 + j) (ratR.add x d))) =
      ratR.add (ratR.mul (ratR.mul ratR.one (ex (N0 + j) x)) (ex (N0 + j) d)) (ratR.neg (ex (N0 + j) (ratR.add (ratR.add ratR.zero x) d))) := by
    rw [ratR.zero_add, ratR.one_mul]
  rw [e]
  exact ⟨ratO.le_trans _ _ _ p.1 t, ratO.le_trans _ _ _ p.2 t⟩

section
variable {X : Type} (w : X → Q) (l : List X) (w0 : ∀ x, ratO.le ratR.zero (w x)) (w1 : ∀ c : Q, I ratR w l (fun _ => c) = c)

include w0 w1 in
/-- **the mean of a family** -/
theorem aver (M ε : Q) (hM : ratO.le ratR.zero M) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero) :
    ∃ N0, ∀ j (A : X → Q) d, (∀ x, ab ratR ratO (A x) M) → ab ratR ratO d M →
      ratO.le (ratR.mul (ex (N0 + j) d) (I ratR w l (fun x => ex (N0 + j) (A x)))) (ratR.add (I ratR w l (fun x => ex (N0 + j) (ratR.add (A x) d))) ε) ∧
      ratO.le (I ratR w l (fun x => ex (N0 + j) (ratR.add (A x) d))) (ratR.add (ratR.mul (ex (N0 + j) d) (I ratR w l (fun x => ex (N0 + j) (A x)))) ε) := by
  obtain ⟨N0, h⟩ := pair M ε hM hε hε0
  refine ⟨N0, fun j A d hA hd => ?_⟩
  have e1 : ratR.add (I ratR w l (fun x => ex (N0 + j) (ratR.add (A x) d))) ε = I ratR w l (fun x => ratR.add (ex (N0 + j) (ratR.add (A x) d)) ε) := by
    rw [GridAve.I_ad, w1]
  have e2 : ratR.add (ratR.mul (ex (N0 + j) d) (I ratR w l (fun x => ex (N0 + j) (A x)))) ε = I ratR w l (fun x => ratR.add (ratR.mul (ex (N0 + j) d) (ex (N0 + j) (A x))) ε) := by
    rw [GridAve.I_ad, w1, GridAve.I_ml]
  rw [e1, e2, ← GridAve.I_ml]
  refine ⟨GridAve.I_mo w l w0 _ _ (fun x _ => ?_), GridAve.I_mo w l w0 _ _ (fun x _ => ?_)⟩
  · have p := (h j (A x) d (hA x) hd).1
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ p) ?_
    generalize ex (N0 + j) (A x) = a
    generalize ex (N0 + j) d = b
    generalize ex (N0 + j) (ratR.add (A x) d) = c
    lib_ring
  · have p := (h j (A x) d (hA x) hd).2
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ p) ?_
    generalize ex (N0 + j) (A x) = a
    generalize ex (N0 + j) d = b
    generalize ex (N0 + j) (ratR.add (A x) d) = c
    lib_ring

include w0 w1 in
/-- **the two means up to a factor** -/
theorem two (M ε : Q) (hM : ratO.le ratR.zero M) (hε : ratO.le ratR.zero ε) (hε0 : ε ≠ ratR.zero) :
    ∃ N0, ∀ j (A : X → Q) d, (∀ x, ab ratR ratO (A x) M) → ab ratR ratO d M → (∀ x, ratO.le ratR.zero (ratR.add (A x) d)) →
      ratO.le (ratR.mul (ex (N0 + j) d) (I ratR w l (fun x => ex (N0 + j) (A x)))) (ratR.mul (ratR.add ratR.one ε) (I ratR w l (fun x => ex (N0 + j) (ratR.add (A x) d)))) ∧
      ratO.le (ratR.mul (ratR.add ratR.one (ratR.neg ε)) (I ratR w l (fun x => ex (N0 + j) (ratR.add (A x) d)))) (ratR.mul (ex (N0 + j) d) (I ratR w l (fun x => ex (N0 + j) (A x)))) := by
  obtain ⟨N0, h⟩ := aver w l w0 w1 M ε hM hε hε0
  refine ⟨N0, fun j A d hA hd hn => ?_⟩
  obtain ⟨a, b⟩ := h j A d hA hd
  have g : ratO.le ratR.one (I ratR w l (fun x => ex (N0 + j) (ratR.add (A x) d))) :=
    ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (w1 ratR.one).symm) (GridAve.I_mo w l w0 _ _ (fun x _ => ActLim.ex_one_le _ (hn x) _))
  have g' := ratO.mul_nonneg _ _ hε (to_sub ratR ratO _ _ g)
  generalize I ratR w l (fun x => ex (N0 + j) (ratR.add (A x) d)) = u at a b g' ⊢
  generalize ratR.mul (ex (N0 + j) d) (I ratR w l (fun x => ex (N0 + j) (A x))) = v at a b ⊢
  exact ⟨of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) g') (by lib_ring),
    of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ b) g') (by lib_ring)⟩
end

end ExpShift
#print axioms ExpShift.pair
#print axioms ExpShift.aver
#print axioms ExpShift.two
