/-
  ym/LinkBmp — T45, CL1-b3 (Band0, region of BandP, step 47m-15cv): **a product of powers as the function of a cell**.
  z l in [0, 1] is thought of as (1 + re (b_l* y_l)) / 2, b the base of the cell and y the configuration; so the function is a polynomial of the configuration.
    bern     1 − k u ≤ (1 − u)^k
    far1     x^k (1 + k u) ≤ 1 for 0 ≤ x ≤ 1 − u
    pr       Π_l (z l)^k, between 0 and 1
    near     **pr ≥ 1 − n k u if every z l ≥ 1 − u**, n the number of links
    far      **2^(k₂) pr ≤ 1 for k = k₁ k₂ if some z l ≤ 1 − u with k₁ u ≥ 1**
  So for u₁ n k ≤ 1/2 and u₂ ≥ 1/k₁ the function is at least 1/2 on the small cell and at most 2^(−k₂) outside the large one.  Its mean over the group is not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FunAve
import ym.FamLim
import ym.GapClose
import ym.GapIterR

namespace LinkBmp

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open LinkIntegral (pwR)

theorem o1 : ratO.le ratR.zero ratR.one := GaussPos.one_nn ratR ratO

/-- **one power near 1** -/
theorem bern (u : Q) (u1 : ratO.le u ratR.one) : ∀ k, ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (cN ratR k) u))) (pwR ratR (ratR.add ratR.one (ratR.neg u)) k)
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add ratR.one (ratR.neg (ratR.mul ratR.zero u)) = ratR.one
    lib_ring)
  | k + 1 => by
    have a := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (bern u u1 k)) (to_sub ratR ratO _ _ u1)
    have b := ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO o1 k) (TwistGap.sq0 ratR ratO u)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
    show ratR.add (ratR.mul (pwR ratR (ratR.add ratR.one (ratR.neg u)) k) (ratR.add ratR.one (ratR.neg u))) (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.add ratR.one (cN ratR k)) u)))) = _
    generalize pwR ratR (ratR.add ratR.one (ratR.neg u)) k = p
    generalize cN ratR k = c
    lib_ring

/-- **one power away from 1** -/
theorem far1 (x u : Q) (x0 : ratO.le ratR.zero x) (u0 : ratO.le ratR.zero u) (h : ratO.le x (ratR.add ratR.one (ratR.neg u))) : ∀ k, ratO.le (ratR.mul (pwR ratR x k) (ratR.add ratR.one (ratR.mul (cN ratR k) u))) ratR.one
  | 0 => R2aAbs.leq ratR ratO _ _ (by
    show ratR.mul ratR.one (ratR.add ratR.one (ratR.mul ratR.zero u)) = ratR.one
    lib_ring)
  | k + 1 => by
    have p0 := GapIterR.pw_nn x x0 k
    have c0 := SU2CharExp.cN_nn ratR ratO o1 (k + 1)
    have a := to_sub ratR ratO _ _ (far1 x u x0 u0 h k)
    have b := ratO.mul_nonneg _ _ p0 (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ h) (nn_add ratR ratO _ _ o1 (ratO.mul_nonneg _ _ c0 u0)))
    have c := ratO.mul_nonneg _ _ p0 (ratO.mul_nonneg _ _ c0 (TwistGap.sq0 ratR ratO u))
    have e : cN ratR (k + 1) = ratR.add ratR.one (cN ratR k) := rfl
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a b) c) ?_
    show ratR.add ratR.one (ratR.neg (ratR.mul (ratR.mul (pwR ratR x k) x) (ratR.add ratR.one (ratR.mul (cN ratR (k + 1)) u)))) = _
    rw [e]
    generalize pwR ratR x k = p
    generalize cN ratR k = c
    lib_ring

/-- a high power away from 1 -/
theorem far2 (x u : Q) (k1 k2 : Nat) (x0 : ratO.le ratR.zero x) (u0 : ratO.le ratR.zero u) (h : ratO.le x (ratR.add ratR.one (ratR.neg u))) (hk : ratO.le ratR.one (ratR.mul (cN ratR k1) u)) :
    ratO.le (ratR.mul (pwR ratR (ratR.add ratR.one ratR.one) k2) (pwR ratR x (k1 * k2))) ratR.one := by
  have p0 := GapIterR.pw_nn x x0 k1
  have a : ratO.le (ratR.mul (ratR.add ratR.one ratR.one) (pwR ratR x k1)) ratR.one := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (far1 x u x0 u0 h k1)) (ratO.mul_nonneg _ _ p0 (to_sub ratR ratO _ _ hk))) ?_
    generalize pwR ratR x k1 = p
    generalize cN ratR k1 = c
    lib_ring
  rw [FamLim.pw_mulQ, ← FamLim.pw_mulR]
  exact GapClose.pw_le_one _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ o1 o1) p0) a k2

section
variable {A : Type} (k : Nat) (z : A → Q)

/-- **the function of a cell** -/
def pr : List A → Q
  | [] => ratR.one
  | a :: l => ratR.mul (pwR ratR (z a) k) (pr l)

variable (z0 : ∀ a, ratO.le ratR.zero (z a)) (z1 : ∀ a, ratO.le (z a) ratR.one)

include z0 in
theorem pr_nn : ∀ l, ratO.le ratR.zero (pr k z l)
  | [] => o1
  | a :: l => ratO.mul_nonneg _ _ (GapIterR.pw_nn _ (z0 a) k) (pr_nn l)

include z0 z1 in
theorem pr_1 : ∀ l, ratO.le (pr k z l) ratR.one
  | [] => ratO.le_refl _
  | a :: l => by
    have p := to_sub ratR ratO _ _ (GapClose.pw_le_one _ (z0 a) (z1 a) k)
    have q := ratO.mul_nonneg _ _ (GapIterR.pw_nn _ (z0 a) k) (to_sub ratR ratO _ _ (pr_1 l))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ p q) ?_
    show ratR.add ratR.one (ratR.neg (ratR.mul (pwR ratR (z a) k) (pr k z l))) = _
    generalize pwR ratR (z a) k = x
    generalize pr k z l = y
    lib_ring

include z0 z1 in
/-- **on the small cell** -/
theorem near (u : Q) (u1 : ratO.le u ratR.one) : ∀ l, (∀ a, a ∈ l → ratO.le (ratR.add ratR.one (ratR.neg u)) (z a)) → ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (cN ratR l.length) (ratR.mul (cN ratR k) u)))) (pr k z l)
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.add ratR.one (ratR.neg (ratR.mul ratR.zero (ratR.mul (cN ratR k) u))) = ratR.one
    generalize ratR.mul (cN ratR k) u = v
    lib_ring)
  | a :: l, h => by
    have p := ratO.le_trans _ _ _ (bern u u1 k) (GapSmall.pw_mono _ _ (to_sub ratR ratO _ _ u1) (h a (List.Mem.head _)) k)
    have q := near u u1 l (fun b hb => h b (List.Mem.tail _ hb))
    have s := ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (GapClose.pw_le_one _ (z0 a) (z1 a) k)) (to_sub ratR ratO _ _ (pr_1 k z z0 z1 l))
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ p) (to_sub ratR ratO _ _ q)) s) ?_
    show ratR.add (ratR.mul (pwR ratR (z a) k) (pr k z l)) (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.mul (ratR.add ratR.one (cN ratR l.length)) (ratR.mul (cN ratR k) u))))) = _
    generalize pwR ratR (z a) k = x
    generalize pr k z l = y
    generalize ratR.mul (cN ratR k) u = v
    generalize cN ratR l.length = n
    lib_ring

include z0 z1 in
/-- one factor bounds the product -/
theorem pr_le (a : A) : ∀ l, a ∈ l → ratO.le (pr k z l) (pwR ratR (z a) k)
  | [], h => nomatch h
  | b :: l, h => by
    cases h with
    | head =>
      refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (GapIterR.pw_nn _ (z0 a) k) (to_sub ratR ratO _ _ (pr_1 k z z0 z1 l))) ?_
      show ratR.add (pwR ratR (z a) k) (ratR.neg (ratR.mul (pwR ratR (z a) k) (pr k z l))) = _
      generalize pwR ratR (z a) k = x
      generalize pr k z l = y
      lib_ring
    | tail _ h =>
      refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (pr_nn k z z0 l) (to_sub ratR ratO _ _ (GapClose.pw_le_one _ (z0 b) (z1 b) k))) ?_) (pr_le a l h)
      show ratR.add (pr k z l) (ratR.neg (ratR.mul (pwR ratR (z b) k) (pr k z l))) = _
      generalize pwR ratR (z b) k = x
      generalize pr k z l = y
      lib_ring
end

/-- **outside the large cell** -/
theorem far {A : Type} (k1 k2 : Nat) (z : A → Q) (z0 : ∀ a, ratO.le ratR.zero (z a)) (z1 : ∀ a, ratO.le (z a) ratR.one) (u : Q) (u0 : ratO.le ratR.zero u) (hk : ratO.le ratR.one (ratR.mul (cN ratR k1) u))
    (l : List A) (a : A) (ha : a ∈ l) (h : ratO.le (z a) (ratR.add ratR.one (ratR.neg u))) : ratO.le (ratR.mul (pwR ratR (ratR.add ratR.one ratR.one) k2) (pr (k1 * k2) z l)) ratR.one :=
  ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO _ (GapIterR.pw_nn _ (nn_add ratR ratO _ _ o1 o1) k2) (pr_le (k1 * k2) z z0 z1 a l ha)) (far2 (z a) u k1 k2 (z0 a) u0 h hk)

end LinkBmp
#print axioms LinkBmp.o1
#print axioms LinkBmp.bern
#print axioms LinkBmp.far1
#print axioms LinkBmp.far2
#print axioms LinkBmp.pr_nn
#print axioms LinkBmp.pr_1
#print axioms LinkBmp.near
#print axioms LinkBmp.pr_le
#print axioms LinkBmp.far
