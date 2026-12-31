/-
  ym/GauWei — T45, CL1-b3 (Band0, region of BandP, step 47m-15bj): a Gaussian weight of one variable over the rational numbers, with a bounded slope and a bounded
  support.
    tb       the order of the rational numbers as a Boolean test
    ps cl    the positive part; the number x moved into [−R, R]; both change by at most the change of x
    ga       **g(x) = (1 − i c(x)²)^(M+1), c(x) = cl R x**, with i R² = 1: this is (1 − i x²)^(M+1) on [−R, R] and 0 outside
    ga_li    **its slope is at most (M + 1) i 2 R**
    ga_hi ga_lo   it is 0 for x ≥ R and for x ≤ −R
  So ym/GridOne applies to it: its sums over all grids have one value.  With i = 1/(M+1) it is near exp(−x²).  The comparison with the action of the lattice is not
  made here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridOne
import ym.ClosedOpen
import ym.ClosedCyc

namespace GauWei

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open RadMom (ab)
open HomPos (ab_mul2)
open LinkIntegral (pwR)

/-! ## the test -/

def tb (x y : Q) : Bool := ClosedCyc.isN (ratR.add y (ratR.neg x)).num

theorem tb_1 (x y : Q) (h : ratO.le x y) : tb x y = true := by
  have h' : ratPos.nn (ratR.add y (ratR.neg x)) := h
  obtain ⟨n, e⟩ := h'
  unfold tb
  rw [e]
  rfl

theorem tb_2 (x y : Q) (h : tb x y = true) : ratO.le x y := by
  obtain ⟨n, e⟩ := ClosedCyc.isN_ex _ h
  exact ⟨n, e⟩

theorem tb_3 (x y : Q) (h : tb x y = false) : ratO.le y x := by
  cases ratO.le_total x y with
  | inl a => exact Bool.noConfusion (h.symm.trans (tb_1 x y a))
  | inr a => exact a

/-! ## the positive part -/

def ps (x : Q) : Q := cond (tb ratR.zero x) x ratR.zero

theorem ps_c (x : Q) : (ps x = x ∧ ratO.le ratR.zero x) ∨ (ps x = ratR.zero ∧ ratO.le x ratR.zero) := by
  unfold ps
  cases e : tb ratR.zero x with
  | true => exact Or.inl ⟨rfl, tb_2 _ _ e⟩
  | false => exact Or.inr ⟨rfl, tb_3 _ _ e⟩

theorem ps_nn (x : Q) : ratO.le ratR.zero (ps x) := by
  cases ps_c x with
  | inl a => rw [a.1]; exact a.2
  | inr a => rw [a.1]; exact ratO.le_refl _

theorem ps_ge (x : Q) : ratO.le x (ps x) := by
  cases ps_c x with
  | inl a => rw [a.1]; exact ratO.le_refl _
  | inr a => rw [a.1]; exact a.2

theorem ps_1 (x : Q) (h : ratO.le ratR.zero x) : ps x = x := by
  cases ps_c x with
  | inl a => exact a.1
  | inr a => exact a.1.trans (ratO.le_antisymm _ _ h a.2)

theorem ps_0 (x : Q) (h : ratO.le x ratR.zero) : ps x = ratR.zero := by
  cases ps_c x with
  | inl a => exact a.1.trans (ratO.le_antisymm _ _ h a.2)
  | inr a => exact a.1

theorem ps_h (x y b : Q) (h : ratO.le (ratR.add x (ratR.neg y)) b) (b0 : ratO.le ratR.zero b) : ratO.le (ratR.add (ps x) (ratR.neg (ps y))) b := by
  cases ps_c x with
  | inl a =>
    rw [a.1]
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (ps_ge y)) ?_) h
    generalize ps y = z
    lib_ring
  | inr a =>
    rw [a.1]
    refine ratO.le_trans _ _ _ (of_cert ratR ratO _ _ _ (ps_nn y) ?_) b0
    generalize ps y = z
    lib_ring

theorem sw (x y b : Q) (h : ab ratR ratO (ratR.add x (ratR.neg y)) b) : ab ratR ratO (ratR.add y (ratR.neg x)) b := by
  have e : ratR.neg (ratR.add x (ratR.neg y)) = ratR.add y (ratR.neg x) := by lib_ring
  have e' : ratR.neg (ratR.add y (ratR.neg x)) = ratR.add x (ratR.neg y) := by lib_ring
  refine ⟨?_, ?_⟩
  · rw [← e]
    exact h.2
  · rw [e']
    exact h.1

theorem ps_li (x y b : Q) (h : ab ratR ratO (ratR.add x (ratR.neg y)) b) : ab ratR ratO (ratR.add (ps x) (ratR.neg (ps y))) b := by
  have b0 := RadMom.ab_nn ratR ratO _ _ h
  refine ⟨ps_h x y b h.1 b0, ?_⟩
  have t := ps_h y x b (sw x y b h).1 b0
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) t
  generalize ps x = u
  generalize ps y = v
  lib_ring

/-! ## the number moved into [−R, R] -/

section
variable (R : Q) (R0 : ratO.le ratR.zero R)

def cl (x : Q) : Q := ratR.add R (ratR.neg (ps (ratR.add (ratR.add R R) (ratR.neg (ps (ratR.add x R))))))

theorem cl_li (x y b : Q) (h : ab ratR ratO (ratR.add x (ratR.neg y)) b) : ab ratR ratO (ratR.add (cl R x) (ratR.neg (cl R y))) b := by
  have h1 : ab ratR ratO (ratR.add (ratR.add x R) (ratR.neg (ratR.add y R))) b := by
    have e : ratR.add (ratR.add x R) (ratR.neg (ratR.add y R)) = ratR.add x (ratR.neg y) := by lib_ring
    rw [e]
    exact h
  have h2 := sw _ _ b (ps_li _ _ b h1)
  have h3 : ab ratR ratO (ratR.add (ratR.add (ratR.add R R) (ratR.neg (ps (ratR.add x R)))) (ratR.neg (ratR.add (ratR.add R R) (ratR.neg (ps (ratR.add y R)))))) b := by
    generalize ps (ratR.add x R) = u at h2 ⊢
    generalize ps (ratR.add y R) = v at h2 ⊢
    have e : ratR.add (ratR.add (ratR.add R R) (ratR.neg u)) (ratR.neg (ratR.add (ratR.add R R) (ratR.neg v))) = ratR.add v (ratR.neg u) := by lib_ring
    rw [e]
    exact h2
  have h4 := sw _ _ b (ps_li _ _ b h3)
  unfold cl
  generalize ps (ratR.add (ratR.add R R) (ratR.neg (ps (ratR.add x R)))) = u at h4 ⊢
  generalize ps (ratR.add (ratR.add R R) (ratR.neg (ps (ratR.add y R)))) = v at h4 ⊢
  have e : ratR.add (ratR.add R (ratR.neg u)) (ratR.neg (ratR.add R (ratR.neg v))) = ratR.add v (ratR.neg u) := by lib_ring
  rw [e]
  exact h4

include R0 in
theorem cl_hi (x : Q) (h : ratO.le R x) : cl R x = R := by
  have a : ratO.le (ratR.add (ratR.add R R) (ratR.neg (ps (ratR.add x R)))) ratR.zero := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (ps_ge (ratR.add x R))) (to_sub ratR ratO _ _ h)) ?_
    generalize ps (ratR.add x R) = u
    lib_ring
  unfold cl
  rw [ps_0 _ a]
  lib_ring

include R0 in
theorem cl_lo (x : Q) (h : ratO.le x (ratR.neg R)) : cl R x = ratR.neg R := by
  have a : ratO.le (ratR.add x R) ratR.zero := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h) (by lib_ring)
  have b : ratO.le ratR.zero (ratR.add (ratR.add R R) (ratR.neg ratR.zero)) := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ R0 R0) (by lib_ring)
  unfold cl
  rw [ps_0 _ a, ps_1 _ b]
  lib_ring

/-- inside the interval the number does not move -/
theorem cl_in (x : Q) (h : ratO.le (ratR.neg R) x) (h' : ratO.le x R) : cl R x = x := by
  have a : ratO.le ratR.zero (ratR.add x R) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h) (by lib_ring)
  have b : ratO.le ratR.zero (ratR.add (ratR.add R R) (ratR.neg (ratR.add x R))) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h') (by lib_ring)
  unfold cl
  rw [ps_1 _ a, ps_1 _ b]
  lib_ring

include R0 in
theorem cl_ab (x : Q) : ab ratR ratO (cl R x) R := by
  have rr : ab ratR ratO R R := ⟨ratO.le_refl _, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ R0 R0) (by lib_ring)⟩
  cases ratO.le_total R x with
  | inl a =>
    rw [cl_hi R R0 x a]
    exact rr
  | inr a =>
    cases ratO.le_total x (ratR.neg R) with
    | inl b =>
      rw [cl_lo R R0 x b]
      refine ⟨rr.2, R2aAbs.leq ratR ratO _ _ (by lib_ring)⟩
    | inr b =>
      rw [cl_in R x b a]
      exact ⟨a, of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b) (by lib_ring)⟩

/-! ## the weight -/

variable (i : Q) (i0 : ratO.le ratR.zero i) (hi : ratR.mul i (ratR.mul R R) = ratR.one)

def eb (x : Q) : Q := ratR.add ratR.one (ratR.neg (ratR.mul i (ratR.mul (cl R x) (cl R x))))

/-- **the weight** -/
def ga (M : Nat) (x : Q) : Q := pwR ratR (eb R i x) (M + 1)

include R0 i0 hi in
theorem eb_01 (x : Q) : ratO.le ratR.zero (eb R i x) ∧ ratO.le (eb R i x) ratR.one := by
  have c := cl_ab R R0 x
  unfold eb
  generalize cl R x = z at c ⊢
  constructor
  · refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ c.1) (to_sub ratR ratO _ _ c.2))) ?_
    rw [← hi]
    lib_ring
  · refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ i0 (TwistGap.sq0 ratR ratO z)) ?_
    lib_ring

include R0 i0 hi in
theorem eb_ab (x : Q) : ab ratR ratO (eb R i x) ratR.one := by
  obtain ⟨a, b⟩ := eb_01 R R0 i i0 hi x
  exact ⟨b, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a RootLow.o1) (by
    generalize eb R i x = z
    lib_ring)⟩

theorem pw1 : ∀ n, pwR ratR ratR.one n = ratR.one
  | 0 => rfl
  | n + 1 => by
    show ratR.mul (pwR ratR ratR.one n) ratR.one = ratR.one
    rw [pw1 n]
    lib_ring

/-- the bound of the slope -/
def Lg (M : Nat) : Q := ratR.mul (cN ratR (M + 1)) (ratR.mul i (ratR.add R R))

include R0 i0 hi in
/-- **the slope of the weight** -/
theorem ga_li (M : Nat) : RiemGrid.Li (ga R i M) (Lg R i M) := fun x y b h => by
  have c := cl_li R x y b h
  have s := RadMom.ab_add ratR ratO _ _ _ _ (cl_ab R R0 x) (cl_ab R R0 y)
  have ii : ab ratR ratO i i := ⟨ratO.le_refl _, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ i0 i0) (by lib_ring)⟩
  have t := sw _ _ _ (ab_mul2 _ _ _ _ ii (ab_mul2 _ _ _ _ c s) |> ClosedOpen.ab_eq _ (ratR.add (eb R i y) (ratR.neg (eb R i x))) _ _ (by
    unfold eb
    generalize cl R x = u
    generalize cl R y = v
    lib_ring) rfl)
  have p := ClosedOpen.pw_lip _ _ ratR.one _ (eb_ab R R0 i i0 hi x) (eb_ab R R0 i i0 hi y) t M
  rw [pw1] at p
  exact ClosedOpen.ab_eq _ _ _ _ rfl (by
    unfold Lg
    generalize cN ratR (M + 1) = n
    lib_ring) p

theorem ga_0 (M : Nat) (x : Q) (h : eb R i x = ratR.zero) : ga R i M x = ratR.zero := by
  unfold ga
  rw [h]
  show ratR.mul (pwR ratR ratR.zero M) ratR.zero = ratR.zero
  generalize pwR ratR ratR.zero M = z
  lib_ring

include R0 hi in
theorem ga_hi (M : Nat) (x : Q) (h : ratO.le R x) : ga R i M x = ratR.zero := ga_0 R i M x (by
  unfold eb
  rw [cl_hi R R0 x h, hi]
  lib_ring)

include R0 hi in
theorem ga_lo (M : Nat) (x : Q) (h : ratO.le x (ratR.neg R)) : ga R i M x = ratR.zero := ga_0 R i M x (by
  unfold eb
  rw [cl_lo R R0 x h, show ratR.mul (ratR.neg R) (ratR.neg R) = ratR.mul R R by lib_ring, hi]
  lib_ring)

/-- **on the interval** -/
theorem ga_in (M : Nat) (x : Q) (h : ratO.le (ratR.neg R) x) (h' : ratO.le x R) : ga R i M x = pwR ratR (ratR.add ratR.one (ratR.neg (ratR.mul i (ratR.mul x x)))) (M + 1) := by
  unfold ga eb
  rw [cl_in R x h h']
end

end GauWei
#print axioms GauWei.tb_1
#print axioms GauWei.tb_2
#print axioms GauWei.tb_3
#print axioms GauWei.ps_c
#print axioms GauWei.ps_nn
#print axioms GauWei.ps_ge
#print axioms GauWei.ps_1
#print axioms GauWei.ps_0
#print axioms GauWei.ps_h
#print axioms GauWei.sw
#print axioms GauWei.ps_li
#print axioms GauWei.cl_li
#print axioms GauWei.cl_hi
#print axioms GauWei.cl_lo
#print axioms GauWei.cl_in
#print axioms GauWei.cl_ab
#print axioms GauWei.eb_01
#print axioms GauWei.eb_ab
#print axioms GauWei.pw1
#print axioms GauWei.ga_li
#print axioms GauWei.ga_0
#print axioms GauWei.ga_hi
#print axioms GauWei.ga_lo
#print axioms GauWei.ga_in
