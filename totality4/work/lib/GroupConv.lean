/-
  lib/GroupConv.lean — T46 shared library (G861–G862): Haar sum and convolution on a finite group.

  els lists G with each element once (OneHotK). The finite sum μ f = Σ_{g∈els} f g has all the properties of a Haar functional:
    haar_left / haar_right / haar_inv     Σ f(xg) = Σ f(gx) = Σ f(g⁻¹) = Σ f(g)
  (linearity and Fubini are LibSum.mul_sum, sum_add, sum_swap.) Fills the μ hypotheses (hl, hfub) of agent3 ym/Block2D for finite groups such as 2I.
    conv f g x = Σ_y f(y) g(y⁻¹x)
    conv_assoc                            (f*g)*h = f*(g*h)
    conv_comm_class                       if f is a class function (f(yxy⁻¹) = f(x)) then f*g = g*f
  Any commutative semiring. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RepOps

namespace LibGroupConv
open LibSum LibSemi LibGS LibLegSum LibSchur LibRepOps

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G)

theorem inv_inv (g : G) : Gp.inv (Gp.inv g) = g :=
  calc Gp.inv (Gp.inv g) = Gp.mul (Gp.inv (Gp.inv g)) (Gp.mul (Gp.inv g) g) := by rw [Gp.inv_mul, Gp.mul_one]
    _ = Gp.mul (Gp.mul (Gp.inv (Gp.inv g)) (Gp.inv g)) g := (Gp.assoc _ _ _).symm
    _ = g := by rw [Gp.inv_mul, Gp.one_mul]

variable [DecidableEq G] (els : List G) (hall : ∀ z, OneHotK K els z)

include hall in
theorem haar_left (x : G) (f : G → R) : sum K (fun g => f (Gp.mul x g)) els = sum K f els :=
  reindex_bij K els hall (Gp.mul x) (Gp.mul (Gp.inv x))
    (fun y => by rw [← Gp.assoc, Gp.mul_inv, Gp.one_mul]) (fun y => by rw [← Gp.assoc, Gp.inv_mul, Gp.one_mul]) f

include hall in
theorem haar_right (x : G) (f : G → R) : sum K (fun g => f (Gp.mul g x)) els = sum K f els :=
  reindex_bij K els hall (fun g => Gp.mul g x) (fun g => Gp.mul g (Gp.inv x))
    (fun y => by show Gp.mul (Gp.mul y (Gp.inv x)) x = y; rw [Gp.assoc, Gp.inv_mul, Gp.mul_one])
    (fun y => by show Gp.mul (Gp.mul y x) (Gp.inv x) = y; rw [Gp.assoc, Gp.mul_inv, Gp.mul_one]) f

include hall in
theorem haar_inv (f : G → R) : sum K (fun g => f (Gp.inv g)) els = sum K f els :=
  reindex_bij K els hall Gp.inv Gp.inv (inv_inv Gp) (inv_inv Gp) f

/-- Convolution. -/
def conv (f g : G → R) (x : G) : R := sum K (fun y => K.mul (f y) (g (Gp.mul (Gp.inv y) x))) els

include hall in
/-- **Associativity.** -/
theorem conv_assoc (f g h : G → R) (x : G) :
    conv K Gp els (conv K Gp els f g) h x = conv K Gp els f (conv K Gp els g h) x := by
  -- left side: Σ_y Σ_z f(z) g(z⁻¹y) h(y⁻¹x)
  show sum K (fun y => K.mul (sum K (fun z => K.mul (f z) (g (Gp.mul (Gp.inv z) y))) els) (h (Gp.mul (Gp.inv y) x))) els
    = sum K (fun z => K.mul (f z) (sum K (fun w => K.mul (g w) (h (Gp.mul (Gp.inv w) (Gp.mul (Gp.inv z) x)))) els)) els
  have e1 : ∀ y, K.mul (sum K (fun z => K.mul (f z) (g (Gp.mul (Gp.inv z) y))) els) (h (Gp.mul (Gp.inv y) x))
      = sum K (fun z => K.mul (f z) (K.mul (g (Gp.mul (Gp.inv z) y)) (h (Gp.mul (Gp.inv y) x)))) els := by
    intro y
    rw [sum_mul]
    exact sum_ext K _ _ (fun z => K.mul_assoc _ _ _) els
  rw [sum_ext K _ _ e1 els, sum_swap]
  refine sum_ext K _ _ (fun z => ?_) els
  rw [← mul_sum]
  refine congrArg (K.mul (f z)) ?_
  rw [← haar_left K Gp els hall z]
  refine sum_ext K _ _ (fun w => ?_) els
  show K.mul (g (Gp.mul (Gp.inv z) (Gp.mul z w))) (h (Gp.mul (Gp.inv (Gp.mul z w)) x)) = _
  rw [← Gp.assoc, Gp.inv_mul, Gp.one_mul, inv_mul_eq, Gp.assoc]

include hall in
/-- **Convolution with a class function commutes.** -/
theorem conv_comm_class (f g : G → R) (hf : ∀ x y, f (Gp.mul (Gp.mul y x) (Gp.inv y)) = f x) (x : G) :
    conv K Gp els f g x = conv K Gp els g f x := by
  unfold conv
  -- y ↦ x y⁻¹
  have hb := reindex_bij K els hall (fun y => Gp.mul x (Gp.inv y)) (fun z => Gp.mul (Gp.inv z) x)
    (fun z => by
      show Gp.mul x (Gp.inv (Gp.mul (Gp.inv z) x)) = z
      rw [inv_mul_eq, inv_inv, ← Gp.assoc, Gp.mul_inv, Gp.one_mul])
    (fun y => by
      show Gp.mul (Gp.inv (Gp.mul x (Gp.inv y))) x = y
      rw [inv_mul_rev, inv_inv])
    (fun y => K.mul (f y) (g (Gp.mul (Gp.inv y) x)))
  rw [← hb]
  refine sum_ext K _ _ (fun y => ?_) els
  show K.mul (f (Gp.mul x (Gp.inv y))) (g (Gp.mul (Gp.inv (Gp.mul x (Gp.inv y))) x)) = K.mul (g y) (f (Gp.mul (Gp.inv y) x))
  rw [inv_mul_rev, inv_inv, K.mul_comm]
  refine congrArg (K.mul (g y)) ?_
  have := hf (Gp.mul x (Gp.inv y)) (Gp.inv y)
  rw [inv_inv] at this
  rw [← this, ← Gp.assoc (Gp.inv y) x (Gp.inv y), Gp.assoc (Gp.mul (Gp.inv y) x) (Gp.inv y) y, Gp.inv_mul, Gp.mul_one]

end LibGroupConv

#print axioms LibGroupConv.inv_inv
#print axioms LibGroupConv.haar_left
#print axioms LibGroupConv.haar_right
#print axioms LibGroupConv.haar_inv
#print axioms LibGroupConv.conv_assoc
#print axioms LibGroupConv.conv_comm_class
