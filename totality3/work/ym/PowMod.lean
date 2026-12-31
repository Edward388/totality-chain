/-
  ym/PowMod — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 29): how much the powers of a kernel change.
  D x y is a relation between points (one link is moved a little).
    Mo ε f     f y ≤ f x + ε when D x y
    pow_a, pow_b   if V is between 0 and 1 and changes by at most ε in each variable, so do all powers, for a weight of mass at most 1
    f_st, f_di, f_sq, f_so   **the four families of functions in ym/UnNa.Ns, multiplied by g, change by at most 3 ε, whatever the power is**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.UnNa

namespace PowMod

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open CellLoss (pow)
open CubeMono (I I_cg I_c I_ad I_mo I_nn)
open MeasLoss (ml)

section
variable {A : Type} (D : A → A → Prop)

def U1 (f : A → Q) : Prop := ∀ x, ratO.le ratR.zero (f x) ∧ ratO.le (f x) ratR.one
def Mo (ε : Q) (f : A → Q) : Prop := ∀ x y, D x y → ratO.le (f y) (ratR.add (f x) ε)

theorem u1_mu (f h : A → Q) (a : U1 f) (b : U1 h) : U1 (fun x => ratR.mul (f x) (h x)) := fun x =>
  ⟨ratO.mul_nonneg _ _ (a x).1 (b x).1, ratO.le_trans _ _ _ (ml _ _ _ (a x).1 (b x).2) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (by lib_ring : ratR.mul (f x) ratR.one = f x)) (a x).2)⟩

theorem mo_mu (ε ε' : Q) (e0 : ratO.le ratR.zero ε) (e0' : ratO.le ratR.zero ε') (f h : A → Q) (a : U1 f) (b : U1 h) (c : Mo D ε f) (d : Mo D ε' h) :
    Mo D (ratR.add ε ε') (fun x => ratR.mul (f x) (h x)) := fun x y k => by
  have h1 := ratO.mul_nonneg _ _ (b y).1 (to_sub ratR ratO _ _ (c x y k))
  have h2 := ratO.mul_nonneg _ _ (a x).1 (to_sub ratR ratO _ _ (d x y k))
  have h3 := ratO.mul_nonneg _ _ e0 (to_sub ratR ratO _ _ (b y).2)
  have h4 := ratO.mul_nonneg _ _ e0' (to_sub ratR ratO _ _ (a x).2)
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ h1 h2) (nn_add ratR ratO _ _ h3 h4)) (by first | lib_ring | (dsimp only; lib_ring))

/-- a constant factor -/
theorem mo_c (ε c : Q) (e0 : ratO.le ratR.zero ε) (c0 : ratO.le ratR.zero c) (c1 : ratO.le c ratR.one) (f : A → Q) (a : Mo D ε f) : Mo D ε (fun x => ratR.mul c (f x)) := fun x y k =>
  of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ c0 (to_sub ratR ratO _ _ (a x y k))) (ratO.mul_nonneg _ _ e0 (to_sub ratR ratO _ _ c1))) (by first | lib_ring | (dsimp only; lib_ring))

variable {B : Type} (W : B → Q) (l : List B) (W0 : ∀ z, ratO.le ratR.zero (W z)) (W1 : ratO.le (I ratR W l (fun _ => ratR.one)) ratR.one)

include W0 W1 in
theorem u1_I (F : A → B → Q) (h : ∀ z, U1 (fun x => F x z)) : U1 (fun x => I ratR W l (F x)) := fun x =>
  ⟨I_nn ratR ratO W l W0 _ (fun z => (h z x).1), ratO.le_trans _ _ _ (I_mo ratR ratO W l W0 _ (fun _ => ratR.one) (fun z => (h z x).2)) W1⟩

include W0 W1 in
theorem mo_I (ε : Q) (e0 : ratO.le ratR.zero ε) (F : A → B → Q) (h : ∀ z, Mo D ε (fun x => F x z)) : Mo D ε (fun x => I ratR W l (F x)) := fun x y k => by
  have a := I_mo ratR ratO W l W0 (F y) (fun z => ratR.add (F x z) ε) (fun z => h z x y k)
  rw [I_ad, NaProd.I_k W l ε] at a
  have b := ratO.mul_nonneg _ _ e0 (to_sub ratR ratO _ _ W1)
  exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) b) (by first | lib_ring | (dsimp only; lib_ring))
end

section
variable {A : Type} (D : A → A → Prop) (W : A → Q) (l : List A) (W0 : ∀ z, ratO.le ratR.zero (W z)) (W1 : ratO.le (I ratR W l (fun _ => ratR.one)) ratR.one)
  (V : A → A → Q) (V1 : ∀ x y, ratO.le ratR.zero (V x y) ∧ ratO.le (V x y) ratR.one) (ε : Q) (e0 : ratO.le ratR.zero ε)
  (Va : ∀ y, Mo D ε (fun x => V x y)) (Vb : ∀ x, Mo D ε (V x))

include W0 W1 V1 in
theorem pow_1 : ∀ k x y, ratO.le ratR.zero (pow ratR W V l k x y) ∧ ratO.le (pow ratR W V l k x y) ratR.one
  | 0, x, y => V1 x y
  | k + 1, x, y => u1_I W l W0 W1 (fun x z => ratR.mul (V x z) (pow ratR W V l k z y)) (fun z => u1_mu (fun x => V x z) (fun _ => pow ratR W V l k z y) (fun x => V1 x z) (fun _ => pow_1 k z y)) x

include W0 W1 V1 e0 Va in
/-- **the first variable** -/
theorem pow_a : ∀ k y, Mo D ε (fun x => pow ratR W V l k x y)
  | 0, y => Va y
  | k + 1, y => mo_I D W l W0 W1 ε e0 (fun x z => ratR.mul (V x z) (pow ratR W V l k z y)) (fun z x x' d => by
      have p := pow_1 W l W0 W1 V V1 k z y
      have a := mo_c D ε _ e0 p.1 p.2 _ (Va z) x x' d
      exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a) (by first | lib_ring | (dsimp only; lib_ring)))

include W0 W1 V1 e0 Vb in
/-- **the second variable** -/
theorem pow_b : ∀ k x, Mo D ε (pow ratR W V l k x)
  | 0, x => Vb x
  | k + 1, x => mo_I D W l W0 W1 ε e0 (fun y z => ratR.mul (V x z) (pow ratR W V l k z y)) (fun z => mo_c D ε _ e0 (V1 x z).1 (V1 x z).2 _ (pow_b k z))

variable (g : A → Q) (g1 : U1 g) (gm : Mo D ε g)

include W0 W1 V1 e0 Va Vb g1 gm in
theorem f_st (k : Nat) (p q : A) : Mo D (ratR.add ε (ratR.add ε ε)) (fun z => ratR.mul (g z) (ratR.mul (V p z) (pow ratR W V l k z q))) :=
  mo_mu D _ _ e0 (nn_add ratR ratO _ _ e0 e0) _ _ g1 (u1_mu _ _ (V1 p) (fun z => pow_1 W l W0 W1 V V1 k z q)) gm
    (mo_mu D _ _ e0 e0 _ _ (V1 p) (fun z => pow_1 W l W0 W1 V V1 k z q) (Vb p) (pow_a D W l W0 W1 V V1 ε e0 Va k q))

include W0 W1 V1 e0 Va Vb g1 gm in
theorem f_di (n : Nat) : Mo D (ratR.add ε (ratR.add ε ε)) (fun p => ratR.mul (g p) (pow ratR W V l n p p)) :=
  mo_mu D _ _ e0 (nn_add ratR ratO _ _ e0 e0) _ _ g1 (fun p => pow_1 W l W0 W1 V V1 n p p) gm (fun x y d => by
    have a := pow_a D W l W0 W1 V V1 ε e0 Va n y x y d
    have b := pow_b D W l W0 W1 V V1 ε e0 Vb n x x y d
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) (by first | lib_ring | (dsimp only; lib_ring)))

include W0 W1 V1 e0 Vb g1 gm in
theorem f_sq (n : Nat) (p : A) : Mo D (ratR.add ε (ratR.add ε ε)) (fun q => ratR.mul (g q) (ratR.mul (pow ratR W V l n p q) (pow ratR W V l n p q))) :=
  mo_mu D _ _ e0 (nn_add ratR ratO _ _ e0 e0) _ _ g1 (u1_mu _ _ (pow_1 W l W0 W1 V V1 n p) (pow_1 W l W0 W1 V V1 n p)) gm
    (mo_mu D _ _ e0 e0 _ _ (pow_1 W l W0 W1 V V1 n p) (pow_1 W l W0 W1 V V1 n p) (pow_b D W l W0 W1 V V1 ε e0 Vb n p) (pow_b D W l W0 W1 V V1 ε e0 Vb n p))

include W0 W1 V1 in
theorem so_1 (n : Nat) : U1 (fun p => I ratR W l (fun q => ratR.mul (pow ratR W V l n p q) (pow ratR W V l n p q))) :=
  u1_I W l W0 W1 (fun p q => ratR.mul (pow ratR W V l n p q) (pow ratR W V l n p q)) (fun q => u1_mu _ _ (fun p => pow_1 W l W0 W1 V V1 n p q) (fun p => pow_1 W l W0 W1 V V1 n p q))

include W0 W1 V1 e0 Va g1 gm in
theorem f_so (n : Nat) : Mo D (ratR.add ε (ratR.add ε ε)) (fun p => ratR.mul (g p) (I ratR W l (fun q => ratR.mul (pow ratR W V l n p q) (pow ratR W V l n p q)))) :=
  mo_mu D _ _ e0 (nn_add ratR ratO _ _ e0 e0) _ _ g1 (so_1 W l W0 W1 V V1 n) gm
    (mo_I D W l W0 W1 _ (nn_add ratR ratO _ _ e0 e0) (fun p q => ratR.mul (pow ratR W V l n p q) (pow ratR W V l n p q))
      (fun q => mo_mu D _ _ e0 e0 _ _ (fun p => pow_1 W l W0 W1 V V1 n p q) (fun p => pow_1 W l W0 W1 V V1 n p q) (pow_a D W l W0 W1 V V1 ε e0 Va n q) (pow_a D W l W0 W1 V V1 ε e0 Va n q)))
end

end PowMod
#print axioms PowMod.u1_mu
#print axioms PowMod.mo_mu
#print axioms PowMod.mo_c
#print axioms PowMod.u1_I
#print axioms PowMod.mo_I
#print axioms PowMod.pow_1
#print axioms PowMod.pow_a
#print axioms PowMod.pow_b
#print axioms PowMod.f_st
#print axioms PowMod.f_di
#print axioms PowMod.f_sq
#print axioms PowMod.so_1
#print axioms PowMod.f_so
