/-
  ym/ModeProd — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b1): the loss of a product of kernels, and of a kernel
  which is close to a product.
    pow_rr    the powers of the product kernel V ⊗ V' are the products of the powers
    Los R     the statement (tr V^(n+1))² ≤ R ΣΣ (V^(n+1)(p,q))², R ≥ 0
    los_rr    **Los R for V and Los R' for V' give Los (R R') for V ⊗ V'**: a bound for each mode gives one for the box, and the product of the
              bounds of the modes decides whether it depends on the box
    los_near  if U is, up to a constant c, between V ⊗ V' and ρ (V ⊗ V'), the loss of U is at most ρ^(2(n+1)) R R'
  With R the loss of the flat directions and R' the loss of the Gaussian modes this is the scheme of BandPoly.BandP.  That the kernel of a
  box is of this form in suitable coordinates is not proved here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LossOrd

namespace ModeProd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open GaussSum CellLoss CubeMono PushProd
open HolMove (kk)

variable {A B : Type} (w : A → Q) (l : List A) (V : A → A → Q) (w' : B → Q) (l' : List B) (V' : B → B → Q)

/-- a product of sums -/
theorem I_mu (f : A → Q) (g : B → Q) : I ratR (ww ratR w w') (px l' l) (fun p => ratR.mul (f p.1) (g p.2)) = ratR.mul (I ratR w l f) (I ratR w' l' g) := by
  rw [I_pr ratR w l w' l']
  refine (I_cg ratR w l _ (fun x => ratR.mul (I ratR w' l' g) (f x)) (fun x => ?_)).trans ?_
  · exact (I_c ratR w' l' (f x) g).trans (ratR.mul_comm _ _)
  · exact (I_c ratR w l (I ratR w' l' g) f).trans (ratR.mul_comm _ _)

/-- **the powers of a product** -/
theorem pow_rr : ∀ n (p q : A × B), pow ratR (ww ratR w w') (rr ratR V V') (px l' l) n p q = ratR.mul (pow ratR w V l n p.1 q.1) (pow ratR w' V' l' n p.2 q.2)
  | 0, _, _ => rfl
  | n + 1, p, q => by
    show I ratR (ww ratR w w') (px l' l) (fun z => ratR.mul (rr ratR V V' p z) (pow ratR (ww ratR w w') (rr ratR V V') (px l' l) n z q)) =
      ratR.mul (I ratR w l (fun z => ratR.mul (V p.1 z) (pow ratR w V l n z q.1))) (I ratR w' l' (fun z => ratR.mul (V' p.2 z) (pow ratR w' V' l' n z q.2)))
    rw [← I_mu]
    refine I_cg ratR _ _ _ _ (fun z => ?_)
    rw [pow_rr n z q]
    show ratR.mul (ratR.mul (V p.1 z.1) (V' p.2 z.2)) _ = _
    generalize V p.1 z.1 = a
    generalize V' p.2 z.2 = b
    generalize pow ratR w V l n z.1 q.1 = c
    generalize pow ratR w' V' l' n z.2 q.2 = d
    lib_ring

/-- the trace and the sum of the squares of the power -/
def T (n : Nat) : Q := I ratR w l (fun p => pow ratR w V l n p p)
def S (n : Nat) : Q := I ratR w l (fun p => I ratR w l (fun q => ratR.mul (pow ratR w V l n p q) (pow ratR w V l n p q)))

theorem T_rr (n : Nat) : T (ww ratR w w') (px l' l) (rr ratR V V') n = ratR.mul (T w l V n) (T w' l' V' n) := by
  unfold T
  rw [← I_mu]
  exact I_cg ratR _ _ _ _ (fun p => pow_rr w l V w' l' V' n p p)

theorem S_rr (n : Nat) : S (ww ratR w w') (px l' l) (rr ratR V V') n = ratR.mul (S w l V n) (S w' l' V' n) := by
  unfold S
  rw [← I_mu]
  refine I_cg ratR _ _ _ _ (fun p => ?_)
  rw [← I_mu]
  refine I_cg ratR _ _ _ _ (fun q => ?_)
  rw [pow_rr]
  generalize pow ratR w V l n p.1 q.1 = c
  generalize pow ratR w' V' l' n p.2 q.2 = d
  lib_ring

/-- the loss is at most R -/
def Los (n : Nat) (R : Q) : Prop := ratO.le ratR.zero R ∧ ratO.le (ratR.mul (T w l V n) (T w l V n)) (ratR.mul R (S w l V n))

theorem S_nn (w0 : ∀ z, ratO.le ratR.zero (w z)) (n : Nat) : ratO.le ratR.zero (S w l V n) :=
  I_nn ratR ratO w l w0 _ (fun _ => I_nn ratR ratO w l w0 _ (fun _ => SphPos.sq0 _))

/-- **the bounds of the loss are multiplied** -/
theorem los_rr (w0 : ∀ z, ratO.le ratR.zero (w z)) (n : Nat) (R R' : Q) (h : Los w l V n R) (h' : Los w' l' V' n R') :
    Los (ww ratR w w') (px l' l) (rr ratR V V') n (ratR.mul R R') := by
  refine ⟨ratO.mul_nonneg _ _ h.1 h'.1, ?_⟩
  rw [T_rr, S_rr]
  have s := ratO.mul_nonneg _ _ h.1 (S_nn w l V w0 n)
  have a := ratO.mul_nonneg _ _ s (to_sub ratR ratO _ _ h'.2)
  have b := ratO.mul_nonneg _ _ (SphPos.sq0 (T w' l' V' n)) (to_sub ratR ratO _ _ h.2)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) ?_
  generalize T w l V n = x1
  generalize T w' l' V' n = x2
  generalize S w l V n = x3
  generalize S w' l' V' n = x4
  lib_ring

/-- **a kernel close to a product** -/
theorem los_near (w0 : ∀ z, ratO.le ratR.zero (w z)) (w0' : ∀ z, ratO.le ratR.zero (w' z)) (V0 : ∀ x y, ratO.le ratR.zero (V x y)) (V0' : ∀ x y, ratO.le ratR.zero (V' x y))
    (U : A × B → A × B → Q) (c ρ : Q) (hc : Pos ratR ratO c) (ρ0 : ratO.le ratR.zero ρ)
    (h1 : ∀ x y, ratO.le (rr ratR V V' x y) (ratR.mul c (U x y))) (h2 : ∀ x y, ratO.le (ratR.mul c (U x y)) (ratR.mul ρ (rr ratR V V' x y))) (n : Nat) (R R' : Q)
    (h : Los w l V n R) (h' : Los w' l' V' n R') :
    Los (ww ratR w w') (px l' l) U n (ratR.mul (ratR.mul (kk ratR ρ n) (kk ratR ρ n)) (ratR.mul R R')) := by
  have k := los_rr w l V w' l' V' w0 n R R' h h'
  have r := HolMove.kk_nn ratR ratO ρ ρ0 n
  exact ⟨ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ r r) k.1,
    LossOrd.lossT (ww ratR w w') (px l' l) (fun z => ratO.mul_nonneg _ _ (w0 z.1) (w0' z.2)) (rr ratR V V') U (fun x y => ratO.mul_nonneg _ _ (V0 x.1 y.1) (V0' x.2 y.2))
      c ρ (ratR.mul R R') hc ρ0 k.1 h1 h2 n k.2⟩

end ModeProd

#print axioms ModeProd.pow_rr
#print axioms ModeProd.los_rr
#print axioms ModeProd.los_near
#print axioms ModeProd.I_mu
#print axioms ModeProd.T_rr
#print axioms ModeProd.S_rr
#print axioms ModeProd.S_nn
