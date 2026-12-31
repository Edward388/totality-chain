/-
  ym/FibLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 46a): the loss of a kernel on a product, fibre by fibre.
  A holds the flat directions, B the others; M is a kernel on A × B (a power of the kernel of the slice).
    dg x      the trace over B of the block of M at (x, x)
    ov x x'   the sum of the squares of the block of M at (x, x')
    loss      **if β(x,x') dg x dg x' ≤ c ov x x' and m (Σ dg)² ≤ Σ Σ β dg dg, then m (tr M)² ≤ c Σ M²**
  The weight β is used only on A.  So the number of the other directions enters only through c, the constant of the fibres.
  That the slice satisfies the condition on the fibres with a constant uniform in the box is not proved here (Fib, open for the slice).
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.PushProd

namespace FibLoss

open YMChain QBinom UVRec GaussSum CellLoss PathShift PathMean TwoLoop GroupMv PairCube CubeMono SliceGp PushProd

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {A B : Type}

/-- the order of two sums over different lists -/
theorem sw (w : A → R) (w' : B → R) (l' : List B) (H : A → B → R) : ∀ l : List A,
    I K w l (fun x => I K w' l' (fun y => H x y)) = I K w' l' (fun y => I K w l (fun x => H x y))
  | [] => by
    have e : ∀ m : List B, K.zero = I K w' m (fun _ => K.zero) := fun m => by
      induction m with
      | nil => rfl
      | cons y m ih =>
        show K.zero = K.add (K.mul (w' y) K.zero) (I K w' m (fun _ => K.zero))
        rw [← ih]
        lib_ring
    exact e l'
  | x :: l => by
    show K.add (K.mul (w x) (I K w' l' (fun y => H x y))) (I K w l (fun x => I K w' l' (fun y => H x y))) = I K w' l' (fun y => K.add (K.mul (w x) (H x y)) (I K w l (fun x => H x y)))
    rw [sw w w' l' H l, I_ad, I_c]

variable (w : A → R) (l : List A) (w' : B → R) (l' : List B) (M : A × B → A × B → R) (β : A → A → R) (c m : R)

/-- the trace of a block -/
def dg (x : A) : R := I K w' l' (fun y => M (x, y) (x, y))
/-- the sum of the squares of a block -/
def ov (x x' : A) : R := I K w' l' (fun y => I K w' l' (fun y' => K.mul (M (x, y) (x', y')) (M (x, y) (x', y'))))

/-- **the condition on the fibres** -/
def Fib : Prop := ∀ x x', O.le (K.mul (β x x') (K.mul (dg K w' l' M x) (dg K w' l' M x'))) (K.mul c (ov K w' l' M x x'))

theorem tr_e : I K (ww K w w') (px l' l) (fun p => M p p) = I K w l (dg K w' l' M) := I_pr K w l w' l' _

theorem hs_e : I K (ww K w w') (px l' l) (fun p => I K (ww K w w') (px l' l) (fun q => K.mul (M p q) (M p q))) = I K w l (fun x => I K w l (fun x' => ov K w' l' M x x')) := by
  refine (I_pr K w l w' l' _).trans (I_cg K w l _ _ (fun x => ?_))
  refine Eq.trans (I_cg K w' l' _ _ (fun y => I_pr K w l w' l' (fun q => K.mul (M (x, y) q) (M (x, y) q)))) ?_
  exact (sw K w w' l' (fun x' y => I K w' l' (fun y' => K.mul (M (x, y) (x', y')) (M (x, y) (x', y')))) l).symm

/-- **the loss on the product** -/
theorem loss (w0 : ∀ x, O.le K.zero (w x)) (F : Fib K O w' l' M β c)
    (hm : O.le (K.mul m (K.mul (I K w l (dg K w' l' M)) (I K w l (dg K w' l' M)))) (I K w l (fun x => I K w l (fun x' => K.mul (β x x') (K.mul (dg K w' l' M x) (dg K w' l' M x')))))) :
    O.le (K.mul m (K.mul (I K (ww K w w') (px l' l) (fun p => M p p)) (I K (ww K w w') (px l' l) (fun p => M p p))))
      (K.mul c (I K (ww K w w') (px l' l) (fun p => I K (ww K w w') (px l' l) (fun q => K.mul (M p q) (M p q))))) := by
  rw [tr_e, hs_e, ← I_c K w l c (fun x => I K w l (fun x' => ov K w' l' M x x'))]
  refine O.le_trans _ _ _ hm (I_mo K O w l w0 _ _ (fun x => ?_))
  rw [← I_c]
  exact I_mo K O w l w0 _ _ (fun x' => F x x')

end FibLoss

#print axioms FibLoss.sw
#print axioms FibLoss.hs_e
#print axioms FibLoss.loss
