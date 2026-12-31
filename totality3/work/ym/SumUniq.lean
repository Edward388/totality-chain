/-
  ym/SumUniq — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 6): the uniqueness of the invariant integral for
  finite sums, with a factor.
  I is a weighted sum over points of A (the Haar sum), J one over points of B (the coordinates), φ : B → A.  m x y stands for the product x y and
  d x y for x⁻¹ y.  I is invariant for the functions which occur, J is so only up to the factor σ, for a fixed pair f, h of functions on A:
    J(y ↦ h(φ y) f(x φ y)) ≤ σ J(y ↦ h(x⁻¹ φ y) f(φ y))  for every x, and the reverse
    I_sx     two sums over different points may be exchanged
    un_up    **I(f) J(h) ≤ σ J(f) I(h)**
    un_lo    **J(f) I(h) ≤ σ I(f) J(h)**
    nr_un    so with the constant c, σ c J(h) = I(h), in the weight of J: J(f) ≤ I(f) ≤ σ² J(f), the condition Nr of ym/MeasLoss
  So the density of the coordinates need not be computed: only the behaviour of the sum over the coordinates under a translation of the group is
  needed, and only where f and h do not vanish.  That behaviour is an assumption here (Tr); it is not proved for a grid.
  Over every ordered commutative ring; nr_un over the rational numbers.  Lean 4 core only, no axioms.
-/
import ym.MeasLoss
import ym.B3Box

namespace SumUniq

open UVRec (to_sub of_cert nn_add)
open CubeMono (I I_cg I_c I_ad I_mo I_nn)

section
variable {R A B : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)
variable (w : A → R) (l : List A) (w' : B → R) (l' : List B) (φ : B → A)

theorem I_0 : I K w l (fun _ => K.zero) = K.zero := by
  refine (I_cg K w l _ (fun _ => K.mul K.zero K.zero) (fun _ => by lib_ring)).trans ((I_c K w l K.zero (fun _ => K.zero)).trans ?_)
  generalize I K w l (fun _ => K.zero) = s
  lib_ring

/-- **two sums may be exchanged** -/
theorem I_sx (H : A → B → R) : ∀ l' : List B, I K w l (fun x => I K w' l' (H x)) = I K w' l' (fun y => I K w l (fun x => H x y))
  | [] => I_0 K w l
  | b :: l' => by
    show I K w l (fun x => K.add (K.mul (w' b) (H x b)) (I K w' l' (H x))) = K.add (K.mul (w' b) (I K w l (fun x => H x b))) (I K w' l' (fun y => I K w l (fun x => H x y)))
    rw [I_ad, I_c, I_sx H l']

variable (m d : A → A → A) (f h : A → R) (σ : R)

/-- the invariance of the sum over A and the behaviour of the sum over B, for the pair f, h -/
structure Tr : Prop where
  fi : ∀ y, I K w l (fun x => f (m x (φ y))) = I K w l f
  hi : ∀ y, I K w l (fun x => h (d x (φ y))) = I K w l h
  up : ∀ x, O.le (I K w' l' (fun y => K.mul (h (φ y)) (f (m x (φ y))))) (K.mul σ (I K w' l' (fun y => K.mul (f (φ y)) (h (d x (φ y))))))
  lo : ∀ x, O.le (I K w' l' (fun y => K.mul (f (φ y)) (h (d x (φ y))))) (K.mul σ (I K w' l' (fun y => K.mul (h (φ y)) (f (m x (φ y))))))

/-- the first product as a double sum -/
theorem pf (t : Tr K O w l w' l' φ m d f h σ) :
    I K w l (fun x => I K w' l' (fun y => K.mul (h (φ y)) (f (m x (φ y))))) = K.mul (I K w l f) (I K w' l' (fun y => h (φ y))) := by
  rw [I_sx K w l w' (fun x y => K.mul (h (φ y)) (f (m x (φ y)))) l', ← I_c]
  refine I_cg K _ _ _ _ (fun y => ?_)
  rw [I_c, t.fi y, K.mul_comm]

/-- and the second -/
theorem ph (t : Tr K O w l w' l' φ m d f h σ) :
    I K w l (fun x => I K w' l' (fun y => K.mul (f (φ y)) (h (d x (φ y))))) = K.mul (I K w l h) (I K w' l' (fun y => f (φ y))) := by
  rw [I_sx K w l w' (fun x y => K.mul (f (φ y)) (h (d x (φ y)))) l', ← I_c]
  refine I_cg K _ _ _ _ (fun y => ?_)
  rw [I_c, t.hi y, K.mul_comm]

/-- **from above** -/
theorem un_up (w0 : ∀ z, O.le K.zero (w z)) (t : Tr K O w l w' l' φ m d f h σ) :
    O.le (K.mul (I K w l f) (I K w' l' (fun y => h (φ y)))) (K.mul σ (K.mul (I K w l h) (I K w' l' (fun y => f (φ y))))) := by
  rw [← pf K O w l w' l' φ m d f h σ t, ← ph K O w l w' l' φ m d f h σ t, ← I_c]
  exact I_mo K O w l w0 _ _ t.up

/-- **from below** -/
theorem un_lo (w0 : ∀ z, O.le K.zero (w z)) (t : Tr K O w l w' l' φ m d f h σ) :
    O.le (K.mul (I K w l h) (I K w' l' (fun y => f (φ y)))) (K.mul σ (K.mul (I K w l f) (I K w' l' (fun y => h (φ y))))) := by
  rw [← pf K O w l w' l' φ m d f h σ t, ← ph K O w l w' l' φ m d f h σ t, ← I_c]
  exact I_mo K O w l w0 _ _ t.lo

/-- a constant in the weight -/
theorem I_w (c : R) (g : B → R) : ∀ l' : List B, I K (fun y => K.mul c (w' y)) l' g = K.mul c (I K w' l' g)
  | [] => by
    show K.zero = K.mul c K.zero
    lib_ring
  | b :: l' => by
    show K.add (K.mul (K.mul c (w' b)) (g b)) (I K (fun y => K.mul c (w' y)) l' g) = K.mul c (K.add (K.mul (w' b) (g b)) (I K w' l' g))
    rw [I_w c g l']
    generalize I K w' l' g = s
    lib_ring
end

/-! ## the condition of ym/MeasLoss -/

open LibRat Open.YangMillsC.RatORing

/-- **the two sums agree up to σ²** -/
theorem nr_un {A B : Type} (w : A → Q) (l : List A) (w' : B → Q) (l' : List B) (φ : B → A) (m d : A → A → A) (f h : A → Q) (σ c : Q)
    (w0 : ∀ z, ratO.le ratR.zero (w z)) (t : Tr ratR ratO w l w' l' φ m d f h σ) (σ0 : YMChain.Pos ratR ratO σ)
    (J0 : YMChain.Pos ratR ratO (I ratR w' l' (fun y => h (φ y)))) (e : ratR.mul (ratR.mul σ c) (I ratR w' l' (fun y => h (φ y))) = I ratR w l h) :
    MeasLoss.Nr w l (fun y => ratR.mul c (w' y)) l' φ (ratR.mul σ σ) f := by
  have a := un_up ratR ratO w l w' l' φ m d f h σ w0 t
  have b := un_lo ratR ratO w l w' l' φ m d f h σ w0 t
  unfold MeasLoss.Nr
  rw [I_w]
  rw [← e] at a b
  generalize I ratR w' l' (fun y => h (φ y)) = jh at a b J0
  generalize I ratR w' l' (fun y => f (φ y)) = jf at a b ⊢
  generalize I ratR w l f = i at a b ⊢
  constructor
  · refine B3Box.cancelN ratR ratO (ratR.mul σ jh) _ _ (B2Box.pos_mul ratR ratO _ _ σ0 J0) ?_
    exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ b) (by lib_ring)
  · refine B3Box.cancelN ratR ratO jh _ _ J0 ?_
    exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ a) (by lib_ring)

end SumUniq
#print axioms SumUniq.I_0
#print axioms SumUniq.I_sx
#print axioms SumUniq.pf
#print axioms SumUniq.ph
#print axioms SumUniq.un_up
#print axioms SumUniq.un_lo
#print axioms SumUniq.I_w
#print axioms SumUniq.nr_un
