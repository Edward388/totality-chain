/-
  lib/ListCS.lean — T46 shared library (G1060): Cauchy–Schwarz over a list with arbitrary weights.

  Commutative ring, f g : R → R, lists l:
    sF f l = Σ f(x),  lag f g l = Σ_{i<j} (f x_i g x_j − f x_j g x_i)²
    lag_id      (Σf²)(Σg²) − (Σfg)² = lag f g l                 (Lagrange, list form)
  Ordered commutative ring (YMChain.ORing):
    list_cs     (Σ fg)² ≤ (Σ f²)(Σ g²)
    p3_sq       p₃² ≤ p₂ p₄                                       (any entries)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonK3Prep

namespace LibListCS
open DetChain LibRing YMChain LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibPascalLC

variable {R : Type} (K : CRing R)

def sF (f : R → R) : List R → R
  | [] => K.zero
  | x :: l => K.add (f x) (sF f l)

def lin (f g : R → R) (x : R) : List R → R
  | [] => K.zero
  | y :: l => K.add (K.mul (sub K (K.mul (f x) (g y)) (K.mul (f y) (g x))) (sub K (K.mul (f x) (g y)) (K.mul (f y) (g x)))) (lin f g x l)

def lag (f g : R → R) : List R → R
  | [] => K.zero
  | x :: l => K.add (lin K f g x l) (lag f g l)

theorem lin_eq (f g : R → R) (x : R) : ∀ l : List R, lin K f g x l
    = K.add (K.add (K.mul (K.mul (f x) (f x)) (sF K (fun y => K.mul (g y) (g y)) l))
        (K.neg (K.mul (K.mul (castN K 2) (K.mul (f x) (g x))) (sF K (fun y => K.mul (f y) (g y)) l))))
        (K.mul (K.mul (g x) (g x)) (sF K (fun y => K.mul (f y) (f y)) l))
  | [] => by
    show K.zero = K.add (K.add (K.mul (K.mul (f x) (f x)) K.zero) (K.neg (K.mul (K.mul (castN K 2) (K.mul (f x) (g x))) K.zero)))
        (K.mul (K.mul (g x) (g x)) K.zero)
    lib_ring
  | y :: l => by
    show K.add (K.mul (sub K (K.mul (f x) (g y)) (K.mul (f y) (g x))) (sub K (K.mul (f x) (g y)) (K.mul (f y) (g x)))) (lin K f g x l)
      = K.add (K.add (K.mul (K.mul (f x) (f x)) (K.add (K.mul (g y) (g y)) (sF K (fun y => K.mul (g y) (g y)) l)))
        (K.neg (K.mul (K.mul (castN K 2) (K.mul (f x) (g x))) (K.add (K.mul (f y) (g y)) (sF K (fun y => K.mul (f y) (g y)) l)))))
        (K.mul (K.mul (g x) (g x)) (K.add (K.mul (f y) (f y)) (sF K (fun y => K.mul (f y) (f y)) l)))
    rw [lin_eq f g x l]; lib_ring

/-- **Lagrange's identity, list form.** -/
theorem lag_id (f g : R → R) : ∀ l : List R,
    K.add (K.mul (sF K (fun y => K.mul (f y) (f y)) l) (sF K (fun y => K.mul (g y) (g y)) l))
      (K.neg (K.mul (sF K (fun y => K.mul (f y) (g y)) l) (sF K (fun y => K.mul (f y) (g y)) l))) = lag K f g l
  | [] => by show K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)) = K.zero; lib_ring
  | x :: l => by
    show K.add (K.mul (K.add (K.mul (f x) (f x)) (sF K (fun y => K.mul (f y) (f y)) l)) (K.add (K.mul (g x) (g x)) (sF K (fun y => K.mul (g y) (g y)) l)))
        (K.neg (K.mul (K.add (K.mul (f x) (g x)) (sF K (fun y => K.mul (f y) (g y)) l)) (K.add (K.mul (f x) (g x)) (sF K (fun y => K.mul (f y) (g y)) l))))
      = K.add (lin K f g x l) (lag K f g l)
    rw [← lag_id f g l, lin_eq]; lib_ring

variable (O : ORing K)

theorem lin_nonneg (f g : R → R) (x : R) : ∀ l : List R, O.le K.zero (lin K f g x l)
  | [] => O.le_refl _
  | _ :: l => LibNewtonK2.nn_add K O (LibNewtonK2.sq_nn K O _) (lin_nonneg f g x l)

theorem lag_nonneg (f g : R → R) : ∀ l : List R, O.le K.zero (lag K f g l)
  | [] => O.le_refl _
  | x :: l => LibNewtonK2.nn_add K O (lin_nonneg K O f g x l) (lag_nonneg f g l)

/-- **Cauchy–Schwarz over a list.** -/
theorem list_cs (f g : R → R) (l : List R) :
    O.le (K.mul (sF K (fun y => K.mul (f y) (g y)) l) (sF K (fun y => K.mul (f y) (g y)) l))
      (K.mul (sF K (fun y => K.mul (f y) (f y)) l) (sF K (fun y => K.mul (g y) (g y)) l)) := by
  have h := lag_nonneg K O f g l
  rw [← lag_id] at h
  exact congr_le K O (by lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ h (O.le_refl (K.mul (sF K (fun y => K.mul (f y) (g y)) l) (sF K (fun y => K.mul (f y) (g y)) l))))

theorem sF_p2 : ∀ l : List R, sF K (fun y => K.mul y y) l = p2 K l
  | [] => rfl
  | x :: l => by show K.add (K.mul x x) (sF K (fun y => K.mul y y) l) = K.add (K.mul x x) (p2 K l); rw [sF_p2 l]
theorem sF_p3 : ∀ l : List R, sF K (fun y => K.mul y (K.mul y y)) l = p3 K l
  | [] => rfl
  | x :: l => by show K.add (K.mul x (K.mul x x)) (sF K _ l) = K.add (K.mul x (K.mul x x)) (p3 K l); rw [sF_p3 l]
theorem sF_p4 : ∀ l : List R, sF K (fun y => K.mul (K.mul y y) (K.mul y y)) l = p4 K l
  | [] => rfl
  | x :: l => by show K.add (K.mul (K.mul x x) (K.mul x x)) (sF K _ l) = K.add (K.mul (q2 K x) (q2 K x)) (p4 K l); rw [sF_p4 l]; rfl

/-- **p₃² ≤ p₂ p₄** for any entries. -/
theorem p3_sq (l : List R) : O.le (K.mul (p3 K l) (p3 K l)) (K.mul (p2 K l) (p4 K l)) := by
  have h := list_cs K O (fun y => y) (fun y => K.mul y y) l
  rw [show (fun y => K.mul y (K.mul y y)) = (fun y => K.mul ((fun y => y) y) ((fun y => K.mul y y) y)) from rfl] at h
  rw [sF_p3, sF_p2, sF_p4] at h
  exact h

end LibListCS

#print axioms LibListCS.lag_id
#print axioms LibListCS.list_cs
#print axioms LibListCS.p3_sq

#print axioms LibListCS.lin_eq
#print axioms LibListCS.lin_nonneg
#print axioms LibListCS.lag_nonneg
#print axioms LibListCS.sF_p2
#print axioms LibListCS.sF_p3
#print axioms LibListCS.sF_p4
