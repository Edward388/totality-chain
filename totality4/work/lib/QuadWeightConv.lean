/-
  lib/QuadWeightConv.lean — T46 shared library (G1439, G1416): convolution with triangular weights e_i = i(i+1)/2.

  tri i = 0 + 1 + … + i (= C(i+1,2)), tri_add: tri (x+y) = tri x + tri y + x·y.  For f, g : Nat → R, t : R, shift s:
    quad_conv   cv ((1 + t e_(i+s)) f_i) ((1 + t e_j) g_j) k
                  = (1 + t e_(k+s))·cv f g k − t·cv ((i+s) f_i) (j g_j) k + t²·cv (e_(i+s) f_i) (e_j g_j) k
  (the first-order weight correction of X_k = C(k+m,m)A_k = m^k/k!·A_k·(1 + e_k/m + …), OPEN_LEMMAS G1416:
   with s = 0, f = g = a the t-coefficient is C(k+1,2)·T_k − V_(k−2)).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LinWeightConv
import lib.Frob

namespace LibQuadWeightConv
open DetChain LibRing LibNewton LibLinWeightConv

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem tri_add (x : Nat) : ∀ y, tri (x + y) = tri x + tri y + x * y
  | 0 => rfl
  | y + 1 => by
    show tri (x + y) + (x + y + 1) = tri x + (tri y + (y + 1)) + x * (y + 1)
    rw [tri_add x y, Nat.mul_succ]; lib_nat

variable {R : Type} (K : CRing R)

theorem castN_tri_add (x y : Nat) :
    castN K (tri (x + y)) = K.add (K.add (castN K (tri x)) (castN K (tri y))) (K.mul (castN K x) (castN K y)) := by
  rw [tri_add, castN_add K, castN_add K, LibFrob.castN_mul K x y]

theorem quad_conv (t : R) (g : Nat → R) : ∀ (k s : Nat) (f : Nat → R),
    cv K (fun i => K.mul (lw K t (castN K (tri (i + s)))) (f i)) (fun j => K.mul (lw K t (castN K (tri j))) (g j)) k
      = K.add (K.mul (lw K t (castN K (tri (k + s)))) (cv K f g k))
          (K.add (K.neg (K.mul t (cv K (fun i => K.mul (castN K (i + s)) (f i)) (fun j => K.mul (castN K j) (g j)) k)))
            (K.mul (K.mul t t) (cv K (fun i => K.mul (castN K (tri (i + s))) (f i)) (fun j => K.mul (castN K (tri j)) (g j)) k)))
  | 0, s, f => by
    show K.mul (K.mul (lw K t (castN K (tri (0 + s)))) (f 0)) (K.mul (lw K t K.zero) (g 0))
      = K.add (K.mul (lw K t (castN K (tri (0 + s)))) (K.mul (f 0) (g 0)))
          (K.add (K.neg (K.mul t (K.mul (K.mul (castN K (0 + s)) (f 0)) (K.mul K.zero (g 0)))))
            (K.mul (K.mul t t) (K.mul (K.mul (castN K (tri (0 + s))) (f 0)) (K.mul K.zero (g 0)))))
    unfold lw; lib_ring
  | k + 1, s, f => by
    have ih := quad_conv t g k (s + 1) (fun i => f (i + 1))
    have ix : ∀ i, i + 1 + s = i + (s + 1) := fun i => by rw [Nat.add_right_comm i 1 s, Nat.add_assoc i s 1]
    have e1 : cv K (fun i => K.mul (lw K t (castN K (tri (i + 1 + s)))) (f (i + 1))) (fun j => K.mul (lw K t (castN K (tri j))) (g j)) k
        = cv K (fun i => K.mul (lw K t (castN K (tri (i + (s + 1))))) (f (i + 1))) (fun j => K.mul (lw K t (castN K (tri j))) (g j)) k :=
      cv_ext K k _ _ _ _ (fun i => by rw [ix i]) (fun _ => rfl)
    have e2 : cv K (fun i => K.mul (castN K (i + 1 + s)) (f (i + 1))) (fun j => K.mul (castN K j) (g j)) k
        = cv K (fun i => K.mul (castN K (i + (s + 1))) (f (i + 1))) (fun j => K.mul (castN K j) (g j)) k :=
      cv_ext K k _ _ _ _ (fun i => by rw [ix i]) (fun _ => rfl)
    have e3 : cv K (fun i => K.mul (castN K (tri (i + 1 + s))) (f (i + 1))) (fun j => K.mul (castN K (tri j)) (g j)) k
        = cv K (fun i => K.mul (castN K (tri (i + (s + 1)))) (f (i + 1))) (fun j => K.mul (castN K (tri j)) (g j)) k :=
      cv_ext K k _ _ _ _ (fun i => by rw [ix i]) (fun _ => rfl)
    show K.add (K.mul (K.mul (lw K t (castN K (tri (0 + s)))) (f 0)) (K.mul (lw K t (castN K (tri (k + 1)))) (g (k + 1))))
        (cv K (fun i => K.mul (lw K t (castN K (tri (i + 1 + s)))) (f (i + 1))) (fun j => K.mul (lw K t (castN K (tri j))) (g j)) k)
      = K.add (K.mul (lw K t (castN K (tri (k + 1 + s)))) (K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k)))
          (K.add (K.neg (K.mul t (K.add (K.mul (K.mul (castN K (0 + s)) (f 0)) (K.mul (castN K (k + 1)) (g (k + 1))))
              (cv K (fun i => K.mul (castN K (i + 1 + s)) (f (i + 1))) (fun j => K.mul (castN K j) (g j)) k))))
            (K.mul (K.mul t t) (K.add (K.mul (K.mul (castN K (tri (0 + s))) (f 0)) (K.mul (castN K (tri (k + 1))) (g (k + 1))))
              (cv K (fun i => K.mul (castN K (tri (i + 1 + s))) (f (i + 1))) (fun j => K.mul (castN K (tri j)) (g j)) k))))
    rw [e1, e2, e3, ih, Nat.zero_add, show k + (s + 1) = k + 1 + s from (ix k).symm, castN_tri_add K (k + 1) s]
    generalize castN K (tri s) = es
    generalize castN K (tri (k + 1)) = ek
    generalize castN K s = cs
    generalize castN K (k + 1) = ck
    generalize cv K (fun i => f (i + 1)) g k = c1
    generalize cv K (fun i => K.mul (castN K (i + (s + 1))) (f (i + 1))) (fun j => K.mul (castN K j) (g j)) k = c2
    generalize cv K (fun i => K.mul (castN K (tri (i + (s + 1)))) (f (i + 1))) (fun j => K.mul (castN K (tri j)) (g j)) k = c3
    unfold lw; lib_ring

end LibQuadWeightConv

#print axioms LibQuadWeightConv.tri_add
#print axioms LibQuadWeightConv.quad_conv

#print axioms LibQuadWeightConv.castN_tri_add
