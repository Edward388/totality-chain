/-
  lib/LinWeightConv.lean — T46 shared library (G1437, G1416): convolution of linearly weighted sequences.

  For f, g : Nat → R (any commutative ring), t : R and a shift s:
    lin_conv   cv ((1 + t(i+s)) f_i) ((1 + t j) g_j) k
                 = (1 + t(k+s))·cv f g k + t²·cv ((i+s) f_i) (j g_j) k
  With s = 0 and f = g = a, and b_j = (j+1) a_(j+1) (so j a_j = sh b j):
    self_lin   T(t)_(k+2) = (1 + t(k+2))·T_(k+2) + t²·V_k,  T(t) = a(t)⋆a(t), a(t)_i = (1 + t i) a_i, T = a⋆a, V = b⋆b
  (the expansion behind OPEN_LEMMAS G1436 (2): Liggett applied to the LC sequence (1 + t k) A_k).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Newton

namespace LibLinWeightConv
open DetChain LibRing LibNewton

variable {R : Type} (K : CRing R)

theorem castN_add (a : Nat) : ∀ b, castN K (a + b) = K.add (castN K a) (castN K b)
  | 0 => by show castN K a = K.add (castN K a) K.zero; lib_ring
  | b + 1 => by
    show K.add K.one (castN K (a + b)) = K.add (castN K a) (K.add K.one (castN K b))
    rw [castN_add a b]; lib_ring

/-- Linear weights 1 + t·c. -/
def lw (t c : R) : R := K.add K.one (K.mul t c)

theorem lin_conv (t : R) (g : Nat → R) : ∀ (k s : Nat) (f : Nat → R),
    cv K (fun i => K.mul (lw K t (castN K (i + s))) (f i)) (fun j => K.mul (lw K t (castN K j)) (g j)) k
      = K.add (K.mul (lw K t (castN K (k + s))) (cv K f g k))
          (K.mul (K.mul t t) (cv K (fun i => K.mul (castN K (i + s)) (f i)) (fun j => K.mul (castN K j) (g j)) k))
  | 0, s, f => by
    show K.mul (K.mul (lw K t (castN K (0 + s))) (f 0)) (K.mul (lw K t K.zero) (g 0))
      = K.add (K.mul (lw K t (castN K (0 + s))) (K.mul (f 0) (g 0)))
          (K.mul (K.mul t t) (K.mul (K.mul (castN K (0 + s)) (f 0)) (K.mul K.zero (g 0))))
    unfold lw; lib_ring
  | k + 1, s, f => by
    have ih := lin_conv t g k (s + 1) (fun i => f (i + 1))
    have e1 : cv K (fun i => K.mul (lw K t (castN K (i + 1 + s))) (f (i + 1))) (fun j => K.mul (lw K t (castN K j)) (g j)) k
        = cv K (fun i => K.mul (lw K t (castN K (i + (s + 1)))) (f (i + 1))) (fun j => K.mul (lw K t (castN K j)) (g j)) k :=
      cv_ext K k _ _ _ _ (fun i => by rw [Nat.add_right_comm i 1 s, Nat.add_assoc i s 1]) (fun _ => rfl)
    have e2 : cv K (fun i => K.mul (castN K (i + 1 + s)) (f (i + 1))) (fun j => K.mul (castN K j) (g j)) k
        = cv K (fun i => K.mul (castN K (i + (s + 1))) (f (i + 1))) (fun j => K.mul (castN K j) (g j)) k :=
      cv_ext K k _ _ _ _ (fun i => by rw [Nat.add_right_comm i 1 s, Nat.add_assoc i s 1]) (fun _ => rfl)
    show K.add (K.mul (K.mul (lw K t (castN K (0 + s))) (f 0)) (K.mul (lw K t (castN K (k + 1))) (g (k + 1))))
        (cv K (fun i => K.mul (lw K t (castN K (i + 1 + s))) (f (i + 1))) (fun j => K.mul (lw K t (castN K j)) (g j)) k)
      = K.add (K.mul (lw K t (castN K (k + 1 + s))) (K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k)))
          (K.mul (K.mul t t) (K.add (K.mul (K.mul (castN K (0 + s)) (f 0)) (K.mul (castN K (k + 1)) (g (k + 1))))
            (cv K (fun i => K.mul (castN K (i + 1 + s)) (f (i + 1))) (fun j => K.mul (castN K j) (g j)) k)))
    rw [e1, e2, ih, Nat.zero_add, show k + (s + 1) = k + 1 + s by rw [Nat.add_right_comm k 1 s, Nat.add_assoc k s 1],
      castN_add K (k + 1) s]
    generalize castN K s = cs
    generalize castN K (k + 1) = ck
    generalize cv K (fun i => f (i + 1)) g k = c1
    generalize cv K (fun i => K.mul (castN K (i + (s + 1))) (f (i + 1))) (fun j => K.mul (castN K j) (g j)) k = c2
    unfold lw; lib_ring

/-- Self-convolution with linear weights: T(t)_(k+2) = (1 + t(k+2)) T_(k+2) + t² V_k, V = b ⋆ b, b_j = (j+1) a_(j+1). -/
theorem self_lin (t : R) (a : Nat → R) (k : Nat) :
    cv K (fun i => K.mul (lw K t (castN K i)) (a i)) (fun j => K.mul (lw K t (castN K j)) (a j)) (k + 2)
      = K.add (K.mul (lw K t (castN K (k + 2))) (cv K a a (k + 2)))
          (K.mul (K.mul t t) (cv K (fun j => K.mul (castN K (j + 1)) (a (j + 1))) (fun j => K.mul (castN K (j + 1)) (a (j + 1))) k)) := by
  have h := lin_conv K t a (k + 2) 0 a
  have e0 : ∀ (u : Nat → R → R) i, u (i + 0) = u i := fun _ _ => rfl
  have hb : ∀ i, K.mul (castN K i) (a i) = sh K (fun j => K.mul (castN K (j + 1)) (a (j + 1))) i := by
    intro i; cases i with
    | zero => show K.mul K.zero (a 0) = K.zero; lib_ring
    | succ i => rfl
  have h2 : cv K (fun i => K.mul (castN K (i + 0)) (a i)) (fun j => K.mul (castN K j) (a j)) (k + 2)
      = cv K (sh K (fun j => K.mul (castN K (j + 1)) (a (j + 1)))) (sh K (fun j => K.mul (castN K (j + 1)) (a (j + 1)))) (k + 1 + 1) :=
    cv_ext K (k + 2) _ _ _ _ (fun i => hb i) (fun j => hb j)
  rw [h2, cv_sh_l K _ _ (k + 1), cv_sh_r K k] at h
  exact h

end LibLinWeightConv

#print axioms LibLinWeightConv.lin_conv
#print axioms LibLinWeightConv.self_lin

#print axioms LibLinWeightConv.castN_add
