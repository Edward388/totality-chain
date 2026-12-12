/-
  lib/PsumRemove.lean — T46 shared library: removal sums of power sums (any commutative ring).

    R1_const     Σ_i a = n · a
    Rw_const     Σ_i x_i · a = a · p_1
    R1_psum      Σ_i p_k(l∖x_i) + p_k(l) = n · p_k(l)
    Rw_psum      Σ_i x_i p_k(l∖x_i) + p_(k+1)(l) = p_1(l) · p_k(l)
  (R1, Rw as in DerivEsym / EulerEsym.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EulerEsym

namespace LibPsumRemove
open DetChain LibRing LibNewton LibDerivEsym LibEulerEsym

variable {R : Type} (K : CRing R)

theorem R1_const (a : R) : ∀ l : List R, R1 K (fun _ => a) l = K.mul (castN K l.length) a
  | [] => by show K.zero = K.mul K.zero a; lib_ring
  | c :: l => by
    show K.add a (R1 K (fun _ => a) l) = K.mul (K.add K.one (castN K l.length)) a
    rw [R1_const a l]; lib_ring

theorem Rw_const (a : R) : ∀ l : List R, Rw K (fun _ => a) l = K.mul a (psum K l 1)
  | [] => by show K.zero = K.mul a K.zero; lib_ring
  | c :: l => by
    show K.add (K.mul c a) (Rw K (fun _ => a) l) = K.mul a (K.add (K.mul K.one c) (psum K l 1))
    rw [Rw_const a l]; lib_ring

theorem R1_psum (k : Nat) : ∀ l : List R,
    K.add (R1 K (fun o => psum K o k) l) (psum K l k) = K.mul (castN K l.length) (psum K l k)
  | [] => by show K.add K.zero K.zero = K.mul K.zero K.zero; lib_ring
  | c :: l => by
    have e : R1 K (fun o => psum K (c :: o) k) l =
        K.add (R1 K (fun _ => pw K c k) l) (R1 K (fun o => psum K o k) l) :=
      R1_add K l (fun _ => pw K c k) (fun o => psum K o k)
    have ih := R1_psum k l
    show K.add (K.add (psum K l k) (R1 K (fun o => psum K (c :: o) k) l)) (K.add (pw K c k) (psum K l k)) =
      K.mul (K.add K.one (castN K l.length)) (K.add (pw K c k) (psum K l k))
    rw [e, R1_const K (pw K c k) l]
    have h2 : R1 K (fun o => psum K o k) l = K.add (K.mul (castN K l.length) (psum K l k)) (K.neg (psum K l k)) := by
      rw [← ih]; lib_ring
    rw [h2]; lib_ring

theorem Rw_psum (k : Nat) : ∀ l : List R,
    K.add (Rw K (fun o => psum K o k) l) (psum K l (k + 1)) = K.mul (psum K l 1) (psum K l k)
  | [] => by show K.add K.zero K.zero = K.mul K.zero K.zero; lib_ring
  | c :: l => by
    have e : Rw K (fun o => psum K (c :: o) k) l =
        K.add (Rw K (fun _ => pw K c k) l) (Rw K (fun o => psum K o k) l) :=
      Rw_add K l (fun _ => pw K c k) (fun o => psum K o k)
    have ih := Rw_psum k l
    show K.add (K.add (K.mul c (psum K l k)) (Rw K (fun o => psum K (c :: o) k) l))
        (K.add (K.mul (pw K c k) c) (psum K l (k + 1))) =
      K.mul (K.add (K.mul K.one c) (psum K l 1)) (K.add (pw K c k) (psum K l k))
    rw [e, Rw_const K (pw K c k) l]
    have h2 : Rw K (fun o => psum K o k) l = K.add (K.mul (psum K l 1) (psum K l k)) (K.neg (psum K l (k + 1))) := by
      rw [← ih]; lib_ring
    rw [h2]; lib_ring

end LibPsumRemove

#print axioms LibPsumRemove.R1_const
#print axioms LibPsumRemove.Rw_const
#print axioms LibPsumRemove.R1_psum
#print axioms LibPsumRemove.Rw_psum
