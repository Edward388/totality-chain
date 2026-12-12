/-
  lib/JackknifeSq.lean — T46 shared library: removal sums of p_1² (any commutative ring).

    jack_sq   Σ_i p_1(l∖x_i)² + 2 p_1² = n p_1² + p_2        (each term is (p_1 − x_i)²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumRemove

namespace LibJackknifeSq
open DetChain LibRing LibNewton LibDerivEsym LibPsumRemove

variable {R : Type} (K : CRing R)

theorem jack_sq : ∀ l : List R,
    K.add (R1 K (fun o => K.mul (psum K o 1) (psum K o 1)) l) (K.add (K.mul (psum K l 1) (psum K l 1)) (K.mul (psum K l 1) (psum K l 1))) =
      K.add (K.mul (castN K l.length) (K.mul (psum K l 1) (psum K l 1))) (psum K l 2)
  | [] => by show K.add K.zero (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.add (K.mul K.zero (K.mul K.zero K.zero)) K.zero; lib_ring
  | c :: l => by
    have e : R1 K (fun o => K.mul (psum K (c :: o) 1) (psum K (c :: o) 1)) l =
        K.add (R1 K (fun _ => K.mul c c) l)
          (K.add (R1 K (fun o => K.mul (K.add c c) (psum K o 1)) l) (R1 K (fun o => K.mul (psum K o 1) (psum K o 1)) l)) := by
      rw [← R1_add K l (fun o => K.mul (K.add c c) (psum K o 1)) (fun o => K.mul (psum K o 1) (psum K o 1)),
        ← R1_add K l (fun _ => K.mul c c) _]
      apply R1_congr K l
      intro o
      show K.mul (K.add (K.mul K.one c) (psum K o 1)) (K.add (K.mul K.one c) (psum K o 1)) = _
      lib_ring
    have e2 : R1 K (fun o => K.mul (K.add c c) (psum K o 1)) l = K.mul (K.add c c) (R1 K (fun o => psum K o 1) l) :=
      R1_smul K (K.add c c) l (fun o => psum K o 1)
    have ih := jack_sq l
    have h1 : R1 K (fun o => psum K o 1) l = K.add (K.mul (castN K l.length) (psum K l 1)) (K.neg (psum K l 1)) := by
      rw [← R1_psum K 1 l]; lib_ring
    have h2 : R1 K (fun o => K.mul (psum K o 1) (psum K o 1)) l =
        K.add (K.add (K.mul (castN K l.length) (K.mul (psum K l 1) (psum K l 1))) (psum K l 2))
          (K.neg (K.add (K.mul (psum K l 1) (psum K l 1)) (K.mul (psum K l 1) (psum K l 1)))) := by
      rw [← ih]; lib_ring
    show K.add (K.add (K.mul (psum K l 1) (psum K l 1)) (R1 K (fun o => K.mul (psum K (c :: o) 1) (psum K (c :: o) 1)) l))
        (K.add (K.mul (K.add (K.mul K.one c) (psum K l 1)) (K.add (K.mul K.one c) (psum K l 1)))
          (K.mul (K.add (K.mul K.one c) (psum K l 1)) (K.add (K.mul K.one c) (psum K l 1)))) =
      K.add (K.mul (K.add K.one (castN K l.length)) (K.mul (K.add (K.mul K.one c) (psum K l 1)) (K.add (K.mul K.one c) (psum K l 1))))
        (K.add (K.mul (K.mul K.one c) c) (psum K l 2))
    rw [e, e2, R1_const K _ l, h1, h2]; lib_ring

end LibJackknifeSq

#print axioms LibJackknifeSq.jack_sq
