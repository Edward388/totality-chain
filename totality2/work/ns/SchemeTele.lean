/-
  ns/SchemeTele.lean — T37 cycle 1794 (goal G856a): the time-integrated form of the implicit scheme, one coefficient
  at a time, over a commutative ring. If (1 + hνw)·x_{t+1} = x_t + h·N_t for all t (EnstStep.StepC), then
    step_incr   x_{t+1} = x_t + h·(N_t − νw·x_{t+1})
    tele        x_n = x_0 + Σ_{t<n} h·(N_t − νw·x_{t+1})
  — the discrete integral equation x(T) = x(0) + ∫₀ᵀ (N − νwx) that the limit of the coefficient sequences
  (TruncCoef, DyadicCoef) is to satisfy.
  Lean 4 core plus ns/EnstStep.
-/
import ns.EnstStep

namespace SchemeTele
open DetChain NSChain LibRing EnstStep

section Gen
variable {R : Type} (K : CRing R)

def tsum (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (tsum f n) (f n)

def incr (h ν w : R) (x N : Nat → R) (t : Nat) : R :=
  K.mul h (K.add (N t) (K.neg (K.mul (K.mul ν w) (x (t + 1)))))

theorem step_incr (h ν w : R) (x N : Nat → R) (t : Nat) (s : StepC K h ν w (x (t + 1)) (x t) (N t)) :
    x (t + 1) = K.add (x t) (incr K h ν w x N t) := by
  have key : K.add (x (t + 1)) (K.neg (K.add (x t) (incr K h ν w x N t)))
      = K.add (K.mul (K.add K.one (K.mul (K.mul h ν) w)) (x (t + 1))) (K.neg (K.add (x t) (K.mul h (N t)))) := by
    show K.add (x (t + 1)) (K.neg (K.add (x t) (K.mul h (K.add (N t) (K.neg (K.mul (K.mul ν w) (x (t + 1))))))))
      = K.add (K.mul (K.add K.one (K.mul (K.mul h ν) w)) (x (t + 1))) (K.neg (K.add (x t) (K.mul h (N t))))
    lib_ring
  have s' : K.mul (K.add K.one (K.mul (K.mul h ν) w)) (x (t + 1)) = K.add (x t) (K.mul h (N t)) := s
  rw [s'] at key
  calc x (t + 1) = K.add (K.add (x (t + 1)) (K.neg (K.add (x t) (incr K h ν w x N t))))
        (K.add (x t) (incr K h ν w x N t)) := by lib_ring
    _ = K.add (K.add (K.add (x t) (K.mul h (N t))) (K.neg (K.add (x t) (K.mul h (N t)))))
        (K.add (x t) (incr K h ν w x N t)) := by rw [key]
    _ = K.add (x t) (incr K h ν w x N t) := by lib_ring

theorem tele (h ν w : R) (x N : Nat → R) (s : ∀ t, StepC K h ν w (x (t + 1)) (x t) (N t)) :
    ∀ n, x n = K.add (x 0) (tsum K (incr K h ν w x N) n)
  | 0 => by show x 0 = K.add (x 0) K.zero; lib_ring
  | n + 1 => by
    rw [step_incr K h ν w x N n (s n), tele h ν w x N s n]
    show K.add (K.add (x 0) (tsum K (incr K h ν w x N) n)) (incr K h ν w x N n)
      = K.add (x 0) (K.add (tsum K (incr K h ν w x N) n) (incr K h ν w x N n))
    lib_ring

end Gen
end SchemeTele

#print axioms SchemeTele.step_incr
#print axioms SchemeTele.tele
