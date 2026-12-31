/-
  lib/FibCont.lean — T46 shared library, cycle 404 (G79): Fibonacci continuants.

    fib            F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n   (Nat)
    cont_fib       K_n(1, 1, …; g = −1) = F_{n+1}               (ring element castN)
    det_fib        tridiagonal with diagonal 1, superdiagonal 1, subdiagonal −1: det T_n = F_{n+1}
  (Continuant.det_cont; shifting gives the same constant sequence, hence the same continuant.)
  Lean 4 core only, no axioms.
-/
import lib.Hyperbola

namespace LibFibCont
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibTridiag LibContinuant

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

variable {R : Type} (K : CRing R)

theorem castN_add (a : Nat) : ∀ b, castN K (a + b) = K.add (castN K a) (castN K b)
  | 0 => by show castN K a = K.add (castN K a) K.zero; lib_ring
  | b + 1 => by
    show K.add K.one (castN K (a + b)) = K.add (castN K a) (K.add K.one (castN K b))
    rw [castN_add a b]; lib_ring

theorem cont_fib : ∀ n (a g : Nat → R), (∀ i, a i = K.one) → (∀ i, g i = K.neg K.one) →
    cont K a g n = castN K (fib (n + 1)) ∧ cont K a g (n + 1) = castN K (fib (n + 2))
  | 0, a, _, ha, _ => ⟨by show K.one = K.add K.one K.zero; lib_ring,
      by show a 0 = K.add K.one K.zero; rw [ha]; lib_ring⟩
  | n + 1, a, g, ha, hg => by
    have ⟨_, h1⟩ := cont_fib n a g ha hg
    refine ⟨h1, ?_⟩
    have ⟨s0, s1⟩ := cont_fib n (fun i => a (i + 1)) (fun i => g (i + 1)) (fun i => ha (i + 1)) (fun i => hg (i + 1))
    have t0 := (cont_fib n (fun i => a (i + 2)) (fun i => g (i + 2)) (fun i => ha (i + 2)) (fun i => hg (i + 2))).1
    show K.add (K.mul (a 0) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1)))
      (K.neg (K.mul (g 0) (cont K (fun i => a (i + 2)) (fun i => g (i + 2)) n))) = castN K (fib (n + 2) + fib (n + 1))
    rw [s1, t0, ha, hg, castN_add]; lib_ring

/-- **det T_n = F_{n+1}** (diagonal 1, superdiagonal 1, subdiagonal −1). -/
theorem det_fib (n : Nat) : det K n (tri K (fun _ => K.one) (fun _ => K.one) (fun _ => K.neg K.one)) = castN K (fib (n + 1)) := by
  rw [det_cont]
  exact (cont_fib K n _ _ (fun _ => rfl) (fun _ => by show K.mul K.one (K.neg K.one) = K.neg K.one; lib_ring)).1

end LibFibCont

#print axioms LibFibCont.cont_fib
#print axioms LibFibCont.det_fib

#print axioms LibFibCont.castN_add
