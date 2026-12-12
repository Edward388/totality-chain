/-
  ns/Flatten3.lean — T37 cycle 881 (goal G594): flattening 3D mode arrays to scalar arrays, over any commutative
  ring. For a : Nat → V3 R let flat a (3p + c) be the c-th component of a p. Then
    Σ_{n<3N} flat a n · flat b n = Σ_{p<N} a_p · b_p,
  so the scalar semi-implicit theorems (SemiGeneral, SemiBudgetArr, QuadBound) apply to 3D Galerkin arrays with
  E = Σ_p |a_p|² and the neutrality Σ_p a_p·F_p = 0.

  Lean 4 core plus ns/FourierGalerkin (V3, dot3), NSChain (sumN), lib/RingTac.
    sum3, sum_flat     block sums of three and the identity Σ_blocks = Σ_p a_p·b_p
    sumN_three         Σ_{n<3N} f n = Σ_{p<N} (f(3p) + f(3p+1) + f(3p+2))
    sum_flat_scalar    Σ_{n<3N} fa n · fb n = Σ_{p<N} a_p·b_p for arrays holding the components at 3p + c
-/
import ns.FourierGalerkin
import lib.RingTac
import lib.Semi

namespace Flatten3
open DetChain NSChain LibRing FourierGalerkin

section Gen
variable {R : Type} (K : CRing R)

/-- flatC a p c: component c ∈ {0, 1, 2} of a p (others give zero). -/
def comp (v : V3 R) : Nat → R
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z
  | _ => K.zero

/-- Σ_{n < 3N} of a function of the flattened index, block by block. -/
def sum3 (f : Nat → Nat → R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (sum3 f N) (K.add (K.add (f N 0) (f N 1)) (f N 2))

theorem sum_flat (a b : Nat → V3 R) : ∀ N,
    sum3 K (fun p c => K.mul (comp K (a p) c) (comp K (b p) c)) N = sumN K (fun p => dot3 K (a p) (b p)) N
  | 0 => rfl
  | N + 1 => by
    show K.add (sum3 K (fun p c => K.mul (comp K (a p) c) (comp K (b p) c)) N)
        (K.add (K.add (K.mul (a N).x (b N).x) (K.mul (a N).y (b N).y)) (K.mul (a N).z (b N).z))
      = K.add (sumN K (fun p => dot3 K (a p) (b p)) N) (dot3 K (a N) (b N))
    rw [sum_flat a b N]; rfl

theorem sum3_ext (f g : Nat → Nat → R) (h : ∀ p c, c < 3 → f p c = g p c) : ∀ N, sum3 K f N = sum3 K g N
  | 0 => rfl
  | N + 1 => by
    show K.add (sum3 K f N) (K.add (K.add (f N 0) (f N 1)) (f N 2)) = K.add (sum3 K g N) (K.add (K.add (g N 0) (g N 1)) (g N 2))
    rw [sum3_ext f g h N, h N 0 (Nat.succ_pos 2), h N 1 (Nat.succ_lt_succ (Nat.succ_pos 1)),
      h N 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 0)))]

/-- A scalar sum over 3N indices is the block sum. -/
theorem sumN_three (f : Nat → R) : ∀ N, sumN K f (3 * N) = sum3 K (fun p c => f (3 * p + c)) N
  | 0 => rfl
  | N + 1 => by
    have e : 3 * (N + 1) = 3 * N + 2 + 1 := by lib_nat
    rw [e]
    show K.add (K.add (K.add (sumN K f (3 * N)) (f (3 * N))) (f (3 * N + 1))) (f (3 * N + 2))
      = K.add (sum3 K (fun p c => f (3 * p + c)) N) (K.add (K.add (f (3 * N + 0)) (f (3 * N + 1))) (f (3 * N + 2)))
    rw [sumN_three f N]
    generalize sum3 K (fun p c => f (3 * p + c)) N = S
    show K.add (K.add (K.add S (f (3 * N))) (f (3 * N + 1))) (f (3 * N + 2))
      = K.add S (K.add (K.add (f (3 * N)) (f (3 * N + 1))) (f (3 * N + 2)))
    generalize f (3 * N) = u; generalize f (3 * N + 1) = v; generalize f (3 * N + 2) = w
    lib_ring

/-- The energy of the flattened array: Σ_{n<3N} (flat a n)(flat b n) = Σ_{p<N} a_p · b_p, for any scalar
    arrays fa, fb that hold component c of block p at index 3p + c. -/
theorem sum_flat_scalar (a b : Nat → V3 R) (fa fb : Nat → R)
    (hfa : ∀ p c, c < 3 → fa (3 * p + c) = comp K (a p) c) (hfb : ∀ p c, c < 3 → fb (3 * p + c) = comp K (b p) c) (N : Nat) :
    sumN K (fun n => K.mul (fa n) (fb n)) (3 * N) = sumN K (fun p => dot3 K (a p) (b p)) N := by
  rw [sumN_three K _ N, ← sum_flat K a b N]
  apply sum3_ext K
  intro p c hc
  show K.mul (fa (3 * p + c)) (fb (3 * p + c)) = K.mul (comp K (a p) c) (comp K (b p) c)
  rw [hfa p c hc, hfb p c hc]

end Gen

end Flatten3

#print axioms Flatten3.sum_flat
#print axioms Flatten3.sum3_ext
#print axioms Flatten3.sumN_three
#print axioms Flatten3.sum_flat_scalar
