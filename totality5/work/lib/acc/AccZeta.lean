/-
  lib/acc/AccZeta.lean — T46 shared library, ACC0 groundwork (P vs NP step 3): the zeta (Yates) transform over
  bit masks, by the dynamic program that splits on the lowest bit.
    p2 n             2^n (own recursion)
    sumR N g         Σ_(T < N) g T
    sumR_split       Σ_(T < 2N) g T = Σ_(c < N) g (2c) + Σ_(c < N) g (2c + 1)
    zetaR n f S      the dynamic program: on S = 2a + b it calls itself on the even and odd parts of f at a
    zetaR_spec       zetaR n f S = Σ_(T < 2^n) f T · [T ⊆ S]   (the zeta transform; [T ⊆ S] = subB n T S)
    addZ n           additions of the table version: addZ (n+1) = 2 addZ n + 2^n
    addZ_eq          2 · addZ n = n · 2^n   (n · 2^(n−1) additions for all 2^n values)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMultilin

namespace LibAccZeta
open LibMod LibInt LibAccMultilin

def p2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * p2 n

def sumR (N : Nat) (g : Nat → Int) : Int :=
  match N with
  | 0 => 0
  | N + 1 => sumR N g + g N

theorem sumR_congr (g h : Nat → Int) (e : ∀ T, g T = h T) : ∀ N, sumR N g = sumR N h
  | 0 => rfl
  | N + 1 => by show sumR N g + g N = sumR N h + h N; rw [sumR_congr g h e N, e N]

theorem sumR_add (g h : Nat → Int) : ∀ N, sumR N (fun T => g T + h T) = sumR N g + sumR N h
  | 0 => rfl
  | N + 1 => by
    show sumR N (fun T => g T + h T) + (g N + h N) = sumR N g + g N + (sumR N h + h N)
    rw [sumR_add g h N]; generalize sumR N g = a; generalize sumR N h = b; generalize g N = c; generalize h N = d; lib_int

theorem sumR_mul (a : Int) (g : Nat → Int) : ∀ N, sumR N (fun T => a * g T) = a * sumR N g
  | 0 => by show (0 : Int) = a * 0; lib_int
  | N + 1 => by
    show sumR N (fun T => a * g T) + a * g N = a * (sumR N g + g N)
    rw [sumR_mul a g N]; generalize sumR N g = b; generalize g N = c; lib_int

theorem sumR_split (g : Nat → Int) : ∀ N, sumR (2 * N) g = sumR N (fun c => g (2 * c)) + sumR N (fun c => g (2 * c + 1))
  | 0 => by show (0 : Int) = 0 + 0; lib_int
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by lib_nat]
    show sumR (2 * N) g + g (2 * N) + g (2 * N + 1)
      = sumR N (fun c => g (2 * c)) + g (2 * N) + (sumR N (fun c => g (2 * c + 1)) + g (2 * N + 1))
    rw [sumR_split g N]
    generalize sumR N (fun c => g (2 * c)) = a; generalize sumR N (fun c => g (2 * c + 1)) = b
    generalize g (2 * N) = c; generalize g (2 * N + 1) = d; lib_int

/-- the zeta transform by splitting on the lowest bit. -/
def zetaR : Nat → (Nat → Int) → Nat → Int
  | 0, f, _ => f 0
  | n + 1, f, S => zetaR n (fun c => f (2 * c)) (hf S) + ind (b0 S) * zetaR n (fun c => f (2 * c + 1)) (hf S)

theorem subB_even (n c S : Nat) : subB (n + 1) (2 * c) S = subB n c (hf S) := by
  show ((!(b0 (2 * c + bv false)) || b0 S) && subB n (hf (2 * c + bv false)) (hf S)) = _
  rw [b0_mk, hf_mk]; rfl

theorem subB_odd (n c S : Nat) : subB (n + 1) (2 * c + 1) S = (b0 S && subB n c (hf S)) := by
  show ((!(b0 (2 * c + bv true)) || b0 S) && subB n (hf (2 * c + bv true)) (hf S)) = _
  rw [b0_mk, hf_mk]; rfl

/-- **The dynamic program computes the zeta transform.** -/
theorem zetaR_spec : ∀ n (f : Nat → Int) S, zetaR n f S = sumR (p2 n) (fun T => f T * ind (subB n T S))
  | 0, f, S => by show f 0 = 0 + f 0 * 1; lib_int
  | n + 1, f, S => by
    show _ = sumR (2 * p2 n) _
    rw [sumR_split]
    show zetaR n (fun c => f (2 * c)) (hf S) + ind (b0 S) * zetaR n (fun c => f (2 * c + 1)) (hf S) = _
    rw [zetaR_spec n _ (hf S), zetaR_spec n _ (hf S), ← sumR_mul]
    have e1 := sumR_congr (fun c => f (2 * c) * ind (subB n c (hf S))) (fun c => f (2 * c) * ind (subB (n + 1) (2 * c) S))
      (fun c => by
        show f (2 * c) * ind (subB n c (hf S)) = f (2 * c) * ind (subB (n + 1) (2 * c) S)
        rw [subB_even]) (p2 n)
    have e2 := sumR_congr (fun c => ind (b0 S) * (f (2 * c + 1) * ind (subB n c (hf S))))
      (fun c => f (2 * c + 1) * ind (subB (n + 1) (2 * c + 1) S)) (fun c => by
      show ind (b0 S) * (f (2 * c + 1) * ind (subB n c (hf S))) = f (2 * c + 1) * ind (subB (n + 1) (2 * c + 1) S)
      rw [subB_odd, ind_and]
      generalize ind (b0 S) = a; generalize f (2 * c + 1) = b; generalize ind (subB n c (hf S)) = d; lib_int) (p2 n)
    rw [e1, e2]

/-- additions used by the table version (all 2^n values at once). -/
def addZ : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * addZ n + p2 n

/-- **n · 2^(n−1) additions.** -/
theorem addZ_eq : ∀ n, 2 * addZ n = n * p2 n
  | 0 => rfl
  | n + 1 => by
    show 2 * (2 * addZ n + p2 n) = (n + 1) * (2 * p2 n)
    have h := addZ_eq n
    generalize addZ n = a at h ⊢; generalize p2 n = q at h ⊢
    rw [show 2 * (2 * a + q) = 2 * (2 * a) + 2 * q by lib_nat, h]; lib_nat

end LibAccZeta

#print axioms LibAccZeta.p2
#print axioms LibAccZeta.sumR
#print axioms LibAccZeta.sumR_congr
#print axioms LibAccZeta.sumR_add
#print axioms LibAccZeta.sumR_mul
#print axioms LibAccZeta.sumR_split
#print axioms LibAccZeta.zetaR
#print axioms LibAccZeta.subB_even
#print axioms LibAccZeta.subB_odd
#print axioms LibAccZeta.zetaR_spec
#print axioms LibAccZeta.addZ
#print axioms LibAccZeta.addZ_eq
