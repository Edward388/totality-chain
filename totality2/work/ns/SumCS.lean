/-
  ns/SumCS.lean — T37 cycle 51: Cauchy–Schwarz for finite sums, by the Lagrange identity.

  Lean 4 core plus NSChain (lsum, Cone, Le) and lib/RingTac. For a list l and a, b : I → R:
      (Σa²)(Σb²) = (Σab)² + D,   D = Σ_{i before j} (a_i b_j − b_i a_j)²        (lagrange_sum)
      (Σab)² ≤ (Σa²)(Σb²)                                                     (cs_sum)
  in every ordered commutative ring. This is the tool that sums the per-triad bound (TriadBound) over
  all triads of a truncation: Σ|T| ≤ (Σ…)^{1/2}(Σ…)^{1/2} in squared form.
-/
import NSChain
import lib.RingTac

namespace SumCS
open DetChain NSChain LibRing

variable {R : Type} (K : CRing R) {I : Type}

def sq (x : R) : R := K.mul x x

def cross (a b : I → R) (x y : R) (l : List I) : R :=
  lsum K (fun i => sq K (sub K (K.mul x (b i)) (K.mul y (a i)))) l

def D (a b : I → R) : List I → R
  | [] => K.zero
  | i :: l => K.add (D a b l) (cross K a b (a i) (b i) l)

theorem inner (a b : I → R) (x y : R) : ∀ l : List I,
    K.add (K.mul (sq K x) (lsum K (fun i => sq K (b i)) l)) (K.mul (sq K y) (lsum K (fun i => sq K (a i)) l))
      = K.add (K.mul (K.add (K.mul x y) (K.mul x y)) (lsum K (fun i => K.mul (a i) (b i)) l)) (cross K a b x y l)
  | [] => by show K.add (K.mul (sq K x) K.zero) (K.mul (sq K y) K.zero) = K.add (K.mul _ K.zero) K.zero; lib_ring
  | i :: l => by
    have ih := inner a b x y l
    unfold cross at ih ⊢
    show K.add (K.mul (sq K x) (K.add (sq K (b i)) (lsum K (fun i => sq K (b i)) l)))
        (K.mul (sq K y) (K.add (sq K (a i)) (lsum K (fun i => sq K (a i)) l)))
      = K.add (K.mul (K.add (K.mul x y) (K.mul x y)) (K.add (K.mul (a i) (b i)) (lsum K (fun i => K.mul (a i) (b i)) l)))
          (K.add (sq K (sub K (K.mul x (b i)) (K.mul y (a i)))) (lsum K (fun i => sq K (sub K (K.mul x (b i)) (K.mul y (a i)))) l))
    revert ih
    generalize lsum K (fun i => sq K (b i)) l = B
    generalize lsum K (fun i => sq K (a i)) l = A
    generalize lsum K (fun i => K.mul (a i) (b i)) l = C
    generalize lsum K (fun i => sq K (sub K (K.mul x (b i)) (K.mul y (a i)))) l = X
    intro ih
    have e : K.add (K.mul (sq K x) (K.add (sq K (b i)) B)) (K.mul (sq K y) (K.add (sq K (a i)) A))
        = K.add (K.add (K.mul (sq K x) B) (K.mul (sq K y) A))
            (K.add (K.mul (sq K x) (sq K (b i))) (K.mul (sq K y) (sq K (a i)))) := by unfold sq; lib_ring
    rw [e, ih]; unfold sq; lib_ring

/-- **Lagrange identity for finite sums.** -/
theorem lagrange_sum (a b : I → R) : ∀ l : List I,
    K.mul (lsum K (fun i => sq K (a i)) l) (lsum K (fun i => sq K (b i)) l)
      = K.add (sq K (lsum K (fun i => K.mul (a i) (b i)) l)) (D K a b l)
  | [] => by show K.mul K.zero K.zero = K.add (K.mul K.zero K.zero) K.zero; lib_ring
  | i :: l => by
    have ih := lagrange_sum a b l
    have hin := inner K a b (a i) (b i) l
    show K.mul (K.add (sq K (a i)) (lsum K (fun i => sq K (a i)) l)) (K.add (sq K (b i)) (lsum K (fun i => sq K (b i)) l))
      = K.add (sq K (K.add (K.mul (a i) (b i)) (lsum K (fun i => K.mul (a i) (b i)) l)))
          (K.add (D K a b l) (cross K a b (a i) (b i) l))
    revert ih hin
    generalize lsum K (fun i => sq K (b i)) l = B
    generalize lsum K (fun i => sq K (a i)) l = A
    generalize lsum K (fun i => K.mul (a i) (b i)) l = C
    generalize cross K a b (a i) (b i) l = X
    generalize D K a b l = Dl
    intro ih hin
    have e : K.mul (K.add (sq K (a i)) A) (K.add (sq K (b i)) B)
        = K.add (K.add (K.mul (sq K (a i)) (sq K (b i))) (K.add (K.mul (sq K (a i)) B) (K.mul (sq K (b i)) A)))
            (K.mul A B) := by unfold sq; lib_ring
    rw [e, hin, ih]; unfold sq; lib_ring

theorem D_nn (P : Cone K) (a b : I → R) : ∀ l : List I, P.nn (D K a b l)
  | [] => P.nn_zero
  | i :: l => P.nn_add _ _ (D_nn P a b l) (by
      unfold cross
      generalize l = m
      induction m with
      | nil => exact P.nn_zero
      | cons j m ihm => exact P.nn_add _ _ (P.nn_sq _) ihm)

/-- **Cauchy–Schwarz for finite sums.** -/
theorem cs_sum (P : Cone K) (a b : I → R) (l : List I) :
    Le K P (sq K (lsum K (fun i => K.mul (a i) (b i)) l))
      (K.mul (lsum K (fun i => sq K (a i)) l) (lsum K (fun i => sq K (b i)) l)) :=
  ⟨D K a b l, D_nn K P a b l, (lagrange_sum K a b l).symm⟩

end SumCS

#print axioms SumCS.inner
#print axioms SumCS.lagrange_sum
#print axioms SumCS.D_nn
#print axioms SumCS.cs_sum
