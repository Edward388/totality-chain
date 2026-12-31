/-
  ym/TwPiv — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 24): the determinant of an open chain whose links are
  weakened.
  Cn is the determinant of the chain with the diagonal p_0, p_1, … and the squares b_0, b_1, … of the links: C_0 = 1, C_1 = p_0,
  C_{n+2} = p_{n+1} C_{n+1} − b_n C_n.  Un is the one with all b = 1.  p_n ≥ 2 and 0 ≤ 1 − b_n.
    xs       X_n = C_{n+1} U_n − C_n U_{n+1} satisfies X_{n+1} = X_n + (1 − b_n) C_n U_{n+1}
    xs_sum   **C_{n+1} U_n − C_n U_{n+1} = Σ_{j<n} (1 − b_j) C_j U_{j+1}**
    ge       **U_n ≤ C_n: weaker links make the determinant larger**
  By xs_sum the relative growth of C is the sum over j of (1 − b_j) times Σ_{n>j} U_j U_{j+1} / (U_n U_{n+1}), which is of the order 1/√m for a chain of
  mass m (ym/TwRate).  This is a chain in which the links are weakened and the diagonal is kept.  In the step of ym/TwTurn the diagonal is lowered
  together with the link, and the coupling of ym/TwAnti is added, so this is a tool for the terms of size |e|² / m^(3/2) and not the cost of that step.
  Scalar links only; the two transverse directions together are not treated.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwTurn

namespace TwPiv

open YMChain QBinom UVRec GaussLoss GaussSum

variable {R : Type} (K : DetChain.CRing R) (p b : Nat → R)

/-- the determinant of the open chain -/
def C : Nat → R
  | 0 => K.one
  | 1 => p 0
  | n + 2 => K.add (K.mul (p (n + 1)) (C (n + 1))) (K.neg (K.mul (b n) (C n)))

/-- the chain with full links -/
def U : Nat → R := C K p (fun _ => K.one)

/-- the cross difference -/
def X (n : Nat) : R := K.add (K.mul (C K p b (n + 1)) (U K p n)) (K.neg (K.mul (C K p b n) (U K p (n + 1))))

theorem U_s (n : Nat) : U K p (n + 2) = K.add (K.mul (p (n + 1)) (U K p (n + 1))) (K.neg (U K p n)) := by
  show K.add (K.mul (p (n + 1)) (U K p (n + 1))) (K.neg (K.mul K.one (U K p n))) = _
  generalize U K p n = u
  generalize K.mul (p (n + 1)) (U K p (n + 1)) = v
  lib_ring

theorem C_s (n : Nat) : C K p b (n + 2) = K.add (K.mul (p (n + 1)) (C K p b (n + 1))) (K.neg (K.mul (b n) (C K p b n))) := rfl

/-- **one link** -/
theorem xs (n : Nat) : X K p b (n + 1) = K.add (X K p b n) (K.mul (K.add K.one (K.neg (b n))) (K.mul (C K p b n) (U K p (n + 1)))) := by
  unfold X
  rw [U_s, C_s]
  generalize C K p b (n + 1) = c'
  generalize C K p b n = c
  generalize U K p (n + 1) = u'
  generalize U K p n = u
  generalize p (n + 1) = q
  generalize b n = z
  lib_ring

theorem x0 : X K p b 0 = K.zero := by
  show K.add (K.mul (p 0) K.one) (K.neg (K.mul K.one (p 0))) = K.zero
  generalize p 0 = q
  lib_ring

/-- the sum of the weakenings -/
def Sx : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (Sx n) (K.mul (K.add K.one (K.neg (b n))) (K.mul (C K p b n) (U K p (n + 1))))

/-- **the cross difference as a sum over the links** -/
theorem xs_sum : ∀ n, K.add (K.mul (C K p b (n + 1)) (U K p n)) (K.neg (K.mul (C K p b n) (U K p (n + 1)))) = Sx K p b n
  | 0 => x0 K p b
  | n + 1 => by
    show X K p b (n + 1) = K.add (Sx K p b n) _
    rw [xs, ← xs_sum n]
    rfl

variable (O : ORing K) (h1 : O.le K.zero K.one) (hp : ∀ n, O.le (tw K) (p n)) (hb : ∀ n, O.le K.zero (K.add K.one (K.neg (b n))))

include h1 hp in
/-- the full chain grows -/
theorem U_gr : ∀ n, O.le K.one (U K p n) ∧ O.le (U K p n) (U K p (n + 1))
  | 0 => ⟨O.le_refl _, by
      show O.le K.one (p 0)
      refine O.le_trans _ _ _ ?_ (hp 0)
      exact of_cert K O _ _ _ h1 (by
        unfold tw
        lib_ring)⟩
  | n + 1 => by
    obtain ⟨a, g⟩ := U_gr n
    have a' := O.le_trans _ _ _ a g
    refine ⟨a', ?_⟩
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (to_sub K O _ _ (hp (n + 1))) (O.le_trans _ _ _ h1 a')) (to_sub K O _ _ g)) ?_
    rw [U_s]
    generalize U K p (n + 1) = u'
    generalize U K p n = u
    generalize p (n + 1) = q
    unfold tw
    lib_ring

include h1 hp hb in
theorem all : ∀ n, O.le (U K p n) (C K p b n) ∧ O.le (U K p (n + 1)) (C K p b (n + 1)) ∧ O.le K.zero (X K p b n)
  | 0 => ⟨O.le_refl _, O.le_refl _, by
      rw [x0]
      exact O.le_refl _⟩
  | n + 1 => by
    obtain ⟨a, a', x⟩ := all n
    have g := U_gr K p O h1 hp n
    have g' := U_gr K p O h1 hp (n + 1)
    have u0 := O.le_trans _ _ _ h1 g.1
    have u1 := O.le_trans _ _ _ h1 g'.1
    have u2 := O.le_trans _ _ _ u1 g'.2
    have x' : O.le K.zero (X K p b (n + 1)) := by
      rw [xs]
      exact nn_add K O _ _ x (O.mul_nonneg _ _ (hb n) (O.mul_nonneg _ _ (O.le_trans _ _ _ u0 a) u1))
    refine ⟨a', ?_, x'⟩
    refine TwistDet.can K O (U K p (n + 1)) _ _ g'.1 ?_
    refine of_cert K O _ _ _ (nn_add K O _ _ x' (O.mul_nonneg _ _ (to_sub K O _ _ a') u2)) ?_
    unfold X
    show K.add (K.mul (U K p (n + 1)) (C K p b (n + 1 + 1))) (K.neg (K.mul (U K p (n + 1)) (U K p (n + 1 + 1)))) = _
    generalize C K p b (n + 1 + 1) = c2
    generalize U K p (n + 1 + 1) = v2
    generalize C K p b (n + 1) = c'
    generalize U K p (n + 1) = v1
    lib_ring

include h1 hp hb in
/-- **weaker links, larger determinant** -/
theorem ge (n : Nat) : O.le (U K p n) (C K p b n) := (all K p b O h1 hp hb n).1

end TwPiv
#print axioms TwPiv.U_s
#print axioms TwPiv.C_s
#print axioms TwPiv.xs
#print axioms TwPiv.x0
#print axioms TwPiv.xs_sum
#print axioms TwPiv.U_gr
#print axioms TwPiv.all
#print axioms TwPiv.ge
