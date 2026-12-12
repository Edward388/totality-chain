/-
  lib/ChebU.lean — T46 shared library: Chebyshev polynomials of the second kind as coefficient lists, over
  any commutative ring (U_n(cos t) sin t = sin((n+1) t); U_n is the character of the (n+1)-dimensional
  representation of SU(2)):
    chU 0 = [1], chU 1 = [0, 2], chU (n+2) = 2x chU (n+1) - chU n
    rec_U        U_n satisfies lib/ChebRec.Rec
    T_eq_U       T_(n+1) ≡ U_(n+1) - x U_n                  (coefficientwise)
    ev_U_one     U_n(1) = n + 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebRec
import lib.ChebParity

namespace LibChebU
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibChebPoly LibChebRec

variable {R : Type} (K : CRing R)

/-- Chebyshev polynomial of the second kind. -/
def chU : Nat → List R
  | 0 => [K.one]
  | 1 => [K.zero, two K]
  | n + 2 => addP K (K.zero :: mulC K (two K) (chU (n + 1))) (mulC K (K.neg K.one) (chU n))

theorem cf_U2_zero (n : Nat) : cf K (chU K (n + 2)) 0 = K.neg (cf K (chU K n) 0) := by
  show cf K (addP K (K.zero :: mulC K (two K) (chU K (n + 1))) (mulC K (K.neg K.one) (chU K n))) 0 = _
  rw [cf_addP, cf_mulC]; show K.add K.zero _ = _; lib_ring

theorem cf_U2_succ (n j : Nat) :
    cf K (chU K (n + 2)) (j + 1) = K.add (K.mul (two K) (cf K (chU K (n + 1)) j)) (K.neg (cf K (chU K n) (j + 1))) := by
  show cf K (addP K (K.zero :: mulC K (two K) (chU K (n + 1))) (mulC K (K.neg K.one) (chU K n))) (j + 1) = _
  rw [cf_addP, cf_mulC]; show K.add (cf K (mulC K (two K) (chU K (n + 1))) j) _ = _
  rw [cf_mulC]; lib_ring

theorem rec_U : Rec K (chU K) := fun n => ⟨cf_U2_zero K n, cf_U2_succ K n⟩

/-- The right side `U_(n+1) - x U_n`. -/
def TU (n : Nat) : List R := addP K (chU K (n + 1)) (mulC K (K.neg K.one) (K.zero :: chU K n))

theorem rec_TU : Rec K (TU K) :=
  rec_add K (fun n => chU K (n + 1)) (fun n => mulC K (K.neg K.one) (K.zero :: chU K n))
    (rec_shift K (chU K) (rec_U K)) (rec_mulC K (K.neg K.one) (fun n => K.zero :: chU K n) (rec_x K (chU K) (rec_U K)))

theorem base0 : CEq K (chT K (0 + 1)) (TU K 0) := fun j => by
  rcases j with _ | _ | j
  · show K.zero = K.add K.zero (K.mul (K.neg K.one) K.zero); lib_ring
  · show K.one = K.add (two K) (K.mul (K.neg K.one) K.one); unfold two; lib_ring
  · show K.zero = cf K (addP K [] (mulC K (K.neg K.one) [])) j; rfl

theorem base1 : CEq K (chT K (1 + 1)) (TU K 1) := fun j => by
  rcases j with _ | _ | _ | j
  · show K.add K.zero (K.mul (K.neg K.one) K.one)
      = K.add (K.add K.zero (K.mul (K.neg K.one) K.one)) (K.mul (K.neg K.one) K.zero)
    lib_ring
  · show K.mul (two K) K.zero = K.add (K.mul (two K) K.zero) (K.mul (K.neg K.one) K.zero); lib_ring
  · show K.mul (two K) K.one = K.add (K.mul (two K) (two K)) (K.mul (K.neg K.one) (two K)); unfold two; lib_ring
  · show K.zero = K.zero; rfl

/-- **T_(n+1) ≡ U_(n+1) − x U_n.** -/
theorem T_eq_U (n : Nat) : CEq K (chT K (n + 1)) (TU K n) :=
  rec_unique K (fun n => chT K (n + 1)) (TU K) (rec_shift K (chT K) (rec_T K)) (rec_TU K) (base0 K) (base1 K) n

theorem ev_U2 (n : Nat) (x : R) :
    ev K (chU K (n + 2)) x = K.add (K.mul x (K.mul (two K) (ev K (chU K (n + 1)) x))) (K.neg (ev K (chU K n) x)) := by
  show ev K (addP K (K.zero :: mulC K (two K) (chU K (n + 1))) (mulC K (K.neg K.one) (chU K n))) x = _
  rw [ev_addP, ev_cons, ev_mulC, ev_mulC]; lib_ring

theorem ev_U_pair : ∀ n : Nat, And (ev K (chU K n) K.one = castN K (n + 1)) (ev K (chU K (n + 1)) K.one = castN K (n + 2))
  | 0 => ⟨by show K.add K.one (K.mul K.one K.zero) = K.add K.one K.zero; lib_ring,
          by show K.add K.zero (K.mul K.one (K.add (two K) (K.mul K.one K.zero))) = K.add K.one (K.add K.one K.zero)
             unfold two; lib_ring⟩
  | n + 1 => ⟨(ev_U_pair n).2, by
      rw [ev_U2, (ev_U_pair n).2, (ev_U_pair n).1]
      show K.add (K.mul K.one (K.mul (two K) (K.add K.one (castN K (n + 1))))) (K.neg (castN K (n + 1)))
        = K.add K.one (K.add K.one (castN K (n + 1)))
      unfold two; lib_ring⟩

/-- **U_n(1) = n + 1.** -/
theorem ev_U_one (n : Nat) : ev K (chU K n) K.one = castN K (n + 1) := (ev_U_pair K n).1

theorem demo_u3 : chU LibInt.intR 3 = [0, -4, 0, 8] := by decide

end LibChebU

#print axioms LibChebU.cf_U2_zero
#print axioms LibChebU.cf_U2_succ
#print axioms LibChebU.rec_U
#print axioms LibChebU.rec_TU
#print axioms LibChebU.base0
#print axioms LibChebU.base1
#print axioms LibChebU.T_eq_U
#print axioms LibChebU.ev_U2
#print axioms LibChebU.ev_U_pair
#print axioms LibChebU.ev_U_one
#print axioms LibChebU.demo_u3
