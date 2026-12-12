/-
  lib/ChebParity.lean — T46 shared library: parity and the value at 1 of the Chebyshev polynomials of
  lib/ChebPoly, over any commutative ring:
    ev_T_one       T_n(1) = 1
    cf_parity      (-1)^j [x^j] T_n = (-1)^n [x^j] T_n
    cheb_negX      T_n ∘ (-x) ≡ (-1)^n T_n                (coefficientwise)
    demo_t5_neg    T_5(-x) = -T_5(x) over Int
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebComp

namespace LibChebParity
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyComp LibCompLaws
  LibCompBridge LibResScaleX LibChebPoly

variable {R : Type} (K : CRing R)

theorem ev_T2 (n : Nat) (x : R) :
    ev K (chT K (n + 2)) x = K.add (K.mul x (K.mul (two K) (ev K (chT K (n + 1)) x))) (K.neg (ev K (chT K n) x)) := by
  show ev K (addP K (K.zero :: mulC K (two K) (chT K (n + 1))) (mulC K (K.neg K.one) (chT K n))) x = _
  rw [ev_addP, ev_cons, ev_mulC, ev_mulC]; lib_ring

theorem ev_T_pair : ∀ n : Nat, And (ev K (chT K n) K.one = K.one) (ev K (chT K (n + 1)) K.one = K.one)
  | 0 => ⟨by show K.add K.one (K.mul K.one K.zero) = K.one; lib_ring,
          by show K.add K.zero (K.mul K.one (K.add K.one (K.mul K.one K.zero))) = K.one; lib_ring⟩
  | n + 1 => ⟨(ev_T_pair n).2, by
      rw [ev_T2, (ev_T_pair n).2, (ev_T_pair n).1]; unfold two; lib_ring⟩

/-- **T_n(1) = 1.** -/
theorem ev_T_one (n : Nat) : ev K (chT K n) K.one = K.one := (ev_T_pair K n).1

theorem pw_succ (c : R) (j : Nat) : pw K c (j + 1) = K.mul (pw K c j) c := rfl

def Par (n : Nat) : Prop := ∀ j, K.mul (pw K (K.neg K.one) j) (cf K (chT K n) j) = K.mul (pw K (K.neg K.one) n) (cf K (chT K n) j)

theorem par0 : Par K 0 := fun j => by
  cases j with
  | zero => rfl
  | succ j => show K.mul _ K.zero = K.mul _ K.zero; lib_ring

theorem par1 : Par K 1 := fun j => by
  cases j with
  | zero => show K.mul K.one K.zero = K.mul (K.mul K.one (K.neg K.one)) K.zero; lib_ring
  | succ j =>
    cases j with
    | zero => rfl
    | succ j => show K.mul _ K.zero = K.mul _ K.zero; lib_ring

theorem par_step (n : Nat) (h0 : Par K n) (h1 : Par K (n + 1)) : Par K (n + 2) := fun j => by
  cases j with
  | zero =>
    rw [cf_T2_zero, show pw K (K.neg K.one) (n + 2) = K.mul (K.mul (pw K (K.neg K.one) n) (K.neg K.one)) (K.neg K.one) from rfl]
    have e := h0 0
    have e' : cf K (chT K n) 0 = K.mul (pw K (K.neg K.one) n) (cf K (chT K n) 0) := by
      rw [← e]; show cf K (chT K n) 0 = K.mul K.one _; lib_ring
    have g : K.mul (K.mul (K.mul (pw K (K.neg K.one) n) (K.neg K.one)) (K.neg K.one)) (K.neg (cf K (chT K n) 0))
        = K.neg (K.mul (pw K (K.neg K.one) n) (cf K (chT K n) 0)) := by lib_ring
    rw [g]
    have g2 : K.mul K.one (K.neg (cf K (chT K n) 0)) = K.neg (cf K (chT K n) 0) := by lib_ring
    exact g2.trans (congrArg K.neg e')
  | succ j =>
    rw [cf_T2_succ, pw_succ, show pw K (K.neg K.one) (n + 2) = K.mul (pw K (K.neg K.one) (n + 1)) (K.neg K.one) from rfl]
    have a1 := h1 j
    have a0 := h0 (j + 1)
    rw [pw_succ] at a0
    rw [show pw K (K.neg K.one) (n + 1) = K.mul (pw K (K.neg K.one) n) (K.neg K.one) from rfl] at a1 ⊢
    have g : K.mul (K.mul (pw K (K.neg K.one) j) (K.neg K.one))
          (K.add (K.mul (two K) (cf K (chT K (n + 1)) j)) (K.neg (cf K (chT K n) (j + 1))))
        = K.add (K.neg (K.mul (two K) (K.mul (pw K (K.neg K.one) j) (cf K (chT K (n + 1)) j))))
            (K.neg (K.mul (K.mul (pw K (K.neg K.one) j) (K.neg K.one)) (cf K (chT K n) (j + 1)))) := by lib_ring
    rw [g, a1, a0]; lib_ring

theorem par_pair : ∀ n : Nat, And (Par K n) (Par K (n + 1))
  | 0 => ⟨par0 K, par1 K⟩
  | n + 1 => ⟨(par_pair n).2, par_step K n (par_pair n).1 (par_pair n).2⟩

theorem cf_parity (n j : Nat) :
    K.mul (pw K (K.neg K.one) j) (cf K (chT K n) j) = K.mul (pw K (K.neg K.one) n) (cf K (chT K n) j) :=
  (par_pair K n).1 j

/-- **Parity.** `T_n ∘ (−x) ≡ (−1)^n T_n`. -/
theorem cheb_negX (n : Nat) : CEq K (compP K [K.zero, K.neg K.one] (chT K n)) (mulC K (pw K (K.neg K.one) n) (chT K n)) :=
  fun j => by rw [← scaleX_compP, cf_scaleX, cf_mulC, cf_parity]

theorem demo_t5_neg : compP LibInt.intR [0, -1] (chT LibInt.intR 5) = [0, -5, 0, 20, 0, -16, 0] := by decide

theorem demo_t5 : chT LibInt.intR 5 = [0, 5, 0, -20, 0, 16] := by decide

end LibChebParity

#print axioms LibChebParity.ev_T2
#print axioms LibChebParity.ev_T_pair
#print axioms LibChebParity.ev_T_one
#print axioms LibChebParity.pw_succ
#print axioms LibChebParity.par0
#print axioms LibChebParity.par1
#print axioms LibChebParity.par_step
#print axioms LibChebParity.par_pair
#print axioms LibChebParity.cf_parity
#print axioms LibChebParity.cheb_negX
#print axioms LibChebParity.demo_t5_neg
#print axioms LibChebParity.demo_t5
