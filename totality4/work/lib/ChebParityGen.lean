/-
  lib/ChebParityGen.lean — T46 shared library: parity for every solution of the Chebyshev recurrence
  (lib/ChebRec.Rec), over any commutative ring, and its instance for U_n:
    rec_parity     Rec S, S_0 even, S_1 odd  ⇒  (-1)^j [x^j] S_n = (-1)^n [x^j] S_n
    u_parity       (-1)^j [x^j] U_n = (-1)^n [x^j] U_n
    u_negX         U_n ∘ (-x) ≡ (-1)^n U_n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChebU
import lib.CompBridge

namespace LibChebParityGen
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyComp LibCompBridge
  LibResScaleX LibChebPoly LibChebRec LibChebU

variable {R : Type} (K : CRing R)

def ParS (S : Nat → List R) (n : Nat) : Prop :=
  ∀ j, K.mul (pw K (K.neg K.one) j) (cf K (S n) j) = K.mul (pw K (K.neg K.one) n) (cf K (S n) j)

theorem par_step (S : Nat → List R) (hS : Rec K S) (n : Nat) (h0 : ParS K S n) (h1 : ParS K S (n + 1)) :
    ParS K S (n + 2) := fun j => by
  cases j with
  | zero =>
    rw [(hS n).1, show pw K (K.neg K.one) (n + 2) = K.mul (K.mul (pw K (K.neg K.one) n) (K.neg K.one)) (K.neg K.one) from rfl]
    have e' : cf K (S n) 0 = K.mul (pw K (K.neg K.one) n) (cf K (S n) 0) := by
      rw [← h0 0]; show cf K (S n) 0 = K.mul K.one (cf K (S n) 0); lib_ring
    have g : K.mul (K.mul (K.mul (pw K (K.neg K.one) n) (K.neg K.one)) (K.neg K.one)) (K.neg (cf K (S n) 0))
        = K.neg (K.mul (pw K (K.neg K.one) n) (cf K (S n) 0)) := by lib_ring
    rw [g]
    have g2 : K.mul (pw K (K.neg K.one) 0) (K.neg (cf K (S n) 0)) = K.neg (cf K (S n) 0) := by
      show K.mul K.one _ = _; lib_ring
    exact g2.trans (congrArg K.neg e')
  | succ j =>
    rw [(hS n).2 j, show pw K (K.neg K.one) (j + 1) = K.mul (pw K (K.neg K.one) j) (K.neg K.one) from rfl,
      show pw K (K.neg K.one) (n + 2) = K.mul (pw K (K.neg K.one) (n + 1)) (K.neg K.one) from rfl]
    have a1 := h1 j
    have a0 := h0 (j + 1)
    rw [show pw K (K.neg K.one) (j + 1) = K.mul (pw K (K.neg K.one) j) (K.neg K.one) from rfl] at a0
    rw [show pw K (K.neg K.one) (n + 1) = K.mul (pw K (K.neg K.one) n) (K.neg K.one) from rfl] at a1 ⊢
    have g : K.mul (K.mul (pw K (K.neg K.one) j) (K.neg K.one))
          (K.add (K.mul (two K) (cf K (S (n + 1)) j)) (K.neg (cf K (S n) (j + 1))))
        = K.add (K.neg (K.mul (two K) (K.mul (pw K (K.neg K.one) j) (cf K (S (n + 1)) j))))
            (K.neg (K.mul (K.mul (pw K (K.neg K.one) j) (K.neg K.one)) (cf K (S n) (j + 1)))) := by lib_ring
    rw [g, a1, a0]; lib_ring

theorem par_pair (S : Nat → List R) (hS : Rec K S) (p0 : ParS K S 0) (p1 : ParS K S 1) :
    ∀ n, And (ParS K S n) (ParS K S (n + 1))
  | 0 => ⟨p0, p1⟩
  | n + 1 => ⟨(par_pair S hS p0 p1 n).2, par_step K S hS n (par_pair S hS p0 p1 n).1 (par_pair S hS p0 p1 n).2⟩

/-- **Parity of every solution of the recurrence.** -/
theorem rec_parity (S : Nat → List R) (hS : Rec K S) (p0 : ParS K S 0) (p1 : ParS K S 1) (n : Nat) : ParS K S n :=
  (par_pair K S hS p0 p1 n).1

theorem u_par0 : ParS K (chU K) 0 := fun j => by
  cases j with
  | zero => rfl
  | succ j => show K.mul _ K.zero = K.mul _ K.zero; lib_ring

theorem u_par1 : ParS K (chU K) 1 := fun j => by
  rcases j with _ | _ | j
  · show K.mul K.one K.zero = K.mul (K.mul K.one (K.neg K.one)) K.zero; lib_ring
  · rfl
  · show K.mul _ K.zero = K.mul _ K.zero; lib_ring

theorem u_parity (n : Nat) : ParS K (chU K) n := rec_parity K (chU K) (rec_U K) (u_par0 K) (u_par1 K) n

/-- **U_n ∘ (−x) ≡ (−1)^n U_n.** -/
theorem u_negX (n : Nat) : CEq K (compP K [K.zero, K.neg K.one] (chU K n)) (mulC K (pw K (K.neg K.one) n) (chU K n)) :=
  fun j => by rw [← scaleX_compP, cf_scaleX, cf_mulC, u_parity]

theorem demo_u4_neg : compP LibInt.intR [0, -1] (chU LibInt.intR 4) = [1, 0, -12, 0, 16, 0] := by decide

end LibChebParityGen

#print axioms LibChebParityGen.par_step
#print axioms LibChebParityGen.par_pair
#print axioms LibChebParityGen.rec_parity
#print axioms LibChebParityGen.u_par0
#print axioms LibChebParityGen.u_par1
#print axioms LibChebParityGen.u_parity
#print axioms LibChebParityGen.u_negX
#print axioms LibChebParityGen.demo_u4_neg
