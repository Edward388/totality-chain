/-
  lib/PowMod.lean — T46 shared library, cycle 105: xⁿ mod q (repeated squaring) and its correctness.

    Cong qc A B          ∃ C, ∀ x, A(x) = q(x)·C(x) + B(x)        (congruence modulo q = qc ++ [1], polynomial witness)
    cong_refl, cong_trans, cong_rem (remainder of p ≡ p mod q), cong_mul
    mulRem, powL         remainder of a product, linear power
    powF                 repeated squaring (n = 2h + b computed with core /, % and checked with Nat.beq — no division lemmas)
    powF_cong            Xⁿ ≡ powF n (mod q)
  (Computing the Frobenius x^p mod f for finite field extensions — the cubic extension 𝔽_{p³} side of agent1 LANGLANDS.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyDiv
import lib.Euler

namespace LibPowMod
open DetChain LibRing LibPoly LibPolyDiv

variable {R : Type} (K : CRing R) (qc : List R)

def Cong (A B : List R) : Prop :=
  ∃ C : List R, ∀ x, ev K A x = K.add (K.mul (ev K (qc ++ [K.one]) x) (ev K C x)) (ev K B x)

theorem cong_refl (A : List R) : Cong K qc A A :=
  ⟨[], fun x => by show _ = K.add (K.mul _ K.zero) _; lib_ring⟩

theorem cong_trans {A B C : List R} (h1 : Cong K qc A B) (h2 : Cong K qc B C) : Cong K qc A C := by
  obtain ⟨D, hD⟩ := h1
  obtain ⟨E, hE⟩ := h2
  refine ⟨addP K D E, fun x => ?_⟩
  rw [hD x, hE x, ev_addP]; lib_ring

theorem cong_rem (p : List R) : Cong K qc p (divM K qc p).2 :=
  ⟨(divM K qc p).1, fun x => (div_spec K qc x p).1⟩

theorem cong_mul {A A' B B' : List R} (h1 : Cong K qc A A') (h2 : Cong K qc B B') :
    Cong K qc (mulP K A B) (mulP K A' B') := by
  obtain ⟨C, hC⟩ := h1
  obtain ⟨D, hD⟩ := h2
  refine ⟨addP K (mulP K C B) (mulP K A' D), fun x => ?_⟩
  rw [ev_mulP, ev_mulP, ev_addP, ev_mulP, ev_mulP, hC x, hD x]
  lib_ring

def mulRem (a b : List R) : List R := (divM K qc (mulP K a b)).2

theorem cong_mulRem {A A' B B' : List R} (h1 : Cong K qc A A') (h2 : Cong K qc B B') :
    Cong K qc (mulP K A B) (mulRem K qc A' B') :=
  cong_trans K qc (cong_mul K qc h1 h2) (cong_rem K qc _)

def xR : List R := (divM K qc [K.zero, K.one]).2
def oneR : List R := (divM K qc [K.one]).2

def powL : Nat → List R
  | 0 => oneR K qc
  | n + 1 => mulRem K qc (powL n) (xR K qc)

/-- Coefficient list of Xⁿ. -/
def xpow (n : Nat) : List R := LibEulerCrit.monoP K n

theorem cong_xpow_succ (n : Nat) : Cong K qc (xpow K (n + 1)) (mulP K (xpow K n) [K.zero, K.one]) :=
  ⟨[], fun x => by
    rw [ev_mulP]
    unfold xpow
    rw [LibEulerCrit.ev_monoP, LibEulerCrit.ev_monoP]
    show K.mul (LibRing.pw K x n) x = K.add (K.mul _ K.zero) (K.mul (LibRing.pw K x n) (K.add K.zero (K.mul x (K.add K.one (K.mul x K.zero)))))
    lib_ring⟩

theorem powL_cong : ∀ n, Cong K qc (xpow K n) (powL K qc n)
  | 0 => cong_rem K qc _
  | n + 1 => cong_trans K qc (cong_xpow_succ K qc n) (cong_mulRem K qc (powL_cong n) (cong_rem K qc _))

theorem cong_xpow_add (a b : Nat) : Cong K qc (xpow K (a + b)) (mulP K (xpow K a) (xpow K b)) :=
  ⟨[], fun x => by
    rw [ev_mulP]; unfold xpow
    rw [LibEulerCrit.ev_monoP, LibEulerCrit.ev_monoP, LibEulerCrit.ev_monoP, LibEuler.pw_add_r]
    show _ = K.add (K.mul _ K.zero) _
    lib_ring⟩

/-- **Repeated squaring.** -/
def powF : Nat → Nat → List R
  | 0, n => powL K qc n
  | f + 1, n =>
    cond (Nat.beq n 0) (oneR K qc)
      (cond (Nat.beq n (2 * (n / 2) + n % 2))
        (cond (Nat.beq (n % 2) 0) (mulRem K qc (powF f (n / 2)) (powF f (n / 2)))
          (cond (Nat.beq (n % 2) 1) (mulRem K qc (mulRem K qc (powF f (n / 2)) (powF f (n / 2))) (xR K qc)) (powL K qc n)))
        (powL K qc n))

theorem powF_cong : ∀ f n, Cong K qc (xpow K n) (powF K qc f n)
  | 0, n => powL_cong K qc n
  | f + 1, n => by
    show Cong K qc (xpow K n) (cond (Nat.beq n 0) _ _)
    cases h0 : Nat.beq n 0 with
    | true => rw [LibMod.beq_true h0]; exact cong_rem K qc _
    | false =>
      show Cong K qc (xpow K n) (cond (Nat.beq n (2 * (n / 2) + n % 2)) _ _)
      cases h1 : Nat.beq n (2 * (n / 2) + n % 2) with
      | false => exact powL_cong K qc n
      | true =>
        have e := LibMod.beq_true h1
        have ih := powF_cong f (n / 2)
        have sq : Cong K qc (xpow K (n / 2 + n / 2)) (mulRem K qc (powF K qc f (n / 2)) (powF K qc f (n / 2))) :=
          cong_trans K qc (cong_xpow_add K qc _ _) (cong_mulRem K qc ih ih)
        show Cong K qc (xpow K n) (cond (Nat.beq (n % 2) 0) _ _)
        cases h2 : Nat.beq (n % 2) 0 with
        | true =>
          have e' : n = n / 2 + n / 2 := by
            rw [LibMod.beq_true h2, show 2 * (n / 2) + 0 = n / 2 + n / 2 by lib_nat] at e; exact e
          show Cong K qc (xpow K n) (mulRem K qc (powF K qc f (n / 2)) (powF K qc f (n / 2)))
          rw [show xpow K n = xpow K (n / 2 + n / 2) from congrArg (xpow K) e']
          exact sq
        | false =>
          show Cong K qc (xpow K n) (cond (Nat.beq (n % 2) 1) _ _)
          cases h3 : Nat.beq (n % 2) 1 with
          | false => exact powL_cong K qc n
          | true =>
            have e' : n = (n / 2 + n / 2) + 1 := by
              rw [LibMod.beq_true h3, show 2 * (n / 2) + 1 = (n / 2 + n / 2) + 1 by lib_nat] at e; exact e
            show Cong K qc (xpow K n) (mulRem K qc (mulRem K qc (powF K qc f (n / 2)) (powF K qc f (n / 2))) (xR K qc))
            rw [show xpow K n = xpow K ((n / 2 + n / 2) + 1) from congrArg (xpow K) e']
            exact cong_trans K qc (cong_xpow_succ K qc _) (cong_mulRem K qc sq (cong_rem K qc _))

end LibPowMod

section test
open LibPowMod
/-- Test: over ℤ instead of 𝔽_7, x^10 mod (x² + 1) = −1 (x² ≡ −1). -/
example : powF LibInt.intR [1, 0] 10 10 = [-1, 0] := by decide
end test

#print axioms LibPowMod.cong_mul
#print axioms LibPowMod.powL_cong
#print axioms LibPowMod.powF_cong

#print axioms LibPowMod.cong_refl
#print axioms LibPowMod.cong_trans
#print axioms LibPowMod.cong_rem
#print axioms LibPowMod.cong_mulRem
#print axioms LibPowMod.cong_xpow_succ
#print axioms LibPowMod.cong_xpow_add
