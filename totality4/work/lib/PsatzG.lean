/-
  lib/PsatzG.lean — T46 shared library (G1950): the Positivstellensatz and ideal certificates of lib/PsatzN on the shallow
  normal form of lib/PolyNFast2 (balanced products, powers by squaring), with scaled versions for rational multipliers.

    idealG, idealG_sound      e ≡ Σ m_i h_i, h_i = 0 ⇒ e = 0
    psatzG, psatzG_sound      P − Σ λ∏g^e s² − Σ m_i h_i has nonnegative coefficients, variables ≥ 0 ⇒ P ≥ 0
    psatzGZ, psatzGZ_sound    P ≡ Σ λ∏g^e s² + Σ m_i h_i (no sign condition on the variables) ⇒ P ≥ 0
    psatzGS, psatzGS_sound    (D + 1)·P ≡ Σ λ∏g^e s² + Σ m_i h_i ⇒ P ≥ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyNFast2
import lib.PsatzN

namespace LibPsatzG
open DetChain LibRing YMChain LibHandelman LibPolyN LibPolyNFast2 LibPsatzN

def idealG (e : PEN) (hs ms : List PEN) : Bool := identG e (sumMul hs ms)

def psatzG (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN) : Bool :=
  nnG (.add (.add P (.neg (handelSF gs ts))) (.neg (sumMul hs ms)))

def psatzGZ (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN) : Bool :=
  identG P (.add (handelSF gs ts) (sumMul hs ms))

def psatzGS (D : Nat) (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN) : Bool :=
  psatzGZ (.mul (.c (Int.ofNat (D + 1))) P) gs ts hs ms

section
variable {R : Type} (K : CRing R)

theorem idealG_sound (e : PEN) (hs ms : List PEN) (h : idealG e hs ms = true) (env : List R) (hz : AllZero K env hs) :
    evalEN K env e = K.zero := by
  rw [identG_sound K _ _ h env]; exact sumMul_zero K env hs ms hz

variable (O : ORing K)

theorem psatzG_sound (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN)
    (h : psatzG P gs ts hs ms = true) (env : List R) (henv : EnvNN K O env) (hg : GensNNN K O env gs)
    (hz : AllZero K env hs) : O.le K.zero (evalEN K env P) := by
  have h1 := nnG_sound K O _ h env henv
  have h1' : O.le K.zero (K.add (K.add (evalEN K env P) (K.neg (evalEN K env (handelSF gs ts))))
      (K.neg (evalEN K env (sumMul hs ms)))) := h1
  rw [sumMul_zero K env hs ms hz,
    show ∀ A : R, K.add A (K.neg K.zero) = A from fun A => by lib_ring] at h1'
  exact split_nn K O _ _ h1' (handelSF_nn K O env gs hg ts)

/-- **Exact form (no sign condition on the variables).** -/
theorem psatzGZ_sound (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN)
    (h : psatzGZ P gs ts hs ms = true) (env : List R) (hg : GensNNN K O env gs) (hz : AllZero K env hs) :
    O.le K.zero (evalEN K env P) := by
  rw [identG_sound K _ _ h env]
  show O.le K.zero (K.add (evalEN K env (handelSF gs ts)) (evalEN K env (sumMul hs ms)))
  rw [sumMul_zero K env hs ms hz, show ∀ A : R, K.add A K.zero = A from fun A => by lib_ring]
  exact handelSF_nn K O env gs hg ts

/-- **Scaled exact form (rational multipliers).** -/
theorem psatzGS_sound (h10 : K.one ≠ K.zero) (D : Nat) (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN))
    (hs ms : List PEN) (h : psatzGS D P gs ts hs ms = true) (env : List R) (hg : GensNNN K O env gs)
    (hz : AllZero K env hs) : O.le K.zero (evalEN K env P) := by
  have h1 : O.le K.zero (K.mul (castN K (D + 1)) (evalEN K env P)) := psatzGZ_sound K O _ gs ts hs ms h env hg hz
  exact LibBernInterval.cancel_nn K O _ _ (LibLCHeat.castN_nonneg K O _) (LibBernInterval.castN_succ_ne K O h10 D) h1

end

/-- Certificate 4x₀ ≡ (2x₁ + 1)² + 1 + 2·(2x₀ − 2x₁² − 2x₁ − 1) (scale D + 1 = 4). -/
theorem psatzGS_ok : psatzGS 3 (.v 0) [] [(1, [], .add (.mul (.c 2) (.v 1)) (.c 1)), (1, [], .c 1)]
    [.add (.add (.add (.mul (.c 2) (.v 0)) (.mul (.c (-2)) (.pow (.v 1) 2))) (.mul (.c (-2)) (.v 1))) (.c (-1))] [.c 2] = true := by
  decide +kernel

/-- **Example:** 2x₀ = 2x₁² + 2x₁ + 1 ⇒ 0 ≤ x₀ in every ordered ring (scaled certificate, one `decide +kernel`). -/
theorem psatzGS_demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x0 x1 : R)
    (h : evalEN K [x0, x1] (.add (.add (.add (.mul (.c 2) (.v 0)) (.mul (.c (-2)) (.pow (.v 1) 2))) (.mul (.c (-2)) (.v 1))) (.c (-1)))
      = K.zero) : O.le K.zero x0 :=
  psatzGS_sound K O h10 3 (.v 0) [] _ _ _ psatzGS_ok [x0, x1] trivial ⟨h, trivial⟩

end LibPsatzG

#print axioms LibPsatzG.idealG_sound
#print axioms LibPsatzG.psatzG_sound
#print axioms LibPsatzG.psatzGZ_sound
#print axioms LibPsatzG.psatzGS_sound
#print axioms LibPsatzG.psatzGS_demo

#print axioms LibPsatzG.psatzGS_ok
