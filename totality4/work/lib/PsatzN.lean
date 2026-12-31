/-
  lib/PsatzN.lean — T46 shared library (G1920–G1924): substitution, conversion from the 1–3 variable expression types,
  square factors, ideal-membership certificates and a Positivstellensatz-type certificate for n-variable expressions.

    evs, substN, eval_substN       evalEN env (substN es e) = evalEN (evs env es) e                          (G1920)
    handelSF, handelSF_nn, sosF, sosF_sound     terms λ·∏ g^e·s²                                         (G1921)
    ofPE, ofPE2, ofPE3, eval_ofPE, eval_ofPE2, eval_ofPE3     PE/PE2/PE3 → PEN                         (G1922)
    sumMul, idealF, idealF_sound   e − Σ m_i h_i ≡ 0 and all h_i = 0 ⇒ e = 0                             (G1923)
    psatzF, psatzF_sound           P − Σ λ∏g^e s² − Σ m_i h_i has coefficients ≥ 0 ⇒ P ≥ 0                 (G1924)
    psatzZ, psatzZ_sound           P ≡ Σ λ∏g^e s² + Σ m_i h_i exactly (no sign condition on the variables)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyNFast
import lib.PolyaSubst

namespace LibPsatzN
open DetChain LibRing YMChain LibBernCheck LibBernSub LibHandelman LibPolyN LibPolyNFast LibPolyExpr LibPolyExpr2 LibPolyExpr3

def getE : List PEN → Nat → PEN
  | [], _ => .c 0
  | e :: _, 0 => e
  | _ :: es, i + 1 => getE es i

def substN (es : List PEN) : PEN → PEN
  | .c n => .c n
  | .v i => getE es i
  | .add a b => .add (substN es a) (substN es b)
  | .mul a b => .mul (substN es a) (substN es b)
  | .neg a => .neg (substN es a)
  | .pow a k => .pow (substN es a) k

def handelSF (gs : List PEN) : List (Nat × List Nat × PEN) → PEN
  | [] => .c 0
  | (l, e, s) :: ts => .add (.mul (.mul (.c (Int.ofNat l)) (prodN gs e)) (.mul s s)) (handelSF gs ts)

def sosF (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) : Bool := nnF (.add P (.neg (handelSF gs ts)))

def ofPE : PE → PEN
  | .c n => .c n
  | .X => .v 0
  | .add a b => .add (ofPE a) (ofPE b)
  | .mul a b => .mul (ofPE a) (ofPE b)
  | .neg a => .neg (ofPE a)
  | .pow a k => .pow (ofPE a) k

def ofPE2 : PE2 → PEN
  | .c n => .c n
  | .X => .v 0
  | .Y => .v 1
  | .add a b => .add (ofPE2 a) (ofPE2 b)
  | .mul a b => .mul (ofPE2 a) (ofPE2 b)
  | .neg a => .neg (ofPE2 a)
  | .pow a k => .pow (ofPE2 a) k

def ofPE3 : PE3 → PEN
  | .c n => .c n
  | .X => .v 0
  | .Y => .v 1
  | .Z => .v 2
  | .add a b => .add (ofPE3 a) (ofPE3 b)
  | .mul a b => .mul (ofPE3 a) (ofPE3 b)
  | .neg a => .neg (ofPE3 a)
  | .pow a k => .pow (ofPE3 a) k

def sumMul : List PEN → List PEN → PEN
  | [], _ => .c 0
  | _ :: _, [] => .c 0
  | h :: hs, m :: ms => .add (.mul m h) (sumMul hs ms)

def idealF (e : PEN) (hs ms : List PEN) : Bool := identF e (sumMul hs ms)

def psatzZ (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN) : Bool :=
  identF P (.add (handelSF gs ts) (sumMul hs ms))

def psatzF (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN) : Bool :=
  nnF (.add (.add P (.neg (handelSF gs ts))) (.neg (sumMul hs ms)))

section
variable {R : Type} (K : CRing R)

def evs (env : List R) : List PEN → List R
  | [] => []
  | e :: es => evalEN K env e :: evs env es

theorem getV_evs (env : List R) : ∀ (es : List PEN) (i : Nat), getV K (evs K env es) i = evalEN K env (getE es i)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: es, i + 1 => getV_evs env es i

/-- **G1920: evaluation commutes with substitution.** -/
theorem eval_substN (env : List R) (es : List PEN) : ∀ e : PEN, evalEN K env (substN es e) = evalEN K (evs K env es) e
  | .c _ => rfl
  | .v i => (getV_evs K env es i).symm
  | .add a b => by
    show K.add (evalEN K env (substN es a)) (evalEN K env (substN es b)) = _
    rw [eval_substN env es a, eval_substN env es b]; rfl
  | .mul a b => by
    show K.mul (evalEN K env (substN es a)) (evalEN K env (substN es b)) = _
    rw [eval_substN env es a, eval_substN env es b]; rfl
  | .neg a => by
    show K.neg (evalEN K env (substN es a)) = _
    rw [eval_substN env es a]; rfl
  | .pow a k => by
    show pw K (evalEN K env (substN es a)) k = _
    rw [eval_substN env es a]; rfl

theorem eval_ofPE (x : R) : ∀ e : PE, evalEN K [x] (ofPE e) = evalE K e x
  | .c _ => rfl
  | .X => rfl
  | .add a b => by show K.add (evalEN K [x] (ofPE a)) (evalEN K [x] (ofPE b)) = _; rw [eval_ofPE x a, eval_ofPE x b]; rfl
  | .mul a b => by show K.mul (evalEN K [x] (ofPE a)) (evalEN K [x] (ofPE b)) = _; rw [eval_ofPE x a, eval_ofPE x b]; rfl
  | .neg a => by show K.neg (evalEN K [x] (ofPE a)) = _; rw [eval_ofPE x a]; rfl
  | .pow a k => by show pw K (evalEN K [x] (ofPE a)) k = _; rw [eval_ofPE x a]; rfl

theorem eval_ofPE2 (x y : R) : ∀ e : PE2, evalEN K [x, y] (ofPE2 e) = evalE2 K e x y
  | .c _ => rfl
  | .X => rfl
  | .Y => rfl
  | .add a b => by
    show K.add (evalEN K [x, y] (ofPE2 a)) (evalEN K [x, y] (ofPE2 b)) = _; rw [eval_ofPE2 x y a, eval_ofPE2 x y b]; rfl
  | .mul a b => by
    show K.mul (evalEN K [x, y] (ofPE2 a)) (evalEN K [x, y] (ofPE2 b)) = _; rw [eval_ofPE2 x y a, eval_ofPE2 x y b]; rfl
  | .neg a => by show K.neg (evalEN K [x, y] (ofPE2 a)) = _; rw [eval_ofPE2 x y a]; rfl
  | .pow a k => by show pw K (evalEN K [x, y] (ofPE2 a)) k = _; rw [eval_ofPE2 x y a]; rfl

/-- **G1922: conversion from three-variable expressions.** -/
theorem eval_ofPE3 (x y z : R) : ∀ e : PE3, evalEN K [x, y, z] (ofPE3 e) = evalE3 K e x y z
  | .c _ => rfl
  | .X => rfl
  | .Y => rfl
  | .Z => rfl
  | .add a b => by
    show K.add (evalEN K [x, y, z] (ofPE3 a)) (evalEN K [x, y, z] (ofPE3 b)) = _
    rw [eval_ofPE3 x y z a, eval_ofPE3 x y z b]; rfl
  | .mul a b => by
    show K.mul (evalEN K [x, y, z] (ofPE3 a)) (evalEN K [x, y, z] (ofPE3 b)) = _
    rw [eval_ofPE3 x y z a, eval_ofPE3 x y z b]; rfl
  | .neg a => by show K.neg (evalEN K [x, y, z] (ofPE3 a)) = _; rw [eval_ofPE3 x y z a]; rfl
  | .pow a k => by show pw K (evalEN K [x, y, z] (ofPE3 a)) k = _; rw [eval_ofPE3 x y z a]; rfl

def AllZero (env : List R) : List PEN → Prop
  | [] => True
  | h :: hs => evalEN K env h = K.zero ∧ AllZero env hs

theorem sumMul_zero (env : List R) : ∀ (hs ms : List PEN), AllZero K env hs → evalEN K env (sumMul hs ms) = K.zero
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | h :: hs, m :: ms, ⟨h0, hr⟩ => by
    show K.add (K.mul (evalEN K env m) (evalEN K env h)) (evalEN K env (sumMul hs ms)) = K.zero
    rw [h0, sumMul_zero env hs ms hr]; generalize evalEN K env m = M; lib_ring

/-- **G1923: ideal-membership certificate.** -/
theorem idealF_sound (e : PEN) (hs ms : List PEN) (h : idealF e hs ms = true) (env : List R) (hz : AllZero K env hs) :
    evalEN K env e = K.zero := by
  rw [identF_sound K _ _ h env]; exact sumMul_zero K env hs ms hz

variable (O : ORing K)

theorem handelSF_nn (env : List R) (gs : List PEN) (hg : GensNNN K O env gs) :
    ∀ ts : List (Nat × List Nat × PEN), O.le K.zero (evalEN K env (handelSF gs ts))
  | [] => O.le_refl _
  | (l, e, _) :: ts =>
    nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O l) (prodN_nn K O env gs e hg))
      (LibPolyaSubst.sq_nn K O _)) (handelSF_nn env gs hg ts)

/-- **G1921: Handelman certificate with square factors in n variables.** -/
theorem sosF_sound (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (h : sosF P gs ts = true) (env : List R)
    (henv : EnvNN K O env) (hg : GensNNN K O env gs) : O.le K.zero (evalEN K env P) :=
  split_nn K O _ _ (nnF_sound K O _ h env henv) (handelSF_nn K O env gs hg ts)

/-- **G1924: Positivstellensatz-type certificate** (equalities h_i = 0 with polynomial multipliers). -/
theorem psatzF_sound (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN)
    (h : psatzF P gs ts hs ms = true) (env : List R) (henv : EnvNN K O env) (hg : GensNNN K O env gs)
    (hz : AllZero K env hs) : O.le K.zero (evalEN K env P) := by
  have h1 := nnF_sound K O _ h env henv
  have h1' : O.le K.zero (K.add (K.add (evalEN K env P) (K.neg (evalEN K env (handelSF gs ts))))
      (K.neg (evalEN K env (sumMul hs ms)))) := h1
  rw [sumMul_zero K env hs ms hz,
    show ∀ A : R, K.add A (K.neg K.zero) = A from fun A => by lib_ring] at h1'
  exact split_nn K O _ _ h1' (handelSF_nn K O env gs hg ts)

/-- **Exact form (no sign condition on the variables):** P ≡ Σ λ∏g^e s² + Σ m_i h_i. -/
theorem psatzZ_sound (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN)
    (h : psatzZ P gs ts hs ms = true) (env : List R) (hg : GensNNN K O env gs) (hz : AllZero K env hs) :
    O.le K.zero (evalEN K env P) := by
  rw [identF_sound K _ _ h env]
  show O.le K.zero (K.add (evalEN K env (handelSF gs ts)) (evalEN K env (sumMul hs ms)))
  rw [sumMul_zero K env hs ms hz, show ∀ A : R, K.add A K.zero = A from fun A => by lib_ring]
  exact handelSF_nn K O env gs hg ts

end

/-- x₀² + x₁² − 2x₀x₁ ≥ 0 by one square: (x₀ − x₁)². -/
theorem sos_ok : sosF (.add (.add (.pow (.v 0) 2) (.pow (.v 1) 2)) (.mul (.c (-2)) (.mul (.v 0) (.v 1)))) []
    [(1, [], .add (.v 0) (.neg (.v 1)))] = true := by decide +kernel

/-- If x₀ = x₁² then x₀ ≥ 0: x₀ = x₁² + 1·(x₀ − x₁²). -/
theorem psatz_ok : psatzZ (.v 0) [] [(1, [], .v 1)] [.add (.v 0) (.neg (.pow (.v 1) 2))] [.c 1] = true := by decide +kernel

/-- **Example: x₀ = x₁² ⇒ 0 ≤ x₀** in every ordered ring, no sign assumptions (one `decide +kernel`). -/
theorem psatz_demo {R : Type} (K : CRing R) (O : ORing K) (x0 x1 : R)
    (h : K.add x0 (K.neg (pw K x1 2)) = K.zero) : O.le K.zero x0 :=
  psatzZ_sound K O (.v 0) [] _ _ _ psatz_ok [x0, x1] trivial ⟨h, trivial⟩

end LibPsatzN

#print axioms LibPsatzN.getV_evs
#print axioms LibPsatzN.eval_substN
#print axioms LibPsatzN.eval_ofPE
#print axioms LibPsatzN.eval_ofPE2
#print axioms LibPsatzN.eval_ofPE3
#print axioms LibPsatzN.sumMul_zero
#print axioms LibPsatzN.idealF_sound
#print axioms LibPsatzN.handelSF_nn
#print axioms LibPsatzN.sosF_sound
#print axioms LibPsatzN.psatzF_sound
#print axioms LibPsatzN.psatzZ_sound
#print axioms LibPsatzN.sos_ok
#print axioms LibPsatzN.psatz_demo

#print axioms LibPsatzN.psatz_ok
