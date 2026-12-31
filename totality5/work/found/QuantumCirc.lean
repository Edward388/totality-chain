/-
  T184. found/QuantumCirc — quantum circuits as a point (known range):
  * Computational-basis (reversible) gates on bit tuples: NOT, CNOT, Toffoli;
    CNOT is an involution, and CNOT₁₂ ∘ CNOT₂₁ ∘ CNOT₁₂ = SWAP.
  * Single-qubit gates as 2×2 integer matrices (unnormalized):
    H² = 2·I, X² = I, Z² = I, XZ = −ZX (the Pauli anticommutation).
  ZX-calculus rewriting is the diagrammatic line (cited); amplitudes over ℂ
  need the analysis point (T118).

  Lean 4 core only, concrete computations by rfl, no axioms.
-/

namespace Found

namespace QC

def cnot12 : Bool × Bool → Bool × Bool
  | (a, b) => (a, xor a b)

def cnot21 : Bool × Bool → Bool × Bool
  | (a, b) => (xor a b, b)

def swap : Bool × Bool → Bool × Bool
  | (a, b) => (b, a)

theorem cnot_involution (x : Bool × Bool) : cnot12 (cnot12 x) = x := by
  cases x with
  | mk a b => cases a <;> cases b <;> rfl

theorem three_cnots (x : Bool × Bool) : cnot12 (cnot21 (cnot12 x)) = swap x := by
  cases x with
  | mk a b => cases a <;> cases b <;> rfl

def toffoli : Bool × Bool × Bool → Bool × Bool × Bool
  | (a, b, c) => (a, b, xor (a && b) c)

theorem toffoli_involution (x : Bool × Bool × Bool) : toffoli (toffoli x) = x := by
  cases x with
  | mk a bc => cases bc with
    | mk b c => cases a <;> cases b <;> cases c <;> rfl

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def H : M2 := ⟨1, 1, 1, -1⟩
def X : M2 := ⟨0, 1, 1, 0⟩
def Z : M2 := ⟨1, 0, 0, -1⟩

theorem H_sq : mul H H = ⟨2, 0, 0, 2⟩ := rfl
theorem X_sq : mul X X = ⟨1, 0, 0, 1⟩ := rfl
theorem Z_sq : mul Z Z = ⟨1, 0, 0, 1⟩ := rfl
theorem XZ_anti : mul X Z = ⟨0, -1, 1, 0⟩ ∧ mul Z X = ⟨0, 1, -1, 0⟩ := ⟨rfl, rfl⟩
theorem HXH : mul (mul H X) H = ⟨2, 0, 0, -2⟩ := rfl

end QC

end Found

#print axioms Found.QC.cnot_involution
#print axioms Found.QC.three_cnots
#print axioms Found.QC.toffoli_involution
#print axioms Found.QC.H_sq
#print axioms Found.QC.XZ_anti
#print axioms Found.QC.HXH
#print axioms Found.QC.X_sq
#print axioms Found.QC.Z_sq
