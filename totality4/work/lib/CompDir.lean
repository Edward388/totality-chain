/-
  lib/CompDir.lean — T46 shared library, cycle 829 (G754): Dirichlet coefficients of any cubic/quartic local factor (companion matrix).

  Local factor 1 − c₁X + c₂X² − c₃X³ (+ c₄X⁴), a_k = [X^k] (that factor)⁻¹:
    comp3_a1, comp3_a2   a₁ = c₁, a₂ = c₁² − c₂
    comp3_rec            a_{k+3} = c₁a_{k+2} − c₂a_{k+1} + c₃a_k
    comp4_a1, comp4_rec  quartic version
  Lean 4 core only, no axioms.
-/
import lib.HeckeSplit
import lib.Comp3
import lib.Comp4

namespace LibCompDir
open DetChain LibRing LibTPoly LibTPInv LibTPDirichlet LibComp3 LibComp4

variable {R : Type} (K : CRing R) (c1 c2 c3 c4 : R)

theorem comp3_a1 (N : Nat) (h : 1 ≤ N) : coeff K N (tinv K N (Dm K N 3 (comp3 K c1 c2 c3))) 1 = c1 := by
  rw [LibDirLow.a_one K N 3 h, comp3_c1]

theorem comp3_a2 (N : Nat) (h : 2 ≤ N) :
    coeff K N (tinv K N (Dm K N 3 (comp3 K c1 c2 c3))) 2 = K.add (K.mul c1 c1) (K.neg c2) := by
  rw [LibDirLow.a_two K N 3 h, comp3_c1, comp3_c2]

theorem comp3_rec (N k : Nat) (h : k + 3 ≤ N) :
    coeff K N (tinv K N (Dm K N 3 (comp3 K c1 c2 c3))) (k + 3)
      = K.add (K.add (K.mul c1 (coeff K N (tinv K N (Dm K N 3 (comp3 K c1 c2 c3))) (k + 2)))
          (K.neg (K.mul c2 (coeff K N (tinv K N (Dm K N 3 (comp3 K c1 c2 c3))) (k + 1)))))
          (K.mul c3 (coeff K N (tinv K N (Dm K N 3 (comp3 K c1 c2 c3))) k)) := by
  rw [LibHeckeGL34.gl3_rec K N k h, comp3_c1, comp3_c2, comp3_c3]

theorem comp4_a1 (N : Nat) (h : 1 ≤ N) : coeff K N (tinv K N (Dm K N 4 (comp4 K c1 c2 c3 c4))) 1 = c1 := by
  rw [LibDirLow.a_one K N 4 h, comp4_c1]

theorem comp4_rec (N k : Nat) (h : k + 4 ≤ N) :
    coeff K N (tinv K N (Dm K N 4 (comp4 K c1 c2 c3 c4))) (k + 4)
      = K.add (K.add (K.add (K.mul c1 (coeff K N (tinv K N (Dm K N 4 (comp4 K c1 c2 c3 c4))) (k + 3)))
          (K.neg (K.mul c2 (coeff K N (tinv K N (Dm K N 4 (comp4 K c1 c2 c3 c4))) (k + 2)))))
          (K.mul c3 (coeff K N (tinv K N (Dm K N 4 (comp4 K c1 c2 c3 c4))) (k + 1))))
          (K.neg (K.mul c4 (coeff K N (tinv K N (Dm K N 4 (comp4 K c1 c2 c3 c4))) k))) := by
  rw [LibHeckeGL34.gl4_rec K N k h, comp4_c1, comp4_c2, comp4_c3, comp4_c4]

end LibCompDir

#print axioms LibCompDir.comp3_rec
#print axioms LibCompDir.comp4_rec

#print axioms LibCompDir.comp3_a1
#print axioms LibCompDir.comp3_a2
#print axioms LibCompDir.comp4_a1
