/-
  lib/EsymPleth22.lean — T46 shared library: power-sum characters of the four plethysms
  Lambda^2 Sym^2, Sym^2 Sym^2, Lambda^2 Lambda^2, Sym^2 Lambda^2 (cleared of denominators).
    pleth_aS   8 p_j(Lambda^2 Sym^2 L) = (p_j^2 + p_2j)^2 − 2 (p_2j^2 + p_4j)
    pleth_sS   8 p_j(Sym^2 Sym^2 L)    = (p_j^2 + p_2j)^2 + 2 (p_2j^2 + p_4j)
    pleth_aA   8 p_j(Lambda^2 Lambda^2 L) = (p_j^2 − p_2j)^2 − 2 (p_2j^2 − p_4j)
    pleth_sA   8 p_j(Sym^2 Lambda^2 L)    = (p_j^2 − p_2j)^2 + 2 (p_2j^2 − p_4j)
    pleth_diff 8 (Sym^2 Sym^2 − Lambda^2 Sym^2) = 4 (p_2j^2 + p_4j), 8 (Sym^2 Lambda^2 − Lambda^2 Lambda^2) = 4 (p_2j^2 − p_4j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKChar

namespace LibEsymPleth22
open DetChain LibRing LibNewton LibEsymSymPow LibEsymAltK LibEsymAltKChar

section
variable {V : Type} (K : CRing V)

theorem tw (L : List V) (j : Nat) :
    K.add (pj K (altk K L 2) j) (pj K (altk K L 2) j) = K.add (K.mul (pj K L j) (pj K L j)) (K.neg (pj K L (j + j))) := by
  rw [pj_alt2]; lib_ring

theorem key_alt (s s2 x : V) (h : K.mul s s = K.add s2 (K.add x x)) :
    K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x))
      = K.add (K.mul (K.add s s) (K.add s s)) (K.neg (K.add (K.add s2 s2) (K.add s2 s2))) := by
  rw [show K.mul (K.add s s) (K.add s s) = K.add (K.add (K.mul s s) (K.mul s s)) (K.add (K.mul s s) (K.mul s s)) from by lib_ring, h]
  lib_ring

theorem key_sym (s s2 x : V) (h : K.add x x = K.add (K.mul s s) s2) :
    K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x))
      = K.add (K.mul (K.add s s) (K.add s s)) (K.add (K.add s2 s2) (K.add s2 s2)) := by
  rw [h]
  lib_ring

/-- **Lambda^2 Sym^2.** -/
theorem pleth_aS (L : List V) (j : Nat) :
    K.add (K.add (K.add (pj K (altk K (symk K L 2) 2) j) (pj K (altk K (symk K L 2) 2) j)) (K.add (pj K (altk K (symk K L 2) 2) j) (pj K (altk K (symk K L 2) 2) j))) (K.add (K.add (pj K (altk K (symk K L 2) 2) j) (pj K (altk K (symk K L 2) 2) j)) (K.add (pj K (altk K (symk K L 2) 2) j) (pj K (altk K (symk K L 2) 2) j)))
      = K.add (K.mul (K.add (K.mul (pj K L j) (pj K L j)) (pj K L (j + j))) (K.add (K.mul (pj K L j) (pj K L j)) (pj K L (j + j)))) (K.neg (K.add (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (pj K L (j + j + (j + j)))) (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (pj K L (j + j + (j + j)))))) := by
  have hM := pj_alt2 K (symk K L 2) j
  have hS : K.add (pj K (symk K L 2) j) (pj K (symk K L 2) j) = (K.add (K.mul (pj K L j) (pj K L j)) (pj K L (j + j))) := pj_sym2 K L j
  have hS2 : K.add (pj K (symk K L 2) (j + j)) (pj K (symk K L 2) (j + j)) = (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (pj K L (j + j + (j + j)))) := pj_sym2 K L (j + j)
  rw [← hS, ← hS2]
  exact key_alt K _ _ _ hM

/-- **Sym^2 Sym^2.** -/
theorem pleth_sS (L : List V) (j : Nat) :
    K.add (K.add (K.add (pj K (symk K (symk K L 2) 2) j) (pj K (symk K (symk K L 2) 2) j)) (K.add (pj K (symk K (symk K L 2) 2) j) (pj K (symk K (symk K L 2) 2) j))) (K.add (K.add (pj K (symk K (symk K L 2) 2) j) (pj K (symk K (symk K L 2) 2) j)) (K.add (pj K (symk K (symk K L 2) 2) j) (pj K (symk K (symk K L 2) 2) j)))
      = K.add (K.mul (K.add (K.mul (pj K L j) (pj K L j)) (pj K L (j + j))) (K.add (K.mul (pj K L j) (pj K L j)) (pj K L (j + j)))) (K.add (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (pj K L (j + j + (j + j)))) (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (pj K L (j + j + (j + j))))) := by
  have hM := pj_sym2 K (symk K L 2) j
  have hS : K.add (pj K (symk K L 2) j) (pj K (symk K L 2) j) = (K.add (K.mul (pj K L j) (pj K L j)) (pj K L (j + j))) := pj_sym2 K L j
  have hS2 : K.add (pj K (symk K L 2) (j + j)) (pj K (symk K L 2) (j + j)) = (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (pj K L (j + j + (j + j)))) := pj_sym2 K L (j + j)
  rw [← hS, ← hS2]
  exact key_sym K _ _ _ hM

/-- **Lambda^2 Lambda^2.** -/
theorem pleth_aA (L : List V) (j : Nat) :
    K.add (K.add (K.add (pj K (altk K (altk K L 2) 2) j) (pj K (altk K (altk K L 2) 2) j)) (K.add (pj K (altk K (altk K L 2) 2) j) (pj K (altk K (altk K L 2) 2) j))) (K.add (K.add (pj K (altk K (altk K L 2) 2) j) (pj K (altk K (altk K L 2) 2) j)) (K.add (pj K (altk K (altk K L 2) 2) j) (pj K (altk K (altk K L 2) 2) j)))
      = K.add (K.mul (K.add (K.mul (pj K L j) (pj K L j)) (K.neg (pj K L (j + j)))) (K.add (K.mul (pj K L j) (pj K L j)) (K.neg (pj K L (j + j))))) (K.neg (K.add (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (K.neg (pj K L (j + j + (j + j))))) (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (K.neg (pj K L (j + j + (j + j))))))) := by
  have hM := pj_alt2 K (altk K L 2) j
  have hS : K.add (pj K (altk K L 2) j) (pj K (altk K L 2) j) = (K.add (K.mul (pj K L j) (pj K L j)) (K.neg (pj K L (j + j)))) := tw K L j
  have hS2 : K.add (pj K (altk K L 2) (j + j)) (pj K (altk K L 2) (j + j)) = (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (K.neg (pj K L (j + j + (j + j))))) := tw K L (j + j)
  rw [← hS, ← hS2]
  exact key_alt K _ _ _ hM

/-- **Sym^2 Lambda^2.** -/
theorem pleth_sA (L : List V) (j : Nat) :
    K.add (K.add (K.add (pj K (symk K (altk K L 2) 2) j) (pj K (symk K (altk K L 2) 2) j)) (K.add (pj K (symk K (altk K L 2) 2) j) (pj K (symk K (altk K L 2) 2) j))) (K.add (K.add (pj K (symk K (altk K L 2) 2) j) (pj K (symk K (altk K L 2) 2) j)) (K.add (pj K (symk K (altk K L 2) 2) j) (pj K (symk K (altk K L 2) 2) j)))
      = K.add (K.mul (K.add (K.mul (pj K L j) (pj K L j)) (K.neg (pj K L (j + j)))) (K.add (K.mul (pj K L j) (pj K L j)) (K.neg (pj K L (j + j))))) (K.add (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (K.neg (pj K L (j + j + (j + j))))) (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (K.neg (pj K L (j + j + (j + j)))))) := by
  have hM := pj_sym2 K (altk K L 2) j
  have hS : K.add (pj K (altk K L 2) j) (pj K (altk K L 2) j) = (K.add (K.mul (pj K L j) (pj K L j)) (K.neg (pj K L (j + j)))) := tw K L j
  have hS2 : K.add (pj K (altk K L 2) (j + j)) (pj K (altk K L 2) (j + j)) = (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (K.neg (pj K L (j + j + (j + j))))) := tw K L (j + j)
  rw [← hS, ← hS2]
  exact key_sym K _ _ _ hM
/-- Differences: 8 (p_j(Sym^2 Sym^2) − p_j(Lambda^2 Sym^2)) = 4 (p_2j^2 + p_4j), and likewise for Lambda^2 L. -/
theorem pleth_diff (L : List V) (j : Nat) :
    And (K.add (K.add (K.add (pj K (symk K (symk K L 2) 2) j) (pj K (symk K (symk K L 2) 2) j)) (K.add (pj K (symk K (symk K L 2) 2) j) (pj K (symk K (symk K L 2) 2) j))) (K.add (K.add (pj K (symk K (symk K L 2) 2) j) (pj K (symk K (symk K L 2) 2) j)) (K.add (pj K (symk K (symk K L 2) 2) j) (pj K (symk K (symk K L 2) 2) j))) = K.add (K.add (K.add (K.add (pj K (altk K (symk K L 2) 2) j) (pj K (altk K (symk K L 2) 2) j)) (K.add (pj K (altk K (symk K L 2) 2) j) (pj K (altk K (symk K L 2) 2) j))) (K.add (K.add (pj K (altk K (symk K L 2) 2) j) (pj K (altk K (symk K L 2) 2) j)) (K.add (pj K (altk K (symk K L 2) 2) j) (pj K (altk K (symk K L 2) 2) j)))) (K.add (K.add (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (pj K L (j + j + (j + j)))) (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (pj K L (j + j + (j + j))))) (K.add (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (pj K L (j + j + (j + j)))) (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (pj K L (j + j + (j + j)))))))
      (K.add (K.add (K.add (pj K (symk K (altk K L 2) 2) j) (pj K (symk K (altk K L 2) 2) j)) (K.add (pj K (symk K (altk K L 2) 2) j) (pj K (symk K (altk K L 2) 2) j))) (K.add (K.add (pj K (symk K (altk K L 2) 2) j) (pj K (symk K (altk K L 2) 2) j)) (K.add (pj K (symk K (altk K L 2) 2) j) (pj K (symk K (altk K L 2) 2) j))) = K.add (K.add (K.add (K.add (pj K (altk K (altk K L 2) 2) j) (pj K (altk K (altk K L 2) 2) j)) (K.add (pj K (altk K (altk K L 2) 2) j) (pj K (altk K (altk K L 2) 2) j))) (K.add (K.add (pj K (altk K (altk K L 2) 2) j) (pj K (altk K (altk K L 2) 2) j)) (K.add (pj K (altk K (altk K L 2) 2) j) (pj K (altk K (altk K L 2) 2) j)))) (K.add (K.add (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (K.neg (pj K L (j + j + (j + j))))) (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (K.neg (pj K L (j + j + (j + j)))))) (K.add (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (K.neg (pj K L (j + j + (j + j))))) (K.add (K.mul (pj K L (j + j)) (pj K L (j + j))) (K.neg (pj K L (j + j + (j + j)))))))) := by
  refine ⟨?_, ?_⟩
  · rw [pleth_sS, pleth_aS]; lib_ring
  · rw [pleth_sA, pleth_aA]; lib_ring
end

end LibEsymPleth22

#print axioms LibEsymPleth22.tw
#print axioms LibEsymPleth22.key_alt
#print axioms LibEsymPleth22.key_sym
#print axioms LibEsymPleth22.pleth_aS
#print axioms LibEsymPleth22.pleth_sS
#print axioms LibEsymPleth22.pleth_aA
#print axioms LibEsymPleth22.pleth_sA
#print axioms LibEsymPleth22.pleth_diff
