/-
  ym/AnimalCode — T27, cycle 47 (area law, lattice-animal count, step 8): the code of a connected mask is short.
    code_short    every link in ≤ D plaquettes, every plaquette on ≤ w links, comp C = C ⇒ |code C| ≤ D·(|supp n| + w·#C)
  Together with code_inj: connected masks C inject into bit strings of length ≤ D·(|supp n| + w·#C).
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AnimalSupp

namespace AnimalCode

open YMChain GKS S2cComp S2cIter AnimalInj AnimalLen AnimalTouch AnimalDeg AnimalSupp

/-- **|code C| ≤ D·(|supp n| + w·#C) for a connected mask C.** -/
theorem code_short (P : List (List Nat)) (C : List Bool) (n : List Nat) (D w : Nat) (hm : P.length = C.length)
    (hD : allLe (degV P) D) (hw : allQ P w) (hc : (iter P C n P.length).1 = C) :
    (code P C n).length ≤ D * (nz n + w * cnt C) := by
  rw [code_len P C n hm]
  have he := examined_le P (riter P C n P.length).2.1 (iter P C n P.length).2 D
    ((riter_ok P C n hm P.length).2.2.1).symm (examined_touch P C n hm) hD
  have hs := iter_supp w P C n hm hw P.length
  rw [hc] at hs
  exact Nat.le_trans he (Nat.mul_le_mul_left D hs)

end AnimalCode

#print axioms AnimalCode.code_short
