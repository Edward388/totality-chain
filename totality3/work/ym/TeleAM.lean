/-
  ym/TeleAM — T45, G56e-4b: the telescoping sandwich for the window sums of g(k) = 2k·y^{k²} (y = Q² ∈ [0,1]).
    dk_nn   D(k) = 1 − y^{4k+4} − (1 − y²)·2(k+1)·y^{2k+1} ≥ 0,
            by D(0) = (1 − y²)(1 − y)² and D(k+1) = y²·D(k) + (1 − y²)(1 − y^{2k+3})²
    tele    (1 − y²)·2(k+1)·y^{(k+1)²} ≤ y^{k²} − y^{(k+2)²}
  so (1 − y²)·Σ_{e<m} g(j+1+2e) ≤ y^{j²} − y^{(j+2m)²} by telescoping (the window sum W(j+1) is at most h(j)/(1 − y²)).
  Lean 4 core only, no axioms.
-/
import ym.DiagStep
import ym.DiagCIg
import ym.RingZ

namespace TeleAM

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sq_nn (u v : R) : O.le K.zero (K.mul (K.add u (K.neg v)) (K.add u (K.neg v))) := by
  cases O.le_total u v with
  | inl h =>
    have a := AltSum.le_sub K O _ _ h
    refine O.le_trans _ _ _ (O.mul_nonneg _ _ a a) (N0Close.le_eq K O _ _ ?_)
    lib_ring
  | inr h =>
    have a := AltSum.le_sub K O _ _ h
    exact O.mul_nonneg _ _ a a

def D (y : R) (k : Nat) : R :=
  K.add (K.add K.one (K.neg (pwR K y (4 * k + 4))))
    (K.neg (K.mul (K.mul (K.add K.one (K.neg (K.mul y y))) (cN K (2 * (k + 1)))) (pwR K y (2 * k + 1))))

theorem dk_nn (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) :
    ∀ k, O.le K.zero (D K y k)
  | 0 => by
    have u := AltSum.le_sub K O K.one (K.mul y y)
      (O.le_trans _ _ _ (O.mul_le_mul_right _ _ y hy1 hy0) (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (K.one_mul y)) hy1))
    have t := O.mul_nonneg _ _ u (sq_nn K O K.one y)
    refine O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_)
    show _ = K.add (K.add K.one (K.neg (K.mul (K.mul (K.mul (K.mul K.one y) y) y) y)))
      (K.neg (K.mul (K.mul (K.add K.one (K.neg (K.mul y y))) (K.add K.one (K.add K.one K.zero))) (K.mul K.one y)))
    lib_ring
  | k + 1 => by
    have ih := dk_nn h1 y hy0 hy1 k
    have u := AltSum.le_sub K O K.one (K.mul y y)
      (O.le_trans _ _ _ (O.mul_le_mul_right _ _ y hy1 hy0) (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (K.one_mul y)) hy1))
    have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ hy0 hy0) ih
    have b := O.mul_nonneg _ _ u (sq_nn K O K.one (K.mul (pwR K y (2 * k + 1)) (K.mul y y)))
    have s := HeatGoodL.add_nn K O _ _ a b
    refine O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_)
    unfold D
    rw [DiagStep.pw_split K y (4 * k + 4) 4 (4 * (k + 1) + 4) (by lib_nat),
      DiagStep.pw_split K y (2 * k + 1) 2 (2 * (k + 1) + 1) (by lib_nat),
      DiagStep.pw_split K y (2 * k + 1) (2 * k + 3) (4 * k + 4) (by lib_nat),
      DiagStep.pw_split K y (2 * k + 1) 2 (2 * k + 3) (by lib_nat),
      DiagStep.cN_sum K (2 * (k + 1)) 2 (2 * (k + 1 + 1)) (by lib_nat)]
    show _ = K.add (K.add K.one (K.neg (K.mul (K.mul (pwR K y (2 * k + 1)) (K.mul (pwR K y (2 * k + 1))
        (K.mul (K.mul K.one y) y))) (K.mul (K.mul (K.mul (K.mul K.one y) y) y) y))))
      (K.neg (K.mul (K.mul (K.add K.one (K.neg (K.mul y y))) (K.add (cN K (2 * (k + 1))) (K.add K.one (K.add K.one K.zero))))
        (K.mul (pwR K y (2 * k + 1)) (K.mul (K.mul K.one y) y))))
    rw [show pwR K y 2 = K.mul y y from by show K.mul (K.mul K.one y) y = K.mul y y; lib_ring]
    generalize pwR K y (2 * k + 1) = P; generalize cN K (2 * (k + 1)) = c
    ring_z

/-- **telescoping sandwich**: (1 − y²)·2(k+1)·y^{(k+1)²} ≤ y^{k²} − y^{(k+2)²} -/
theorem tele (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (k : Nat) :
    O.le (K.mul (K.add K.one (K.neg (K.mul y y))) (K.mul (cN K (2 * (k + 1))) (pwR K y ((k + 1) * (k + 1)))))
      (K.add (pwR K y (k * k)) (K.neg (pwR K y ((k + 2) * (k + 2))))) := by
  have t := O.mul_nonneg _ _ (AreaLower.pw_nn K O y hy0 h1 (k * k)) (dk_nn K O h1 y hy0 hy1 k)
  apply DiagCIg.le_of_sub K O
  refine O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_)
  unfold D
  rw [DiagStep.pw_split K y (k * k) (2 * k + 1) ((k + 1) * (k + 1)) (by lib_nat),
    DiagStep.pw_split K y (k * k) (4 * k + 4) ((k + 2) * (k + 2)) (by lib_nat)]
  generalize pwR K y (k * k) = a; generalize pwR K y (2 * k + 1) = b; generalize pwR K y (4 * k + 4) = c
  generalize cN K (2 * (k + 1)) = n
  lib_ring

end TeleAM

#print axioms TeleAM.sq_nn
#print axioms TeleAM.dk_nn
#print axioms TeleAM.tele
