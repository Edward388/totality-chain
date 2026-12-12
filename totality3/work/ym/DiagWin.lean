/-
  ym/DiagWin — T45, G56e-4 (first piece): the diagonal sum DS of DiagSum as a difference of two step-2 window sums
  of F(2k) = FF k = 2k·Q^{2k²}:
      DS q j = A·(2·E(j+1) − FF(2p+j+1)) − B·E(j),   E(j) = Σ_{e ≤ p} FF(2e + j),  p = q + 1,
  A = (2p+2)Q^{4p+3}, B = 2(2p+1).  This is the starting form for the Q → 1 analysis of the box step.
  Lean 4 core only, no axioms.
-/
import ym.DiagSum
import ym.RingZ

namespace DiagWin

open YMChain LinkIntegral SU2Char DiagStep

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- step-2 window sum Σ_{e<n} FF(2e + j) -/
def Ew (Q : R) (j n : Nat) : R := QBinom.sumN K (fun e => FF K Q (2 * e + j)) n

theorem td_sum (Q M B : R) (j : Nat) : ∀ n,
    QBinom.sumN K (fun e => Td K Q M B (2 * e + j)) n = K.add (K.mul M (Ew K Q (j + 1) n)) (K.neg (K.mul B (Ew K Q j n)))
  | 0 => by
    show K.zero = K.add (K.mul M K.zero) (K.neg (K.mul B K.zero))
    lib_ring
  | n + 1 => by
    have ih := td_sum Q M B j n
    show K.add (QBinom.sumN K (fun e => Td K Q M B (2 * e + j)) n)
        (K.add (K.mul M (FF K Q (2 * n + j + 1))) (K.neg (K.mul B (FF K Q (2 * n + j))))) =
      K.add (K.mul M (K.add (Ew K Q (j + 1) n) (FF K Q (2 * n + (j + 1)))))
        (K.neg (K.mul B (K.add (Ew K Q j n) (FF K Q (2 * n + j)))))
    rw [ih, show 2 * n + j + 1 = 2 * n + (j + 1) from rfl]
    generalize Ew K Q (j + 1) n = a; generalize Ew K Q j n = b
    generalize FF K Q (2 * n + (j + 1)) = x; generalize FF K Q (2 * n + j) = y
    lib_ring

/-- **window form of the diagonal sum** -/
theorem ds_win (Q : R) (q j : Nat) :
    DiagSum.DS K Q q j =
      K.add (K.mul (DiagSum.Ap K Q (q + 1))
          (K.add (K.mul (cN K 2) (Ew K Q (j + 1) (q + 2))) (K.neg (FF K Q (2 * (q + 1) + (j + 1))))))
        (K.neg (K.mul (Bp K (q + 1)) (Ew K Q j (q + 2)))) := by
  have top : Td K Q (DiagSum.Ap K Q (q + 1)) (Bp K (q + 1)) (2 * (q + 1) + j) =
      K.add (K.mul (DiagSum.Ap K Q (q + 1)) (FF K Q (2 * (q + 1) + (j + 1))))
        (K.neg (K.mul (Bp K (q + 1)) (FF K Q (2 * (q + 1) + j)))) := rfl
  have mp : Mp K Q (q + 1) = K.mul (cN K 2) (DiagSum.Ap K Q (q + 1)) := rfl
  have e1 : Ew K Q (j + 1) (q + 2) = K.add (Ew K Q (j + 1) (q + 1)) (FF K Q (2 * (q + 1) + (j + 1))) := rfl
  have e0 : Ew K Q j (q + 2) = K.add (Ew K Q j (q + 1)) (FF K Q (2 * (q + 1) + j)) := rfl
  unfold DiagSum.DS
  rw [top, td_sum K Q (Mp K Q (q + 1)) (Bp K (q + 1)) j (q + 1), mp, e1, e0]
  generalize DiagSum.Ap K Q (q + 1) = A; generalize Bp K (q + 1) = B
  generalize Ew K Q (j + 1) (q + 1) = a; generalize Ew K Q j (q + 1) = b
  generalize FF K Q (2 * (q + 1) + (j + 1)) = x; generalize FF K Q (2 * (q + 1) + j) = y
  have c2 : cN K 2 = K.add K.one K.one := by unfold cN; lib_ring
  rw [c2]
  ring_z

end DiagWin

#print axioms DiagWin.td_sum
#print axioms DiagWin.ds_win
