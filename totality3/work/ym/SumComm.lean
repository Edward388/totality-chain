/-
  ym/SumComm — T45, G78m route (f), part 6c(f): finite double sums.
    sumN_comm   Σ_{i<n} Σ_{j<m} F i j = Σ_{j<m} Σ_{i<n} F i j
    sumN_mulL   Σ c · f = c · Σ f
  Regions (triangles {D + 2 ≤ M}) are handled as indicators inside a square, so the summation order of the
  correlation sum in CgSplit.cgc_split can be swapped (outer M instead of outer D).
  Lean 4 core only, no axioms.
-/
import ym.ThetaConv3

namespace SumComm

open YMChain

variable {R : Type} (K : DetChain.CRing R)

theorem sumN_comm (F : Nat → Nat → R) (m : Nat) : ∀ n,
    QBinom.sumN K (fun i => QBinom.sumN K (fun j => F i j) m) n = QBinom.sumN K (fun j => QBinom.sumN K (fun i => F i j) n) m
  | 0 => (ThetaDup2.sumN_zero K m).symm
  | n + 1 => by
    show K.add (QBinom.sumN K (fun i => QBinom.sumN K (fun j => F i j) m) n) (QBinom.sumN K (fun j => F n j) m)
      = QBinom.sumN K (fun j => K.add (QBinom.sumN K (fun i => F i j) n) (F n j)) m
    rw [sumN_comm F m n, QBinom.sumN_add]

theorem sumN_mulL (c : R) (f : Nat → R) : ∀ n, QBinom.sumN K (fun i => K.mul c (f i)) n = K.mul c (QBinom.sumN K f n)
  | 0 => by show K.zero = K.mul c K.zero; rw [DetChain.mul_zero]
  | n + 1 => by
    show K.add (QBinom.sumN K (fun i => K.mul c (f i)) n) (K.mul c (f n)) = K.mul c (K.add (QBinom.sumN K f n) (f n))
    rw [sumN_mulL c f n, K.distrib]

end SumComm

#print axioms SumComm.sumN_comm
#print axioms SumComm.sumN_mulL
