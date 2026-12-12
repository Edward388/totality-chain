/-
  ym/UFlowAB — T45, G44e (the u flow, exact formulas): for any two lists A, B
    c₀(A·B) = Σ_j A_j B_j,     c₁(A·B) = Σ_j A_j (B_{j+1} + B_{j−1})      (B_{−1} = 0, entries past the end = 0),
  so u(A·B) = c₁/(2c₀) = Σ A_j(B_{j+1}+B_{j−1}) / (2 Σ A_j B_j); decimation sends u to u⁴ (DecU.dec_u).
  Lean 4 core only, no axioms.
-/
import ym.SecondRingStep

namespace UFlowAB

open YMChain LinkIntegral SU2Char QBinom SecondRingC1 HeatPair SecondRingShift

variable {R : Type} (K : DetChain.CRing R)

theorem co_ge : ∀ (b : List R) t, b.length ≤ t → co K b t = K.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: b, t + 1, h => co_ge b t (Nat.le_of_succ_le_succ h)

/-- Σ_{k<|b|} δ(k,t) b_k = b_t -/
theorem dsum_co (b : List R) (t : Nat) :
    sumN K (fun k => K.mul (cN K (SU2Haar.dl k t)) (co K b k)) b.length = co K b t := by
  cases Nat.lt_or_ge t b.length with
  | inl h => exact dsum_eq K (co K b) t b.length h
  | inr h => rw [dsum_zero K (co K b) t b.length h, co_ge K b t h]

theorem cgc_sum (a b : List R) (n : Nat) : MigdalCone.cgc K a b n =
    sumN K (fun j => K.mul (co K a j) (sumN K (fun k => K.mul (cN K (Fusion.cg j k n)) (co K b k)) b.length)) a.length := by
  unfold MigdalCone.cgc
  rw [TripleA.dot_sumN]
  apply SecondRing.sumN_ext_lt K _ _ a.length
  intro j _
  rw [TripleA.dot_sumN, Nat.zero_add]
  congr 1
  apply SecondRing.sumN_ext_lt K _ _ b.length
  intro k _
  rw [Nat.zero_add]; lib_ring

/-- **c₀(A·B) = Σ A_j B_j** -/
theorem cgc0 (a b : List R) : MigdalCone.cgc K a b 0 = sumN K (fun j => K.mul (co K a j) (co K b j)) a.length := by
  rw [cgc_sum]
  apply SecondRing.sumN_ext_lt K _ _ a.length
  intro j _
  rw [SecondRing.sumN_ext_lt K _ (fun k => K.mul (cN K (SU2Haar.dl k j)) (co K b k)) b.length (fun k _ => by
    rw [CgSplit.cg_zero, SU2Haar.dl_symm]), dsum_co]

/-- **c₁(A·B) = Σ A_j (B_{j+1} + B_{j−1})** -/
theorem cgc1 (a b : List R) : MigdalCone.cgc K a b 1 =
    sumN K (fun j => K.mul (co K a j) (K.add (co K b (j + 1)) (sh K (co K b) j))) a.length := by
  rw [cgc_sum]
  apply SecondRing.sumN_ext_lt K _ _ a.length
  intro j _
  congr 1
  rw [SecondRing.sumN_ext_lt K _ (fun k => K.add (K.mul (cN K (SU2Haar.dl k (j + 1))) (co K b k))
      (K.mul (cN K (SU2Haar.dl (k + 1) j)) (co K b k))) b.length (fun k _ => by
    rw [CgSplit.cg_one, cN_add]; lib_ring), sumN_add, dsum_co]
  congr 1
  cases j with
  | zero =>
    show sumN K (fun k => K.mul (cN K 0) (co K b k)) b.length = K.zero
    rw [SecondRing.sumN_ext_lt K _ (fun _ => K.zero) b.length (fun k _ => by unfold cN; lib_ring)]
    exact SecondRingShift.sumN_zero K b.length
  | succ j =>
    show sumN K (fun k => K.mul (cN K (SU2Haar.dl k j)) (co K b k)) b.length = co K b j
    exact dsum_co K b j

end UFlowAB

#print axioms UFlowAB.co_ge
#print axioms UFlowAB.dsum_co
#print axioms UFlowAB.cgc_sum
#print axioms UFlowAB.cgc0
#print axioms UFlowAB.cgc1
