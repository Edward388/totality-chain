/-
  ym/CgSum — T45, G78m route (f), part 6c(g): the first sum of CgSplit.cgc_split through Cauchy coefficients.
    dot_sum      dot m L g = Σ_{i < |L|} L_i g(m + i)
    cauchy_part  Σ_j Σ_k a_j b_k g(j + k) = Σ_{T < B} C_T(a, b) g(T),  C_T = Σ_{j+k=T} a_j b_k,  for B ≥ |a| + |b|
  Lean 4 core only, no axioms.
-/
import ym.SumComm

namespace CgSum

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2

variable {R : Type} (K : DetChain.CRing R)

theorem dot_sum (g : Nat → R) : ∀ (L : List R) (m : Nat),
    dot K m L g = QBinom.sumN K (fun i => K.mul (co K L i) (g (m + i))) L.length
  | [], _ => rfl
  | x :: L, m => by
    show K.add (K.mul x (g m)) (dot K (m + 1) L g) = QBinom.sumN K (fun i => K.mul (co K (x :: L) i) (g (m + i))) (L.length + 1)
    rw [dot_sum g L (m + 1), sumN_front]
    show _ = K.add (K.mul x (g m)) (QBinom.sumN K (fun i => K.mul (co K L i) (g (m + (i + 1)))) L.length)
    rw [QBinom.sumN_ext K (fun i => K.mul (co K L i) (g (m + (i + 1)))) (fun i => K.mul (co K L i) (g (m + 1 + i)))
      (fun i => by rw [show m + (i + 1) = m + 1 + i by lib_nat]) L.length]

/-- **Cauchy form of Σ a_j b_k g(j+k)** -/
theorem cauchy_part (a b : List R) (g : Nat → R) (B : Nat) (hB : a.length + b.length ≤ B) :
    dot K 0 a (fun j => dot K 0 b (fun k => g (j + k)))
      = QBinom.sumN K (fun T => K.mul (anti K (fun j k => K.mul (co K a j) (co K b k)) T) (g T)) B := by
  rw [dot_cauchy, dot_sum]
  have e0 : QBinom.sumN K (fun i => K.mul (co K (mulL K a b) i) (g (0 + i))) (mulL K a b).length
      = QBinom.sumN K (fun T => K.mul (co K (mulL K a b) T) (g T)) (mulL K a b).length :=
    QBinom.sumN_ext K _ _ (fun i => by rw [Nat.zero_add]) _
  rw [e0, QBinom.sumN_ext K (fun T => K.mul (anti K (fun j k => K.mul (co K a j) (co K b k)) T) (g T))
    (fun T => K.mul (co K (mulL K a b) T) (g T)) (fun T => by rw [co_mulL]) B]
  have hl := Nat.le_trans (len_mulL_le K a b) hB
  match le_ex _ _ hl with
  | ⟨k, hk⟩ =>
    rw [hk]
    exact (sumN_stab K (fun T => K.mul (co K (mulL K a b) T) (g T)) _ (fun T hT => by
      show K.mul (co K (mulL K a b) T) (g T) = K.zero
      rw [co_ge' K _ T hT]; lib_ring) k).symm

end CgSum

#print axioms CgSum.dot_sum
#print axioms CgSum.cauchy_part
