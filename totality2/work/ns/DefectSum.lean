/-
  ns/DefectSum.lean — T37 cycle 1097 (goal G717, piece b2): the weighted one-step/two-step defect, summed over modes.
  For the implicit-viscosity scheme with one step of size 2k (a₀ → a₁, force N₀) against two steps of size k
  (a₀ → b₁ → b₂, forces N₀, N₁), over an ordered ring without zero divisors (k, ν ≥ 0, w_r ≥ 0):
    mode_half    |a₁ − b₂|² ≤ 3(x²|a₀|² + k²|N₀ − N₁|² + k²x|N₁|²),   x = kνw
    defect_sum   Σ_r w_r|a₁,r − b₂,r|² ≤ 3(k²ν²·Σ w³|a₀|² + k²·Σ w|N₀ − N₁|² + k³ν·Σ w²|N₁|²).
    defect_sumV  the weak form with a general weight V_r (V = w² gives the A-part of the defect)
    defect_sum4  the same with k⁴ν⁴·Σ w⁵|a₀|² as the first term (sharp viscous part).
  The first sum is B (EnstH2), the last is bounded by ForceH3 with the H³ energy of EnstH3.

  Lean 4 core plus ns/DefectSplit, ns/EnstDiff (sub3), ns/ForceBound (lsum_le).
-/
import ns.DefectSplit
import ns.EnstDiff

namespace DefectSum
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin ForceBound EnstStep EnstDiff DefectA0 DefectSplit

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem mode_half (k ν w : R) (hk : O.nn k) (hν : O.nn ν) (hw : O.nn w) (h10 : K.one ≠ K.zero)
    (a0 a1 b1 b2 N0 N1 : V3 R) (s1 : Step K (K.add k k) ν w a1 a0 N0) (s2 : Step K k ν w b1 a0 N0)
    (s3 : Step K k ν w b2 b1 N1) :
    Le K O.toCone (dot3 K (sub3 K a1 b2) (sub3 K a1 b2))
      (K.mul (k3 K) (K.add (K.add (K.mul (K.mul (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w)) (dot3 K a0 a0))
          (K.mul (K.mul k k) (dot3 K (sub3 K N0 N1) (sub3 K N0 N1))))
        (K.mul (K.mul k k) (K.mul (K.mul (K.mul k ν) w) (dot3 K N1 N1))))) := by
  have cx := half_split K O k ν w a0.x a1.x b1.x b2.x N0.x N1.x hk hν hw h10 s1.1 s2.1 s3.1
  have cy := half_split K O k ν w a0.y a1.y b1.y b2.y N0.y N1.y hk hν hw h10 s1.2.1 s2.2.1 s3.2.1
  have cz := half_split K O k ν w a0.z a1.z b1.z b2.z N0.z N1.z hk hν hw h10 s1.2.2 s2.2.2 s3.2.2
  have s := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ cx cy) cz
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩)
  · show K.add (K.add (K.add (K.mul (K.add a1.x (K.neg b2.x)) (K.add a1.x (K.neg b2.x)))
        (K.mul (K.add a1.y (K.neg b2.y)) (K.add a1.y (K.neg b2.y)))) (K.mul (K.add a1.z (K.neg b2.z)) (K.add a1.z (K.neg b2.z)))) K.zero = _
    lib_ring
  · show _ = K.mul (k3 K) (K.add (K.add (K.mul (K.mul (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w))
          (K.add (K.add (K.mul a0.x a0.x) (K.mul a0.y a0.y)) (K.mul a0.z a0.z)))
        (K.mul (K.mul k k) (K.add (K.add (K.mul (K.add N0.x (K.neg N1.x)) (K.add N0.x (K.neg N1.x)))
          (K.mul (K.add N0.y (K.neg N1.y)) (K.add N0.y (K.neg N1.y)))) (K.mul (K.add N0.z (K.neg N1.z)) (K.add N0.z (K.neg N1.z))))))
      (K.mul (K.mul k k) (K.mul (K.mul (K.mul k ν) w) (K.add (K.add (K.mul N1.x N1.x) (K.mul N1.y N1.y)) (K.mul N1.z N1.z)))))
    generalize k3 K = c
    lib_ring

theorem defect_sum (l : List I) (k ν : R) (hk : O.nn k) (hν : O.nn ν) (w : I → R) (hw : ∀ r, O.nn (w r))
    (h10 : K.one ≠ K.zero) (a0 a1 b1 b2 N0 N1 : I → V3 R)
    (s1 : ∀ r, Step K (K.add k k) ν (w r) (a1 r) (a0 r) (N0 r)) (s2 : ∀ r, Step K k ν (w r) (b1 r) (a0 r) (N0 r))
    (s3 : ∀ r, Step K k ν (w r) (b2 r) (b1 r) (N1 r)) :
    Le K O.toCone (lsum K (fun r => K.mul (w r) (dot3 K (sub3 K (a1 r) (b2 r)) (sub3 K (a1 r) (b2 r)))) l)
      (K.mul (k3 K) (K.add (K.add
        (K.mul (K.mul (K.mul k k) (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (K.mul (w r) (w r)) (w r)) (dot3 K (a0 r) (a0 r))) l))
        (K.mul (K.mul k k) (lsum K (fun r => K.mul (w r) (dot3 K (sub3 K (N0 r) (N1 r)) (sub3 K (N0 r) (N1 r)))) l)))
        (K.mul (K.mul (K.mul k k) (K.mul k ν)) (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (N1 r) (N1 r))) l)))) := by
  have t := lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (w r) _ _ (hw r)
    (mode_half K O k ν (w r) hk hν (hw r) h10 (a0 r) (a1 r) (b1 r) (b2 r) (N0 r) (N1 r) (s1 r) (s2 r) (s3 r))) l
  refine le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩
  rw [add_zero', ← lsum_mul_left, ← lsum_mul_left, ← lsum_mul_left, ← lsum_add, ← lsum_add, ← lsum_mul_left]
  refine lsum_ext K _ _ (fun r => ?_) l
  generalize k3 K = c
  lib_ring

theorem mode_half4 (k ν w : R) (hk : O.nn k) (hν : O.nn ν) (hw : O.nn w) (h10 : K.one ≠ K.zero)
    (a0 a1 b1 b2 N0 N1 : V3 R) (s1 : Step K (K.add k k) ν w a1 a0 N0) (s2 : Step K k ν w b1 a0 N0)
    (s3 : Step K k ν w b2 b1 N1) :
    Le K O.toCone (dot3 K (sub3 K a1 b2) (sub3 K a1 b2))
      (K.mul (k3 K) (K.add (K.add (K.mul (K.mul (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w)) (K.mul (K.mul (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w)) (dot3 K a0 a0)))
          (K.mul (K.mul k k) (dot3 K (sub3 K N0 N1) (sub3 K N0 N1))))
        (K.mul (K.mul k k) (K.mul (K.mul (K.mul k ν) w) (dot3 K N1 N1))))) := by
  have cx := half_split4 K O k ν w a0.x a1.x b1.x b2.x N0.x N1.x hk hν hw h10 s1.1 s2.1 s3.1
  have cy := half_split4 K O k ν w a0.y a1.y b1.y b2.y N0.y N1.y hk hν hw h10 s1.2.1 s2.2.1 s3.2.1
  have cz := half_split4 K O k ν w a0.z a1.z b1.z b2.z N0.z N1.z hk hν hw h10 s1.2.2 s2.2.2 s3.2.2
  have s := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ cx cy) cz
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩)
  · show K.add (K.add (K.add (K.mul (K.add a1.x (K.neg b2.x)) (K.add a1.x (K.neg b2.x)))
        (K.mul (K.add a1.y (K.neg b2.y)) (K.add a1.y (K.neg b2.y)))) (K.mul (K.add a1.z (K.neg b2.z)) (K.add a1.z (K.neg b2.z)))) K.zero = _
    lib_ring
  · show _ = K.mul (k3 K) (K.add (K.add (K.mul (K.mul (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w)) (K.mul (K.mul (K.mul (K.mul k ν) w) (K.mul (K.mul k ν) w))
          (K.add (K.add (K.mul a0.x a0.x) (K.mul a0.y a0.y)) (K.mul a0.z a0.z))))
        (K.mul (K.mul k k) (K.add (K.add (K.mul (K.add N0.x (K.neg N1.x)) (K.add N0.x (K.neg N1.x)))
          (K.mul (K.add N0.y (K.neg N1.y)) (K.add N0.y (K.neg N1.y)))) (K.mul (K.add N0.z (K.neg N1.z)) (K.add N0.z (K.neg N1.z))))))
      (K.mul (K.mul k k) (K.mul (K.mul (K.mul k ν) w) (K.add (K.add (K.mul N1.x N1.x) (K.mul N1.y N1.y)) (K.mul N1.z N1.z)))))
    generalize k3 K = c
    lib_ring

theorem defect_sum4 (l : List I) (k ν : R) (hk : O.nn k) (hν : O.nn ν) (w : I → R) (hw : ∀ r, O.nn (w r))
    (h10 : K.one ≠ K.zero) (a0 a1 b1 b2 N0 N1 : I → V3 R)
    (s1 : ∀ r, Step K (K.add k k) ν (w r) (a1 r) (a0 r) (N0 r)) (s2 : ∀ r, Step K k ν (w r) (b1 r) (a0 r) (N0 r))
    (s3 : ∀ r, Step K k ν (w r) (b2 r) (b1 r) (N1 r)) :
    Le K O.toCone (lsum K (fun r => K.mul (w r) (dot3 K (sub3 K (a1 r) (b2 r)) (sub3 K (a1 r) (b2 r)))) l)
      (K.mul (k3 K) (K.add (K.add
        (K.mul (K.mul (K.mul (K.mul k k) (K.mul k k)) (K.mul (K.mul ν ν) (K.mul ν ν))) (lsum K (fun r => K.mul (K.mul (K.mul (K.mul (w r) (w r)) (K.mul (w r) (w r))) (w r)) (dot3 K (a0 r) (a0 r))) l))
        (K.mul (K.mul k k) (lsum K (fun r => K.mul (w r) (dot3 K (sub3 K (N0 r) (N1 r)) (sub3 K (N0 r) (N1 r)))) l)))
        (K.mul (K.mul (K.mul k k) (K.mul k ν)) (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (N1 r) (N1 r))) l)))) := by
  have t := lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (w r) _ _ (hw r)
    (mode_half4 K O k ν (w r) hk hν (hw r) h10 (a0 r) (a1 r) (b1 r) (b2 r) (N0 r) (N1 r) (s1 r) (s2 r) (s3 r))) l
  refine le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩
  rw [add_zero', ← lsum_mul_left, ← lsum_mul_left, ← lsum_mul_left, ← lsum_add, ← lsum_add, ← lsum_mul_left]
  refine lsum_ext K _ _ (fun r => ?_) l
  generalize k3 K = c
  lib_ring

theorem defect_sumV (l : List I) (k ν : R) (hk : O.nn k) (hν : O.nn ν) (w V : I → R) (hw : ∀ r, O.nn (w r))
    (hV : ∀ r, O.nn (V r)) (h10 : K.one ≠ K.zero) (a0 a1 b1 b2 N0 N1 : I → V3 R)
    (s1 : ∀ r, Step K (K.add k k) ν (w r) (a1 r) (a0 r) (N0 r)) (s2 : ∀ r, Step K k ν (w r) (b1 r) (a0 r) (N0 r))
    (s3 : ∀ r, Step K k ν (w r) (b2 r) (b1 r) (N1 r)) :
    Le K O.toCone (lsum K (fun r => K.mul (V r) (dot3 K (sub3 K (a1 r) (b2 r)) (sub3 K (a1 r) (b2 r)))) l)
      (K.mul (k3 K) (K.add (K.add
        (K.mul (K.mul (K.mul k k) (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (V r) (K.mul (w r) (w r))) (dot3 K (a0 r) (a0 r))) l))
        (K.mul (K.mul k k) (lsum K (fun r => K.mul (V r) (dot3 K (sub3 K (N0 r) (N1 r)) (sub3 K (N0 r) (N1 r)))) l)))
        (K.mul (K.mul (K.mul k k) (K.mul k ν)) (lsum K (fun r => K.mul (K.mul (V r) (w r)) (dot3 K (N1 r) (N1 r))) l)))) := by
  have t := lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (V r) _ _ (hV r)
    (mode_half K O k ν (w r) hk hν (hw r) h10 (a0 r) (a1 r) (b1 r) (b2 r) (N0 r) (N1 r) (s1 r) (s2 r) (s3 r))) l
  refine le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩
  rw [add_zero', ← lsum_mul_left, ← lsum_mul_left, ← lsum_mul_left, ← lsum_add, ← lsum_add, ← lsum_mul_left]
  refine lsum_ext K _ _ (fun r => ?_) l
  generalize k3 K = c
  lib_ring

end Gen

end DefectSum

#print axioms DefectSum.mode_half
#print axioms DefectSum.defect_sum
#print axioms DefectSum.mode_half4
#print axioms DefectSum.defect_sum4
#print axioms DefectSum.defect_sumV
