/-
  ns/LocalDefect.lean — T37 cycle 1127 (goal G717e, piece 2): the local defect in the Qe norm, from the scheme
  relations. One step of size 2k (a₀ → a₁, force N₀) against two steps of size k (a₀ → b₁ → b₂, forces N₀, N₁), over
  an ordered ring without zero divisors. If k ≤ 1, k⁴ν⁴B₅(a₀) ≤ k³V, Σw|N₀ − N₁|² ≤ kF, and Σw²|N₁|², Σw⁴|a₀|²,
  Σw²|N₀ − N₁|², Σw³|N₁|² ≤ E, then
    local_defect   Qe(a₁, b₂) = νZ(a₁ − b₂) + kν²A(a₁ − b₂) ≤ k³·3(ν(V + F + νE) + ν²(ν²E + E + νE)),
    local_defect'  the same with k·Σw³|N₁|² ≤ E (uniform in the step) and without k ≤ 1
  the hypothesis hΔ of StepCauchy.step_cauchy (DefectSum.defect_sum4, defect_sumV with V = w², DefectOrder.defect_qe).

  Lean 4 core plus ns/DefectSum, ns/DefectOrder, ns/StepCauchy (Qe).
-/
import ns.DefectSum
import ns.DefectOrder
import ns.StepCauchy

namespace LocalDefect
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin ForceBound EnstStep EnstDiff DefectA0
  DefectSum DefectOrder StepCauchy ForceDiff GalerkinForce ModeCount CubeCount ForceUniform NormCompare EnstGalerkin

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem local_defect (l : List I) (kz : I → Mode) (k ν V F E : R) (hk : O.nn k) (hk1 : Le K O.toCone k K.one)
    (hν : O.nn ν) (hE : O.nn E) (h10 : K.one ≠ K.zero) (a0 a1 b1 b2 N0 N1 : I → V3 R)
    (s1 : ∀ r, Step K (K.add k k) ν (wt K kz r) (a1 r) (a0 r) (N0 r)) (s2 : ∀ r, Step K k ν (wt K kz r) (b1 r) (a0 r) (N0 r))
    (s3 : ∀ r, Step K k ν (wt K kz r) (b2 r) (b1 r) (N1 r))
    (hV : Le K O.toCone (K.mul (K.mul (K.mul (K.mul k k) (K.mul k k)) (K.mul (K.mul ν ν) (K.mul ν ν)))
      (lsum K (fun r => K.mul (K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (K.mul (wt K kz r) (wt K kz r))) (wt K kz r)) (dot3 K (a0 r) (a0 r))) l))
      (K.mul (K.mul (K.mul k k) k) V))
    (hF : Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (sub3 K (N0 r) (N1 r)) (sub3 K (N0 r) (N1 r)))) l) (K.mul k F))
    (hH : Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (N1 r) (N1 r))) l) E)
    (hB4 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a0 r) (a0 r))) l) E)
    (hF2 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (sub3 K (N0 r) (N1 r)) (sub3 K (N0 r) (N1 r)))) l) E)
    (hH3 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (dot3 K (N1 r) (N1 r))) l) E) :
    Le K O.toCone (Qe K ν k l kz a1 b2)
      (K.mul (K.mul (K.mul k k) k) (K.mul (k3 K) (K.add (K.mul ν (K.add (K.add V F) (K.mul ν E)))
        (K.mul (K.mul ν ν) (K.add (K.add (K.mul (K.mul ν ν) E) E) (K.mul ν E)))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have dz := defect_sum4 K O l k ν hk hν (wt K kz) hw h10 a0 a1 b1 b2 N0 N1 s1 s2 s3
  have da := defect_sumV K O l k ν hk hν (wt K kz) (fun r => K.mul (wt K kz r) (wt K kz r)) hw (fun r => O.nn_sq _) h10
    a0 a1 b1 b2 N0 N1 s1 s2 s3
  have q := defect_qe K O k ν _ _ _ _ _ _ _ _ V F E hk hk1 hν hE dz da hV hF hH hB4 hF2 hH3
  exact q

theorem local_defect' (l : List I) (kz : I → Mode) (k ν V F E : R) (hk : O.nn k)
    (hν : O.nn ν) (h10 : K.one ≠ K.zero) (a0 a1 b1 b2 N0 N1 : I → V3 R)
    (s1 : ∀ r, Step K (K.add k k) ν (wt K kz r) (a1 r) (a0 r) (N0 r)) (s2 : ∀ r, Step K k ν (wt K kz r) (b1 r) (a0 r) (N0 r))
    (s3 : ∀ r, Step K k ν (wt K kz r) (b2 r) (b1 r) (N1 r))
    (hV : Le K O.toCone (K.mul (K.mul (K.mul (K.mul k k) (K.mul k k)) (K.mul (K.mul ν ν) (K.mul ν ν)))
      (lsum K (fun r => K.mul (K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (K.mul (wt K kz r) (wt K kz r))) (wt K kz r)) (dot3 K (a0 r) (a0 r))) l))
      (K.mul (K.mul (K.mul k k) k) V))
    (hF : Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (sub3 K (N0 r) (N1 r)) (sub3 K (N0 r) (N1 r)))) l) (K.mul k F))
    (hH : Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (N1 r) (N1 r))) l) E)
    (hB4 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a0 r) (a0 r))) l) E)
    (hF2 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (sub3 K (N0 r) (N1 r)) (sub3 K (N0 r) (N1 r)))) l) E)
    (hH3 : Le K O.toCone (K.mul k (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (dot3 K (N1 r) (N1 r))) l)) E) :
    Le K O.toCone (Qe K ν k l kz a1 b2)
      (K.mul (K.mul (K.mul k k) k) (K.mul (k3 K) (K.add (K.mul ν (K.add (K.add V F) (K.mul ν E)))
        (K.mul (K.mul ν ν) (K.add (K.add (K.mul (K.mul ν ν) E) E) (K.mul ν E)))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have dz := defect_sum4 K O l k ν hk hν (wt K kz) hw h10 a0 a1 b1 b2 N0 N1 s1 s2 s3
  have da := defect_sumV K O l k ν hk hν (wt K kz) (fun r => K.mul (wt K kz r) (wt K kz r)) hw (fun r => O.nn_sq _) h10
    a0 a1 b1 b2 N0 N1 s1 s2 s3
  have q := defect_qe' K O k ν _ _ _ _ _ _ _ _ V F E hk hν dz da hV hF hH hB4 hF2 hH3
  exact q

end Gen

end LocalDefect

#print axioms LocalDefect.local_defect
#print axioms LocalDefect.local_defect'
