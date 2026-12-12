/-
  ns/DefectOrder.lean — T37 cycle 1111 (goal G717, piece b8b): the order count of the one-step/two-step defect, over an
  ordered field (all quantities ≥ 0, 0 ≤ k ≤ 1):
    k2_le       k²X ≤ kX
    lip_k       2k²G + 2k²ν²B ≤ k(2G + 2ν²B)                     (TimeLipW inputs are O(k))
    visc_k3     kν²B₅ ≤ Q  ⇒  k⁴ν⁴B₅ ≤ k³(ν²Q)                    (EnstH4 controls hν²B₅)
    fd_k        FD ≤ 2ι²·B_d·P + 2ι²·B_b·(2S₁Z_d + 2S₀A_d), B_d ≤ kB₁, Z_d ≤ kZ₁, A_d ≤ kA₁, P ≤ P₀, B_b ≤ E,
                S₁ ≤ s₁, S₀ ≤ s₀  ⇒  FD ≤ k·(2ι²B₁P₀ + 2ι²E(2s₁Z₁ + 2s₀A₁))   (ForceDiffW)
    defect_k3   S ≤ 3(k⁴ν⁴B₅ + k²FD + k³νG), k⁴ν⁴B₅ ≤ k³V, FD ≤ kF, G ≤ E  ⇒  S ≤ k³·3(V + F + νE)
    defect_qe   νZ(D) + kν²A(D) ≤ k³·3(ν(V + F + νE) + ν²(ν²E + E + νE)) from the Z- and A-defect bounds (k ≤ 1)
    defect_qe'  the same with k·H₃ ≤ E in place of H₃ ≤ E (uniform in the step: H₃ ~ Σw³|N|² is only O(1/k))
  so the weighted defect Σw|a₁ − b₂|² of DefectSum.defect_sum4 is O(k³) per step under the small-data H⁴ bounds.

  Lean 4 core plus ns/DefectA0 (k3), ns/TruncRate (mm), ns/ForceSob (le_mul_right').
-/
import ns.DefectA0
import ns.TruncRate

namespace DefectOrder
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge DefectA0

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem k2_le (k X : R) (hk : O.nn k) (hk1 : Le K O.toCone k K.one) (hX : O.nn X) :
    Le K O.toCone (K.mul (K.mul k k) X) (K.mul k X) := by
  have m := le_mul_nn K O.toCone k _ _ hk hk1
  have m2 := ForceSob.le_mul_right' K O.toCone m hX
  refine le_trans' K O.toCone _ _ _ m2 ⟨K.zero, O.nn_zero, ?_⟩
  lib_ring

theorem lip_k (k ν G B : R) (hk : O.nn k) (hk1 : Le K O.toCone k K.one) (hG : O.nn G) (hB : O.nn B) :
    Le K O.toCone (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul k k)) G)
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul k k) (K.mul ν ν))) B))
      (K.mul k (K.add (K.mul (K.add K.one K.one) G) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) B)))) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have X := k2_le K O k (K.add (K.mul (K.add K.one K.one) G) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) B))) hk hk1
    (O.nn_add _ _ (O.nn_mul _ _ two hG) (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) hB)))
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ X
  lib_ring

theorem visc_k3 (k ν B5 Q : R) (hk : O.nn k) (h : Le K O.toCone (K.mul (K.mul k (K.mul ν ν)) B5) Q) :
    Le K O.toCone (K.mul (K.mul (K.mul (K.mul k k) (K.mul k k)) (K.mul (K.mul ν ν) (K.mul ν ν))) B5)
      (K.mul (K.mul (K.mul k k) k) (K.mul (K.mul ν ν) Q)) := by
  have m := le_mul_nn K O.toCone (K.mul (K.mul (K.mul k k) k) (K.mul ν ν)) _ _
    (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq k) hk) (O.nn_sq ν)) h
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, ?_⟩)
  · lib_ring
  · lib_ring

theorem fd_k (k ι FD Bd P Bb Zd Ad S1 S0 B1 Z1 A1 P0 E s1 s0 : R) (hk : O.nn k)
    (nBd : O.nn Bd) (nBb : O.nn Bb) (nS1 : O.nn S1) (nS0 : O.nn S0)
    (nP0 : O.nn P0) (nZ1 : O.nn Z1) (nA1 : O.nn A1) (ns1 : O.nn s1) (ns0 : O.nn s0)
    (hFD : Le K O.toCone FD (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul Bd P)))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul Bb
        (K.add (K.mul (K.add K.one K.one) (K.mul S1 Zd)) (K.mul (K.add K.one K.one) (K.mul S0 Ad))))))))
    (hBd : Le K O.toCone Bd (K.mul k B1)) (hZd : Le K O.toCone Zd (K.mul k Z1)) (hAd : Le K O.toCone Ad (K.mul k A1))
    (hP : Le K O.toCone P P0) (hBb : Le K O.toCone Bb E) (hS1 : Le K O.toCone S1 s1) (hS0 : Le K O.toCone S0 s0) :
    Le K O.toCone FD (K.mul k (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul B1 P0)))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul E
        (K.add (K.mul (K.add K.one K.one) (K.mul s1 Z1)) (K.mul (K.add K.one K.one) (K.mul s0 A1)))))))) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have t1 := TruncRate.mm K O _ _ _ _ nBd nP0 hBd hP
  have u1 := TruncRate.mm K O _ _ _ _ nS1 (O.nn_mul _ _ hk nZ1) hS1 hZd
  have u2 := TruncRate.mm K O _ _ _ _ nS0 (O.nn_mul _ _ hk nA1) hS0 hAd
  have u := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ two u1) (le_mul_nn K O.toCone _ _ _ two u2)
  have t2 := TruncRate.mm K O _ _ _ _ nBb
    (O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ ns1 (O.nn_mul _ _ hk nZ1))) (O.nn_mul _ _ two (O.nn_mul _ _ ns0 (O.nn_mul _ _ hk nA1)))) hBb u
  have s := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ two (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) t1))
    (le_mul_nn K O.toCone _ _ _ two (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) t2))
  refine le_trans' K O.toCone _ _ _ hFD (le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩)
  lib_ring

theorem defect_k3 (k ν S B5 FD G V F E : R) (hk : O.nn k) (hν : O.nn ν)
    (hS : Le K O.toCone S (K.mul (k3 K) (K.add (K.add (K.mul (K.mul (K.mul (K.mul k k) (K.mul k k)) (K.mul (K.mul ν ν) (K.mul ν ν))) B5)
      (K.mul (K.mul k k) FD)) (K.mul (K.mul (K.mul k k) (K.mul k ν)) G))))
    (hV : Le K O.toCone (K.mul (K.mul (K.mul (K.mul k k) (K.mul k k)) (K.mul (K.mul ν ν) (K.mul ν ν))) B5) (K.mul (K.mul (K.mul k k) k) V))
    (hF : Le K O.toCone FD (K.mul k F)) (hG : Le K O.toCone G E) :
    Le K O.toCone S (K.mul (K.mul (K.mul k k) k) (K.mul (k3 K) (K.add (K.add V F) (K.mul ν E)))) := by
  have ⟨_, n3, _, _⟩ := kn K O (RatModel.nn_one' K O.toCone)
  have a := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ hV (le_mul_nn K O.toCone _ _ _ (O.nn_sq k) hF))
    (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ (O.nn_sq k) (O.nn_mul _ _ hk hν)) hG)
  refine le_trans' K O.toCone _ _ _ hS (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ n3 a) ⟨K.zero, O.nn_zero, ?_⟩)
  generalize k3 K = c
  lib_ring

theorem defect_qe (k ν ZD AD B5 FD H B4 FD2 H3 V F E : R) (hk : O.nn k) (hk1 : Le K O.toCone k K.one) (hν : O.nn ν)
    (hE : O.nn E)
    (hZ : Le K O.toCone ZD (K.mul (k3 K) (K.add (K.add (K.mul (K.mul (K.mul (K.mul k k) (K.mul k k)) (K.mul (K.mul ν ν) (K.mul ν ν))) B5)
      (K.mul (K.mul k k) FD)) (K.mul (K.mul (K.mul k k) (K.mul k ν)) H))))
    (hA : Le K O.toCone AD (K.mul (k3 K) (K.add (K.add (K.mul (K.mul (K.mul k k) (K.mul ν ν)) B4)
      (K.mul (K.mul k k) FD2)) (K.mul (K.mul (K.mul k k) (K.mul k ν)) H3))))
    (hV : Le K O.toCone (K.mul (K.mul (K.mul (K.mul k k) (K.mul k k)) (K.mul (K.mul ν ν) (K.mul ν ν))) B5) (K.mul (K.mul (K.mul k k) k) V))
    (hF : Le K O.toCone FD (K.mul k F)) (hH : Le K O.toCone H E) (hB4 : Le K O.toCone B4 E)
    (hF2 : Le K O.toCone FD2 E) (hH3 : Le K O.toCone H3 E) :
    Le K O.toCone (K.add (K.mul ν ZD) (K.mul (K.mul k (K.mul ν ν)) AD))
      (K.mul (K.mul (K.mul k k) k) (K.mul (k3 K) (K.add (K.mul ν (K.add (K.add V F) (K.mul ν E)))
        (K.mul (K.mul ν ν) (K.add (K.add (K.mul (K.mul ν ν) E) E) (K.mul ν E)))))) := by
  have ⟨_, n3, _, _⟩ := kn K O (RatModel.nn_one' K O.toCone)
  have z := defect_k3 K O k ν ZD B5 FD H V F E hk hν hZ hV hF hH
  -- k·k⁴ ≤ k·k³ part of the A-term: k³νH3 ≤ k²·(νE) ... use k ≤ 1 on the last term
  have a1 := le_mul_nn K O.toCone (K.mul (K.mul k k) (K.mul ν ν)) _ _ (O.nn_mul _ _ (O.nn_sq k) (O.nn_sq ν)) hB4
  have a2 := le_mul_nn K O.toCone (K.mul k k) _ _ (O.nn_sq k) hF2
  have hkk : Le K O.toCone (K.mul (K.mul (K.mul k k) (K.mul k ν)) H3) (K.mul (K.mul k k) (K.mul ν E)) := by
    have m1 := le_mul_nn K O.toCone (K.mul (K.mul (K.mul k k) k) ν) _ _ (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq k) hk) hν) hH3
    have m2 := ForceSob.le_mul_right' K O.toCone (le_mul_nn K O.toCone (K.mul k k) _ _ (O.nn_sq k) hk1) (O.nn_mul _ _ hν hE)
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ m1 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
      (le_trans' K O.toCone _ _ _ m2 ⟨K.zero, O.nn_zero, ?_⟩)))
    · lib_ring
    · lib_ring
    · lib_ring
  have a := le_trans' K O.toCone _ _ _ hA (le_mul_nn K O.toCone _ _ _ n3 (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ a1 a2) hkk))
  have s := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone ν _ _ hν z) (le_mul_nn K O.toCone (K.mul k (K.mul ν ν)) _ _ (O.nn_mul _ _ hk (O.nn_sq ν)) a)
  refine le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩
  generalize k3 K = c
  lib_ring

theorem defect_qe' (k ν ZD AD B5 FD H B4 FD2 H3 V F E : R) (hk : O.nn k) (hν : O.nn ν)
    (hZ : Le K O.toCone ZD (K.mul (k3 K) (K.add (K.add (K.mul (K.mul (K.mul (K.mul k k) (K.mul k k)) (K.mul (K.mul ν ν) (K.mul ν ν))) B5)
      (K.mul (K.mul k k) FD)) (K.mul (K.mul (K.mul k k) (K.mul k ν)) H))))
    (hA : Le K O.toCone AD (K.mul (k3 K) (K.add (K.add (K.mul (K.mul (K.mul k k) (K.mul ν ν)) B4)
      (K.mul (K.mul k k) FD2)) (K.mul (K.mul (K.mul k k) (K.mul k ν)) H3))))
    (hV : Le K O.toCone (K.mul (K.mul (K.mul (K.mul k k) (K.mul k k)) (K.mul (K.mul ν ν) (K.mul ν ν))) B5) (K.mul (K.mul (K.mul k k) k) V))
    (hF : Le K O.toCone FD (K.mul k F)) (hH : Le K O.toCone H E) (hB4 : Le K O.toCone B4 E)
    (hF2 : Le K O.toCone FD2 E) (hH3 : Le K O.toCone (K.mul k H3) E) :
    Le K O.toCone (K.add (K.mul ν ZD) (K.mul (K.mul k (K.mul ν ν)) AD))
      (K.mul (K.mul (K.mul k k) k) (K.mul (k3 K) (K.add (K.mul ν (K.add (K.add V F) (K.mul ν E)))
        (K.mul (K.mul ν ν) (K.add (K.add (K.mul (K.mul ν ν) E) E) (K.mul ν E)))))) := by
  have ⟨_, n3, _, _⟩ := kn K O (RatModel.nn_one' K O.toCone)
  have z := defect_k3 K O k ν ZD B5 FD H V F E hk hν hZ hV hF hH
  -- k·k⁴ ≤ k·k³ part of the A-term: k³νH3 ≤ k²·(νE) ... use k ≤ 1 on the last term
  have a1 := le_mul_nn K O.toCone (K.mul (K.mul k k) (K.mul ν ν)) _ _ (O.nn_mul _ _ (O.nn_sq k) (O.nn_sq ν)) hB4
  have a2 := le_mul_nn K O.toCone (K.mul k k) _ _ (O.nn_sq k) hF2
  have hkk : Le K O.toCone (K.mul (K.mul (K.mul k k) (K.mul k ν)) H3) (K.mul (K.mul k k) (K.mul ν E)) := by
    have m1 := le_mul_nn K O.toCone (K.mul (K.mul k k) ν) _ _ (O.nn_mul _ _ (O.nn_sq k) hν) hH3
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ m1 ⟨K.zero, O.nn_zero, ?_⟩)
    · lib_ring
    · lib_ring
  have a := le_trans' K O.toCone _ _ _ hA (le_mul_nn K O.toCone _ _ _ n3 (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ a1 a2) hkk))
  have s := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone ν _ _ hν z) (le_mul_nn K O.toCone (K.mul k (K.mul ν ν)) _ _ (O.nn_mul _ _ hk (O.nn_sq ν)) a)
  refine le_trans' K O.toCone _ _ _ s ⟨K.zero, O.nn_zero, ?_⟩
  generalize k3 K = c
  lib_ring

end Gen

end DefectOrder

#print axioms DefectOrder.k2_le
#print axioms DefectOrder.lip_k
#print axioms DefectOrder.visc_k3
#print axioms DefectOrder.fd_k
#print axioms DefectOrder.defect_k3
#print axioms DefectOrder.defect_qe
#print axioms DefectOrder.defect_qe'
