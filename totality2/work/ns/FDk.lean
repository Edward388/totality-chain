/-
  ns/FDk.lean — T37 cycle 1129 (goal G717e, piece 3): the force difference inside the step-size defect is O(k).
  With b₁ the k-step from a₀ (force N₀), N₁ the force at b₁, d = b₁ − a₀, over an ordered field (0 ≤ k ≤ 1):
    lip_kQ     2k²G + 2k²ν²B₅ ≤ k(2G + 2Q)   when kν²B₅ ≤ Q
    fd_scheme  Σ w|N₀ − N₁|² ≤ k·(2ι²(2G₃ + 2Q)P₀ + 2ι²E(2s₁(2G₁ + 2ν²B₃) + 2s₀(2G₂ + 2ν²B₄)))
  given the projection bound Σw|N₀ − N₁|² ≤ Σw|N(b₁) − N(a₀)|², Σw^j|N₀|² ≤ G_j (j = 1, 2, 3), Σw³|a₀|² = B₃,
  Σw⁴|a₀|² = B₄, kν²Σw⁵|a₀|² ≤ Q, 2S₁Z(b₁) + 2S₀A(b₁) ≤ P₀, B(a₀) ≤ E, S₁ ≤ s₁, S₀ ≤ s₀
    fd_scheme'  the same with k·Σw³|N₀|² ≤ G₃ (uniform in the step)
  (ForceDiffW + TimeLipW with V = w³, w, w² + DefectOrder.fd_k).

  Lean 4 core plus ns/ForceDiffW, ns/TimeLipW, ns/DefectOrder.
-/
import ns.ForceDiffW
import ns.TimeLipW
import ns.DefectOrder

namespace FDk
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound ForceH2 ForceH2Bi ForceDiff EnstDiff ForceDiffW EnstStep TimeLipW DefectOrder

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem lip_kQ (k ν G B5 Q : R) (hk : O.nn k) (hk1 : Le K O.toCone k K.one) (hG : O.nn G)
    (hQ : Le K O.toCone (K.mul (K.mul k (K.mul ν ν)) B5) Q) :
    Le K O.toCone (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul k k)) G)
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul k k) (K.mul ν ν))) B5))
      (K.mul k (K.add (K.mul (K.add K.one K.one) G) (K.mul (K.add K.one K.one) Q))) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have a := k2_le K O k (K.mul (K.add K.one K.one) G) hk hk1 (O.nn_mul _ _ two hG)
  have b := le_mul_nn K O.toCone (K.mul (K.add K.one K.one) k) _ _ (O.nn_mul _ _ two hk) hQ
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ a b) ⟨K.zero, O.nn_zero, ?_⟩)
  · lib_ring
  · lib_ring

theorem lip_kQ' (k ν X G B5 Q : R) (hk : O.nn k) (hX : Le K O.toCone (K.mul k X) G)
    (hQ : Le K O.toCone (K.mul (K.mul k (K.mul ν ν)) B5) Q) :
    Le K O.toCone (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul k k)) X)
        (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul k k) (K.mul ν ν))) B5))
      (K.mul k (K.add (K.mul (K.add K.one K.one) G) (K.mul (K.add K.one K.one) Q))) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have a := le_mul_nn K O.toCone (K.mul (K.add K.one K.one) k) _ _ (O.nn_mul _ _ two hk) hX
  have b := le_mul_nn K O.toCone (K.mul (K.add K.one K.one) k) _ _ (O.nn_mul _ _ two hk) hQ
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ a b) ⟨K.zero, O.nn_zero, ?_⟩)
  · lib_ring
  · lib_ring

include mul_inv h10 in
theorem fd_scheme (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι k ν G1 G2 G3 B3 B4 Q P0 E s1 s0 : R) (hk : O.nn k) (hk1 : Le K O.toCone k K.one)
    (hν : O.nn ν) (nG1 : O.nn G1) (nG2 : O.nn G2) (nG3 : O.nn G3) (nB3 : O.nn B3) (nB4 : O.nn B4)
    (nP0 : O.nn P0) (ns1 : O.nn s1) (ns0 : O.nn s0) (a0 b1 N0 N1 : I → V3 R)
    (s2 : ∀ r, Step K k ν (wt K kz r) (b1 r) (a0 r) (N0 r))
    (hproj : Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (sub3 K (N0 r) (N1 r)) (sub3 K (N0 r) (N1 r)))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b1 b1 r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a0 a0 r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b1 b1 r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a0 a0 r)))) l))
    (hG1 : Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N0 r) (N0 r))) l) G1)
    (hG2 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (N0 r) (N0 r))) l) G2)
    (hG3 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (dot3 K (N0 r) (N0 r))) l) G3)
    (hB3 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a0 r) (a0 r))) l) B3)
    (hB4 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a0 r) (a0 r))) l) B4)
    (hQ : Le K O.toCone (K.mul (K.mul k (K.mul ν ν))
      (lsum K (fun r => K.mul (K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a0 r) (a0 r))) l)) Q)
    (hP : Le K O.toCone (K.add (K.mul (K.add K.one K.one) (K.mul (S1w K inv kz l) (Zw K kz l b1)))
      (K.mul (K.add K.one K.one) (K.mul (S0w K inv kz l) (Aw K kz l b1)))) P0)
    (hBb : Le K O.toCone (Bw K kz l a0) E) (hS1 : Le K O.toCone (S1w K inv kz l) s1) (hS0 : Le K O.toCone (S0w K inv kz l) s0) :
    Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (sub3 K (N0 r) (N1 r)) (sub3 K (N0 r) (N1 r)))) l)
      (K.mul k (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (K.add (K.mul (K.add K.one K.one) G3) (K.mul (K.add K.one K.one) Q)) P0)))
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul E
          (K.add (K.mul (K.add K.one K.one) (K.mul s1 (K.add (K.mul (K.add K.one K.one) G1) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) B3)))))
            (K.mul (K.add K.one K.one) (K.mul s0 (K.add (K.mul (K.add K.one K.one) G2) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) B4))))))))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have fdw := force_diffW K O inv mul_inv h10 l kz hd h1 ι b1 a0
  -- the three TimeLipW bounds for d = b₁ − a₀
  have tB := time_lipW K O.toCone l k ν hk hν (wt K kz) (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) hw
    (fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)) b1 a0 N0 s2
  have tZ := time_lipW K O.toCone l k ν hk hν (wt K kz) (wt K kz) hw hw b1 a0 N0 s2
  have tA := time_lipW K O.toCone l k ν hk hν (wt K kz) (fun r => K.mul (wt K kz r) (wt K kz r)) hw (fun r => O.nn_sq _) b1 a0 N0 s2
  have nB5 : O.nn (lsum K (fun r => K.mul (K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a0 r) (a0 r))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw r)) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  have nZN : O.nn (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N0 r) (N0 r))) l) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have nAN : O.nn (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (N0 r) (N0 r))) l) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have nBN : O.nn (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (dot3 K (N0 r) (N0 r))) l) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw r)) (dot3_nn K O.toCone _)) l
  -- B(d) ≤ k(2G₃ + 2Q)
  have hBd : Le K O.toCone (Bw K kz l (dF K b1 a0)) (K.mul k (K.add (K.mul (K.add K.one K.one) G3) (K.mul (K.add K.one K.one) Q))) := by
    have m := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_sq k)) hG3) (le_refl' K O.toCone
      (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul k k) (K.mul ν ν)))
        (lsum K (fun r => K.mul (K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a0 r) (a0 r))) l)))
    exact le_trans' K O.toCone _ _ _ tB (le_trans' K O.toCone _ _ _ m (lip_kQ K O k ν G3 _ Q hk hk1 nG3 hQ))
  -- Z(d) ≤ k(2G₁ + 2ν²B₃),  A(d) ≤ k(2G₂ + 2ν²B₄)
  have hZd : Le K O.toCone (Zw K kz l (dF K b1 a0)) (K.mul k (K.add (K.mul (K.add K.one K.one) G1) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) B3)))) := by
    have m := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_sq k)) hG1)
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq k) (O.nn_sq ν))) hB3)
    exact le_trans' K O.toCone _ _ _ tZ (le_trans' K O.toCone _ _ _ m (lip_k K O k ν G1 B3 hk hk1 nG1 nB3))
  have hAd : Le K O.toCone (Aw K kz l (dF K b1 a0)) (K.mul k (K.add (K.mul (K.add K.one K.one) G2) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) B4)))) := by
    have m := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_sq k)) hG2)
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq k) (O.nn_sq ν))) hB4)
    exact le_trans' K O.toCone _ _ _ tA (le_trans' K O.toCone _ _ _ m (lip_k K O k ν G2 B4 hk hk1 nG2 nB4))
  have nBd : O.nn (Bw K kz l (dF K b1 a0)) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw r)) (dot3_nn K O.toCone _)) l
  have nBb : O.nn (Bw K kz l a0) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw r)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (S1w K inv kz l) := lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (hw p)) l
  have nS0 : O.nn (S0w K inv kz l) := lsum_nn K O.toCone _ (fun p => O.nn_sq _) l
  have fk := fd_k K O k ι _ _ _ _ _ _ _ _ _ _ _ P0 E s1 s0 hk nBd nBb nS1 nS0 nP0
    (O.nn_add _ _ (O.nn_mul _ _ two nG1) (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nB3)))
    (O.nn_add _ _ (O.nn_mul _ _ two nG2) (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nB4))) ns1 ns0
    fdw hBd hZd hAd hP hBb hS1 hS0
  exact le_trans' K O.toCone _ _ _ hproj fk

include mul_inv h10 in
theorem fd_scheme' (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι k ν G1 G2 G3 B3 B4 Q P0 E s1 s0 : R) (hk : O.nn k) (hk1 : Le K O.toCone k K.one)
    (hν : O.nn ν) (nG1 : O.nn G1) (nG2 : O.nn G2) (nB3 : O.nn B3) (nB4 : O.nn B4)
    (nP0 : O.nn P0) (ns1 : O.nn s1) (ns0 : O.nn s0) (a0 b1 N0 N1 : I → V3 R)
    (s2 : ∀ r, Step K k ν (wt K kz r) (b1 r) (a0 r) (N0 r))
    (hproj : Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (sub3 K (N0 r) (N1 r)) (sub3 K (N0 r) (N1 r)))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b1 b1 r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a0 a0 r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b1 b1 r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a0 a0 r)))) l))
    (hG1 : Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N0 r) (N0 r))) l) G1)
    (hG2 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (N0 r) (N0 r))) l) G2)
    (hG3 : Le K O.toCone (K.mul k (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (dot3 K (N0 r) (N0 r))) l)) G3)
    (hB3 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a0 r) (a0 r))) l) B3)
    (hB4 : Le K O.toCone (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a0 r) (a0 r))) l) B4)
    (hQ : Le K O.toCone (K.mul (K.mul k (K.mul ν ν))
      (lsum K (fun r => K.mul (K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a0 r) (a0 r))) l)) Q)
    (hP : Le K O.toCone (K.add (K.mul (K.add K.one K.one) (K.mul (S1w K inv kz l) (Zw K kz l b1)))
      (K.mul (K.add K.one K.one) (K.mul (S0w K inv kz l) (Aw K kz l b1)))) P0)
    (hBb : Le K O.toCone (Bw K kz l a0) E) (hS1 : Le K O.toCone (S1w K inv kz l) s1) (hS0 : Le K O.toCone (S0w K inv kz l) s0) :
    Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (sub3 K (N0 r) (N1 r)) (sub3 K (N0 r) (N1 r)))) l)
      (K.mul k (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (K.add (K.mul (K.add K.one K.one) G3) (K.mul (K.add K.one K.one) Q)) P0)))
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul E
          (K.add (K.mul (K.add K.one K.one) (K.mul s1 (K.add (K.mul (K.add K.one K.one) G1) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) B3)))))
            (K.mul (K.add K.one K.one) (K.mul s0 (K.add (K.mul (K.add K.one K.one) G2) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) B4))))))))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have fdw := force_diffW K O inv mul_inv h10 l kz hd h1 ι b1 a0
  -- the three TimeLipW bounds for d = b₁ − a₀
  have tB := time_lipW K O.toCone l k ν hk hν (wt K kz) (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) hw
    (fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)) b1 a0 N0 s2
  have tZ := time_lipW K O.toCone l k ν hk hν (wt K kz) (wt K kz) hw hw b1 a0 N0 s2
  have tA := time_lipW K O.toCone l k ν hk hν (wt K kz) (fun r => K.mul (wt K kz r) (wt K kz r)) hw (fun r => O.nn_sq _) b1 a0 N0 s2
  have nB5 : O.nn (lsum K (fun r => K.mul (K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (K.mul (wt K kz r) (wt K kz r))) (dot3 K (a0 r) (a0 r))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw r)) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  have nZN : O.nn (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N0 r) (N0 r))) l) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have nAN : O.nn (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (N0 r) (N0 r))) l) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have nBN : O.nn (lsum K (fun r => K.mul (K.mul (K.mul (wt K kz r) (wt K kz r)) (wt K kz r)) (dot3 K (N0 r) (N0 r))) l) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw r)) (dot3_nn K O.toCone _)) l
  -- B(d) ≤ k(2G₃ + 2Q)
  have hBd : Le K O.toCone (Bw K kz l (dF K b1 a0)) (K.mul k (K.add (K.mul (K.add K.one K.one) G3) (K.mul (K.add K.one K.one) Q))) :=
    le_trans' K O.toCone _ _ _ tB (lip_kQ' K O k ν _ G3 _ Q hk hG3 hQ)
  -- Z(d) ≤ k(2G₁ + 2ν²B₃),  A(d) ≤ k(2G₂ + 2ν²B₄)
  have hZd : Le K O.toCone (Zw K kz l (dF K b1 a0)) (K.mul k (K.add (K.mul (K.add K.one K.one) G1) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) B3)))) := by
    have m := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_sq k)) hG1)
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq k) (O.nn_sq ν))) hB3)
    exact le_trans' K O.toCone _ _ _ tZ (le_trans' K O.toCone _ _ _ m (lip_k K O k ν G1 B3 hk hk1 nG1 nB3))
  have hAd : Le K O.toCone (Aw K kz l (dF K b1 a0)) (K.mul k (K.add (K.mul (K.add K.one K.one) G2) (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) B4)))) := by
    have m := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_sq k)) hG2)
      (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq k) (O.nn_sq ν))) hB4)
    exact le_trans' K O.toCone _ _ _ tA (le_trans' K O.toCone _ _ _ m (lip_k K O k ν G2 B4 hk hk1 nG2 nB4))
  have nBd : O.nn (Bw K kz l (dF K b1 a0)) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw r)) (dot3_nn K O.toCone _)) l
  have nBb : O.nn (Bw K kz l a0) := lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw r)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (S1w K inv kz l) := lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (hw p)) l
  have nS0 : O.nn (S0w K inv kz l) := lsum_nn K O.toCone _ (fun p => O.nn_sq _) l
  have fk := fd_k K O k ι _ _ _ _ _ _ _ _ _ _ _ P0 E s1 s0 hk nBd nBb nS1 nS0 nP0
    (O.nn_add _ _ (O.nn_mul _ _ two nG1) (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nB3)))
    (O.nn_add _ _ (O.nn_mul _ _ two nG2) (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nB4))) ns1 ns0
    fdw hBd hZd hAd hP hBb hS1 hS0
  exact le_trans' K O.toCone _ _ _ hproj fk

end Gen

end FDk

#print axioms FDk.lip_kQ
#print axioms FDk.fd_scheme
#print axioms FDk.lip_kQ'
#print axioms FDk.fd_scheme'
