/-
  ym/PConvS — T45, G56e-4b5 [T1] (R2a-6): the PConvK conditions with the σ-term absorbing 2M + N.
  From X = σ(2M + 2kL) + (2M + N) + k(2L + 2M) + k²L it suffices that L, M ≥ 0 and σ·2M + (2M + N) ≥ 0:
      comb_s   0 ≤ s(2M + 2kL) + (2M + N) + k(2L + 2M) + k²L   from L, M, s·2M + (2M + N) ≥ 0
      qks      Q_{m+k}(ζ) ≥ 0   (as PConvK.qk)
      dks      D_{m+k}(ζ) ≥ 0   (as PConvK.dk)
  Lean 4 core only, no axioms.
-/
import ym.PConvK

namespace PConvS

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem comb_s (s k L M N : R) (hs : O.le K.zero s) (hk : O.le K.zero k) (hL : O.le K.zero L) (hM : O.le K.zero M)
    (hS : O.le K.zero (K.add (K.mul s (K.add M M)) (K.add (K.add M M) N))) :
    O.le K.zero (K.add (K.add (K.add (K.mul s (K.add (K.add M M) (K.mul (K.add k k) L))) (K.add (K.add M M) N))
      (K.mul k (K.add (K.add L L) (K.add M M)))) (K.mul (K.mul k k) L)) := by
  have h2M := HeatGoodL.add_nn K O _ _ hM hM
  have h2L := HeatGoodL.add_nn K O _ _ hL hL
  have t := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ hS
    (O.mul_nonneg _ _ hs (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ hk hk) hL)))
    (O.mul_nonneg _ _ hk (HeatGoodL.add_nn K O _ _ h2L h2M))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hk hk) hL)
  exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring))

theorem qks (h1 : O.le K.zero K.one) (σ m k : Nat) (ζ q2 : R) (hL : O.le K.zero (PConvK.Lq K ζ q2))
    (hM : O.le K.zero (PConvK.Mq K m ζ q2))
    (hS : O.le K.zero (K.add (K.mul (cN K σ) (K.add (PConvK.Mq K m ζ q2) (PConvK.Mq K m ζ q2)))
      (K.add (K.add (PConvK.Mq K m ζ q2) (PConvK.Mq K m ζ q2)) (PConvK.Nq K m ζ q2)))) :
    O.le K.zero (K.add (K.add (GConv.pe K σ (m + k)) (K.neg (K.mul (K.add (GConv.pe K σ (m + k + 1)) (GConv.pe K σ (m + k + 1))) ζ)))
      (K.mul (K.mul q2 (GConv.pe K σ (m + k + 1 + 1))) (K.mul ζ ζ))) := by
  have hR := comb_s K O (cN K σ) (cN K k) _ _ _ (BDom.cnn K O h1 σ) (BDom.cnn K O h1 k) hL hM hS
  refine O.le_trans _ _ _ hR (N0Close.le_eq K O _ _ ?_)
  unfold GConv.pe PConvK.Lq PConvK.Mq PConvK.Nq
  rw [show cN K (m + k + 1 + 1) = K.add K.one (K.add K.one (cN K (m + k))) from rfl,
    show cN K (m + k + 1) = K.add K.one (cN K (m + k)) from rfl, cN_add K m k,
    show cN K (m + 1 + 1) = K.add K.one (K.add K.one (cN K m)) from rfl,
    show cN K (m + 1) = K.add K.one (cN K m) from rfl,
    show cN K (σ + 1) = K.add K.one (cN K σ) from rfl]
  generalize cN K m = a
  generalize cN K k = b
  generalize cN K σ = s
  unfold SU2Char.cN
  ring_z

theorem dks (h1 : O.le K.zero K.one) (σ m k : Nat) (ζ : R) (hL : O.le K.zero (PConvK.Ld K ζ))
    (hM : O.le K.zero (PConvK.Md K m ζ))
    (hS : O.le K.zero (K.add (K.mul (cN K σ) (K.add (PConvK.Md K m ζ) (PConvK.Md K m ζ)))
      (K.add (K.add (PConvK.Md K m ζ) (PConvK.Md K m ζ)) (PConvK.Nd K m ζ)))) :
    O.le K.zero (K.add (GConv.pe K σ (m + k)) (K.neg (K.mul (GConv.pe K σ (m + k + 1)) ζ))) := by
  have hR := comb_s K O (cN K σ) (cN K k) _ _ _ (BDom.cnn K O h1 σ) (BDom.cnn K O h1 k) hL hM hS
  refine O.le_trans _ _ _ hR (N0Close.le_eq K O _ _ ?_)
  unfold GConv.pe PConvK.Ld PConvK.Md PConvK.Nd
  rw [show cN K (m + k + 1) = K.add K.one (cN K (m + k)) from rfl, cN_add K m k,
    show cN K (m + 1) = K.add K.one (cN K m) from rfl,
    show cN K (σ + 1) = K.add K.one (cN K σ) from rfl]
  generalize cN K m = a
  generalize cN K k = b
  generalize cN K σ = s
  unfold SU2Char.cN
  ring_z

end PConvS

#print axioms PConvS.comb_s
#print axioms PConvS.qks
#print axioms PConvS.dks
