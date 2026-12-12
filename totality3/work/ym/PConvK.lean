/-
  ym/PConvK — T45, G56e-4b5 [T1] route (P): the convexity / decrease conditions at e = m + k for all k, from three
  k-free quantities (S = σ + 1 ≥ 1, p_e = e(2S + e) = GConv.pe):
      qk   Q_{m+k}(ζ) = p_{m+k} − 2p_{m+k+1}ζ + q₂p_{m+k+2}ζ² ≥ 0   if  L, M, 2M + N ≥ 0, where
           L = 1 − 2ζ + q₂ζ²,  M = m − 2(m+1)ζ + q₂ζ²(m+2),  N = m² − 2(m+1)²ζ + q₂ζ²(m+2)²
      dk   D_{m+k}(ζ) = p_{m+k} − p_{m+k+1}ζ ≥ 0                     if  1 − ζ, m − (m+1)ζ, 2(m − (m+1)ζ) + m² − (m+1)²ζ ≥ 0
  (exact identities X = σ(2M + 2kL) + (2M + N) + k(2L + 2M) + k²L).  Lean 4 core only, no axioms.
-/
import ym.GConv

namespace PConvK

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def Lq (ζ q2 : R) : R := K.add (K.add K.one (K.neg (K.add ζ ζ))) (K.mul q2 (K.mul ζ ζ))

def Mq (m : Nat) (ζ q2 : R) : R :=
  K.add (K.add (cN K m) (K.neg (K.mul (K.add (cN K (m + 1)) (cN K (m + 1))) ζ))) (K.mul (K.mul q2 (K.mul ζ ζ)) (cN K (m + 1 + 1)))

def Nq (m : Nat) (ζ q2 : R) : R :=
  K.add (K.add (K.mul (cN K m) (cN K m))
      (K.neg (K.mul (K.add (K.mul (cN K (m + 1)) (cN K (m + 1))) (K.mul (cN K (m + 1)) (cN K (m + 1)))) ζ)))
    (K.mul (K.mul q2 (K.mul ζ ζ)) (K.mul (cN K (m + 1 + 1)) (cN K (m + 1 + 1))))

def Ld (ζ : R) : R := K.add K.one (K.neg ζ)

def Md (m : Nat) (ζ : R) : R := K.add (cN K m) (K.neg (K.mul (cN K (m + 1)) ζ))

def Nd (m : Nat) (ζ : R) : R := K.add (K.mul (cN K m) (cN K m)) (K.neg (K.mul (K.mul (cN K (m + 1)) (cN K (m + 1))) ζ))

/-- 0 ≤ s(2M + 2kL) + (2M + N) + k(2L + 2M) + k²L from L, M, 2M + N ≥ 0 -/
theorem comb_nn (s k L M N : R) (hs : O.le K.zero s) (hk : O.le K.zero k) (hL : O.le K.zero L) (hM : O.le K.zero M)
    (hN : O.le K.zero (K.add (K.add M M) N)) :
    O.le K.zero (K.add (K.add (K.add (K.mul s (K.add (K.add M M) (K.mul (K.add k k) L))) (K.add (K.add M M) N))
      (K.mul k (K.add (K.add L L) (K.add M M)))) (K.mul (K.mul k k) L)) := by
  have h2M := HeatGoodL.add_nn K O _ _ hM hM
  have h2L := HeatGoodL.add_nn K O _ _ hL hL
  exact HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ hs (HeatGoodL.add_nn K O _ _ h2M (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ hk hk) hL))) hN)
    (O.mul_nonneg _ _ hk (HeatGoodL.add_nn K O _ _ h2L h2M))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hk hk) hL)

theorem qk (h1 : O.le K.zero K.one) (σ m k : Nat) (ζ q2 : R) (hL : O.le K.zero (Lq K ζ q2))
    (hM : O.le K.zero (Mq K m ζ q2)) (hN : O.le K.zero (K.add (K.add (Mq K m ζ q2) (Mq K m ζ q2)) (Nq K m ζ q2))) :
    O.le K.zero (K.add (K.add (GConv.pe K σ (m + k)) (K.neg (K.mul (K.add (GConv.pe K σ (m + k + 1)) (GConv.pe K σ (m + k + 1))) ζ)))
      (K.mul (K.mul q2 (GConv.pe K σ (m + k + 1 + 1))) (K.mul ζ ζ))) := by
  have hR := comb_nn K O (cN K σ) (cN K k) _ _ _ (BDom.cnn K O h1 σ) (BDom.cnn K O h1 k) hL hM hN
  refine O.le_trans _ _ _ hR (N0Close.le_eq K O _ _ ?_)
  unfold GConv.pe Lq Mq Nq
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

theorem dk (h1 : O.le K.zero K.one) (σ m k : Nat) (ζ : R) (hL : O.le K.zero (Ld K ζ))
    (hM : O.le K.zero (Md K m ζ)) (hN : O.le K.zero (K.add (K.add (Md K m ζ) (Md K m ζ)) (Nd K m ζ))) :
    O.le K.zero (K.add (GConv.pe K σ (m + k)) (K.neg (K.mul (GConv.pe K σ (m + k + 1)) ζ))) := by
  have hR := comb_nn K O (cN K σ) (cN K k) _ _ _ (BDom.cnn K O h1 σ) (BDom.cnn K O h1 k) hL hM hN
  refine O.le_trans _ _ _ hR (N0Close.le_eq K O _ _ ?_)
  unfold GConv.pe Ld Md Nd
  rw [show cN K (m + k + 1) = K.add K.one (cN K (m + k)) from rfl, cN_add K m k,
    show cN K (m + 1) = K.add K.one (cN K m) from rfl,
    show cN K (σ + 1) = K.add K.one (cN K σ) from rfl]
  generalize cN K m = a
  generalize cN K k = b
  generalize cN K σ = s
  unfold SU2Char.cN
  ring_z

end PConvK

#print axioms PConvK.comb_nn
#print axioms PConvK.qk
#print axioms PConvK.dk
