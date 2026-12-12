/-
  ym/ReduceCBM — T45, G69: (A) at every index follows from the single inequality CB-M.
  With M_N(X) = Σ_i x_{i+P} x_{i+P+e} (N = 2P + e, e ≤ 1; the middle products of the tails):
    (i)  c_N ≤ (N+1) M_N           (TailSq.cgc_cons + MidSq.mid, induction over the tails),
    (ii) if c_N² − c_{N−1}c_{N+1} ≥ M_N² (CB-M), then with w = N + 1,
         (w² − 1)c_N² − w² c_{N−1}c_{N+1} = w²(c_N² − c_{N−1}c_{N+1} − M_N²) + (w²M_N² − c_N²) ≥ 0,
  which is (A) at n = N − 1. Lean 4 core only, no axioms.
-/
import ym.MidSq
import ym.TopLC
import ym.HeatL1All

namespace ReduceCBM

open YMChain SU2Haar SU2Char Fusion MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the sum of the middle products of the tails -/
def Mt (P e : Nat) : List R → R
  | [] => K.zero
  | x0 :: Y => K.add (Mt P e Y) (K.mul (co K (x0 :: Y) P) (co K (x0 :: Y) (P + e)))

theorem Mt_nn (P e : Nat) : ∀ (X : List R), L1Full.Good K O X → O.le K.zero (Mt K P e X)
  | [], _ => O.le_refl _
  | x0 :: Y, hg => TopLC.add_nn K O _ _ (Mt_nn P e Y (AInd.good_tail K O x0 Y hg)) (O.mul_nonneg _ _ (hg.1 _) (hg.1 _))

/-- **c_N ≤ (N+1) M_N** for v-good lists -/
theorem cgc_le (P e : Nat) (he : e ≤ 1) : ∀ (X : List R), L1Full.Good K O X →
    O.le (cgc K X X (P + P + e)) (K.mul (LibRing.castN K (P + P + e + 1)) (Mt K P e X))
  | [], _ => by
    show O.le K.zero (K.mul _ K.zero)
    rw [show K.mul (LibRing.castN K (P + P + e + 1)) K.zero = K.zero by lib_ring]; exact O.le_refl _
  | x0 :: Y, hg => by
    rw [TailSq.cgc_cons K x0 Y (P + P + e)]
    have ih := cgc_le P e he Y (AInd.good_tail K O x0 Y hg)
    have m := MidSq.mid K O e he P (x0 :: Y) hg
    have s := O.add_le_add _ _ _ _ ih m
    refine O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_)
    show _ = K.mul (LibRing.castN K (P + P + e + 1)) (K.add (Mt K P e Y) (K.mul (co K (x0 :: Y) P) (co K (x0 :: Y) (P + e))))
    lib_ring

/-- **(A) at n from CB-M at N = n + 1 = 2P + e** -/
theorem a_of_cbm (X : List R) (hg : L1Full.Good K O X) (n P e : Nat) (he : e ≤ 1) (hN : n + 1 = P + P + e)
    (hcb : O.le (K.mul (Mt K P e X) (Mt K P e X))
      (LibRing.sub K (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))) :
    O.le (K.mul (LibRing.castN K ((n + 2) * (n + 2))) (K.mul (cgc K X X n) (cgc K X X (n + 2))))
      (K.mul (LibRing.castN K ((n + 1) * (n + 3))) (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1)))) := by
  have h1 := TopLC.one_nn K O (O.le_total K.zero K.one)
  have hX := hg
  have hc : ∀ s, O.le K.zero (cgc K X X s) := by
    cases X with
    | nil => intro s; exact O.le_refl _
    | cons x Y => exact fun s => HeatL1All.cgc_nn K O (x :: Y) (x :: Y) Y.length rfl hX.1 hX.1 s
  -- a ≤ w M with w = castN (n + 2)
  have hle : O.le (cgc K X X (n + 1)) (K.mul (LibRing.castN K (n + 2)) (Mt K P e X)) := by
    have g := cgc_le K O P e he X hg
    rw [← hN] at g
    exact g
  have hM := Mt_nn K O P e X hg
  have hw : O.le K.zero (LibRing.castN K (n + 2)) := SU2CharExp.cN_nn K O h1 _
  -- a·a ≤ (wM)·(wM)
  have sq1 := O.mul_le_mul_right _ _ (cgc K X X (n + 1)) hle (hc (n + 1))
  have sq2 := O.mul_le_mul_right _ _ (K.mul (LibRing.castN K (n + 2)) (Mt K P e X)) hle (O.mul_nonneg _ _ hw hM)
  have hsq : O.le (K.mul (cgc K X X (n + 1)) (cgc K X X (n + 1)))
      (K.mul (K.mul (LibRing.castN K (n + 2)) (Mt K P e X)) (K.mul (LibRing.castN K (n + 2)) (Mt K P e X))) := by
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ sq1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
      (O.le_trans _ _ _ sq2 (TripleE.le_of_eq' K O _ _ ?_))))
    · lib_ring
    · lib_ring
    · lib_ring
  have d1 := HeatV.sub_nn K O _ _ hcb
  have d2 := HeatV.sub_nn K O _ _ hsq
  have hww : O.le K.zero (K.mul (LibRing.castN K (n + 2)) (LibRing.castN K (n + 2))) := O.mul_nonneg _ _ hw hw
  have nat1 : (n + 1) * (n + 3) + 1 = (n + 2) * (n + 2) := by lib_nat
  have hW : K.add (LibRing.castN K ((n + 1) * (n + 3))) (LibRing.castN K 1)
      = K.mul (LibRing.castN K (n + 2)) (LibRing.castN K (n + 2)) := by
    rw [← RingZ.castN_add K ((n + 1) * (n + 3)) 1, nat1, RingZ.castN_mul K (n + 2) (n + 2)]
  have hW2 : LibRing.castN K ((n + 2) * (n + 2)) = K.mul (LibRing.castN K (n + 2)) (LibRing.castN K (n + 2)) :=
    RingZ.castN_mul K (n + 2) (n + 2)
  have hW1 : LibRing.castN K ((n + 1) * (n + 3))
      = LibRing.sub K (K.mul (LibRing.castN K (n + 2)) (LibRing.castN K (n + 2))) K.one := by
    rw [← hW]; show _ = LibRing.sub K (K.add _ (K.add K.one K.zero)) K.one; lib_ring
  rw [hW2, hW1]
  apply TopLC.le_of_sub_nn K O
  have t := TopLC.add_nn K O _ _ (O.mul_nonneg _ _ hww d1) d2
  refine O.le_trans _ _ _ t (TripleE.le_of_eq' K O _ _ ?_)
  lib_ring

end ReduceCBM

#print axioms ReduceCBM.Mt_nn
#print axioms ReduceCBM.cgc_le
#print axioms ReduceCBM.a_of_cbm
