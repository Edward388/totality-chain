/-
  ym/Cluster — T27, cycle 89: **exponential clustering for ℤ₂ at strong coupling** (mass gap in the correlation sense).
    conn_tail     Σ_{C connected from p} [|C| ≥ m] t^|C| ≤ 2^(D|supp p|+1)·2 s^m      (s = 2^(Dw) t, 2s ≤ 1)
    cluster       if every C connected from p reaching q has |C| ≥ m:
                    G_{p+q} Z ≤ G_p G_q + Z² · 2^(D|supp p|+1)·2 s^m,
                  i.e. 0 ≤ ⟨U_pU_q⟩ − ⟨U_p⟩⟨U_q⟩ ≤ 2^(D|supp p|+2) (2^(Dw) t)^m
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.CorrBound

namespace Cluster

open YMChain LinkIntegral GKS StrongZ2 S2cMask S2cComp S2cFinal AnimalSum AnimalArea AnimalDeg AnimalSupp AreaGeo AreaExp CorrBound

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **Σ over connected C from p of [|C| ≥ m] t^|C| ≤ 2^(D|supp p|+1) (s^m + s^m).** -/
theorem conn_tail (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (P : List (List Nat)) (p : List Nat) (D w m : Nat)
    (hD : allLe (degV P) D) (hw : allQ P w)
    (hs : O.le (K.add (K.mul (nsm K (2 ^ (D * w)) K.one) t) (K.mul (nsm K (2 ^ (D * w)) K.one) t)) K.one) :
    O.le (sumK K (fun C => gA K m t (cnt C)) (filt (conn P p) (masks P.length)))
      (K.mul (nsm K (2 ^ (D * nz p + 1)) K.one)
        (K.add (pwR K (K.mul (nsm K (2 ^ (D * w)) K.one) t) m) (pwR K (K.mul (nsm K (2 ^ (D * w)) K.one) t) m))) := by
  have a1 := animal_sum_g K O h1 m t ht P p D w hD hw
  have e2 : sumK K (fun y => gA K m t y.1) (codeSet P p D w) =
      sumK K (fun A => nsm K (upTo (D * (nz p + w * A))).length (gA K m t A)) (rangeL P.length) :=
    sum_bindL K (gA K m t) (fun A => D * (nz p + w * A)) _
  have a3 := sum_mono K O (fun A => nsm K (upTo (D * (nz p + w * A))).length (gA K m t A))
    (fun A => nsm K (2 ^ (D * (nz p + w * A) + 1)) (gA K m t A)) (rangeL P.length)
    (fun A _ => nsm_mono K O _ (gA_nn K O h1 m t ht A) _ _ (upTo_le _))
  have e4 : sumK K (fun A => nsm K (2 ^ (D * (nz p + w * A) + 1)) (gA K m t A)) (rangeL P.length) =
      K.mul (nsm K (2 ^ (D * nz p + 1)) K.one) (sumK K (gA K m (K.mul (nsm K (2 ^ (D * w)) K.one) t)) (rangeL P.length)) := by
    rw [mul_sumK]
    exact sumK_ext_mem K _ _ _ (fun A _ => term_eq K t D (nz p) w m A)
  have s0 : O.le K.zero (K.mul (nsm K (2 ^ (D * w)) K.one) t) := O.mul_nonneg _ _ (nsm_nn K O h1 _) ht
  have g := geo_tail K O h1 _ s0 hs P.length m
  have g2 := O.mul_le_mul_right _ _ _ g (nsm_nn K O h1 (2 ^ (D * nz p + 1)))
  rw [K.mul_comm (sumK K _ _), K.mul_comm (K.add _ _)] at g2
  rw [e2] at a1
  rw [e4] at a3
  exact O.le_trans _ _ _ a1 (O.le_trans _ _ _ a3 g2)

/-- **Exponential clustering (ℤ₂, strong coupling).** -/
theorem cluster (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (L : Nat)
    (p q : List Nat) (hq : q.length = L) (P : List (List Nat)) (hP : ∀ r, memL r P → r.length = L) (D w m : Nat)
    (hD : allLe (degV P) D) (hw : allQ P w)
    (hs : O.le (K.add (K.mul (nsm K (2 ^ (D * w)) K.one) t) (K.mul (nsm K (2 ^ (D * w)) K.one) t)) K.one)
    (hdist : ∀ C, memL C (filt (conn P p) (masks P.length)) → missC P p q C = false → m ≤ cnt C) :
    O.le (K.mul (G K t (zadd p q) P) (G K t (zl L) P))
      (K.add (K.mul (G K t p P) (G K t q P)) (K.mul (K.mul (G K t (zl L) P) (G K t (zl L) P))
        (K.mul (nsm K (2 ^ (D * nz p + 1)) K.one)
          (K.add (pwR K (K.mul (nsm K (2 ^ (D * w)) K.one) t) m) (pwR K (K.mul (nsm K (2 ^ (D * w)) K.one) t) m))))) := by
  refine O.le_trans _ _ _ (corr_bound K O h1 h10 t ht0 ht1 L p q hq P hP) (O.add_le_add _ _ _ _ (O.le_refl _) ?_)
  have zz : O.le K.zero (K.mul (G K t (zl L) P) (G K t (zl L) P)) :=
    O.mul_nonneg _ _ (G_nn K O h1 t ht0 P (zl L)) (G_nn K O h1 t ht0 P (zl L))
  rw [K.mul_comm (K.mul (G K t (zl L) P) (G K t (zl L) P)), K.mul_comm (K.mul (G K t (zl L) P) (G K t (zl L) P))]
  refine O.mul_le_mul_right _ _ _ ?_ zz
  refine O.le_trans _ _ _ (sum_mono K O _ (fun C => gA K m t (cnt C)) _ ?_) (conn_tail K O h1 t ht0 P p D w m hD hw hs)
  intro C hC
  show O.le _ (if m ≤ cnt C then pwR K t (cnt C) else K.zero)
  cases hm : missC P p q C
  · show O.le (if false = true then K.zero else pwR K t (cnt C)) _
    rw [FiniteRecChain.ite_pos' _ _ (hdist C hC hm)]
    exact O.le_refl _
  · show O.le K.zero _
    exact gA_nn K O h1 m t ht0 (cnt C)

end Main

end Cluster

#print axioms Cluster.conn_tail
#print axioms Cluster.cluster
