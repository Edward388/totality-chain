/-
  ym/WilsonANonT — T45, G76f: the truncated Wilson weight has a_n = c_n/(n+1) nonincreasing, A_{n+1} ≤ A_n,
  for every t ≥ 0 with 2t ≤ Kk + 1 (truncation Kk + 1 terms ... k < Kk + 1), every n.
  With P_k = α(m,k)y^k (y = t²) and N_k = t·α(m+1,k)y^k = P_k·t/(m+k+2):
    2N_k ≤ P_k + P_{k+1}   (AM-GM 2t(k+1) ≤ (k+1)² + t², and α(m,k+1)(k+1) = α(m+1,k)),
    2N_K ≤ P_K             (last index K = Kk, from 2t ≤ K + 1 ≤ m + K + 2),
  and the telescoping invariant 2Σ_{k<j}N_k + P_j ≤ 2Σ_{k≤j}P_k gives Σ N ≤ Σ P. Lean 4 core only, no axioms.
-/
import ym.WilsonANon
import ym.CBLib
import ym.GridQ
import ym.TopLC

namespace WilsonANonT

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- α(m, k+1)·(k+1) = α(m+1, k) -/
theorem alpha_succ (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m k : Nat) :
    K.mul (WilsonTuranF.α K O F m (k + 1)) (cN K (k + 1)) = WilsonTuranF.α K O F (m + 1) k := by
  unfold WilsonTuranF.α
  have hD := WilsonTuranF.fpos K O h1 h10 k (m + 1 + k + 1)
  have hc := pos_of_ge_one K O h1 h10 (k + 1) (Nat.le_add_left 1 k)
  have e : cN K (fact (k + 1) * fact (m + (k + 1) + 1)) = K.mul (cN K (fact k * fact (m + 1 + k + 1))) (cN K (k + 1)) := by
    rw [show m + (k + 1) + 1 = m + 1 + k + 1 by lib_nat, ← cN_mul K]
    show cN K (fact k * (k + 1) * fact (m + 1 + k + 1)) = _
    rw [show fact k * (k + 1) * fact (m + 1 + k + 1) = fact k * fact (m + 1 + k + 1) * (k + 1) by lib_nat]
  rw [e]
  have hDc : K.mul (cN K (fact k * fact (m + 1 + k + 1))) (cN K (k + 1)) ≠ K.zero :=
    FlowStep.mul_ne K O F h10 _ _ hD.2 hc.2
  generalize cN K (fact k * fact (m + 1 + k + 1)) = D at hD hDc ⊢
  generalize cN K (k + 1) = c at hc hDc ⊢
  have i1 := F.mul_inv _ hDc
  have i2 := F.mul_inv _ hD.2
  have s : K.mul (F.inv (K.mul D c)) c
      = K.mul (K.mul (F.inv (K.mul D c)) c) (K.mul D (F.inv D)) := by rw [i2]; lib_ring
  rw [s, show K.mul (K.mul (F.inv (K.mul D c)) c) (K.mul D (F.inv D))
      = K.mul (K.mul (K.mul D c) (F.inv (K.mul D c))) (F.inv D) by lib_ring, i1]
  lib_ring

/-- AM-GM: 2t·c ≤ c² + t² -/
theorem amgm (t c : R) : O.le (K.mul (K.add t t) c) (K.add (K.mul c c) (K.mul t t)) := by
  have s := CBLib.sq_nn K O (K.add t (K.neg c))
  have a := O.add_le_add _ _ _ _ s (O.le_refl (K.mul (K.add t t) c))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- 2N_k ≤ P_k + P_{k+1} -/
theorem pair (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m k : Nat) :
    O.le (K.add (K.mul t (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k)))
          (K.mul t (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k))))
      (K.add (K.mul (WilsonTuranF.α K O F m k) (pwR K (K.mul t t) k))
        (K.mul (WilsonTuranF.α K O F m (k + 1)) (pwR K (K.mul t t) (k + 1)))) := by
  have hc := pos_of_ge_one K O h1 h10 (k + 1) (Nat.le_add_left 1 k)
  refine GridQ.cancel K O F (cN K (k + 1)) _ _ hc.1 hc.2 ?_
  have a0 : O.le K.zero (WilsonTuranF.α K O F (m + 1) k) := by
    unfold WilsonTuranF.α
    have hD := WilsonTuranF.fpos K O h1 h10 k (m + 1 + k + 1)
    exact F.inv_pos _ hD.1 hD.2
  have aY := O.mul_nonneg _ _ a0 (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ ht0 ht0) h1 k)
  have am := amgm K O t (cN K (k + 1))
  have w := O.mul_le_mul_right _ _ _ am aY
  have cd := cN_mono K O h1 (k + 1) (m + k + 2) (by lib_nat_le)
  have w2 := O.mul_le_mul_right _ _ (K.mul (cN K (k + 1)) (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k))) cd
    (O.mul_nonneg _ _ (cN_nn K O h1 _) aY)
  have st := WilsonANon.alpha_step K O F h1 h10 m k
  have su := alpha_succ K O F h1 h10 m k
  have w3 := O.add_le_add _ _ _ _ w2 (O.le_refl (K.mul (K.mul t t) (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k))))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ w3 (TripleE.le_of_eq' K O _ _ ?_))))
  · lib_ring
  · lib_ring
  · rw [← st, show pwR K (K.mul t t) (k + 1) = K.mul (pwR K (K.mul t t) k) (K.mul t t) from rfl]
    rw [show K.mul (cN K (k + 1)) (K.add (K.mul (K.mul (WilsonTuranF.α K O F (m + 1) k) (cN K (m + k + 2))) (pwR K (K.mul t t) k))
        (K.mul (WilsonTuranF.α K O F m (k + 1)) (K.mul (pwR K (K.mul t t) k) (K.mul t t))))
      = K.add (K.mul (cN K (k + 1)) (K.mul (K.mul (WilsonTuranF.α K O F (m + 1) k) (cN K (m + k + 2))) (pwR K (K.mul t t) k)))
        (K.mul (K.mul (WilsonTuranF.α K O F m (k + 1)) (cN K (k + 1))) (K.mul (pwR K (K.mul t t) k) (K.mul t t))) by lib_ring, su]
    lib_ring

/-- the last index: 2N_k ≤ P_k when 2t ≤ k + 2 -/
theorem last (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m k : Nat)
    (ht : O.le (K.add t t) (cN K (k + 2))) :
    O.le (K.add (K.mul t (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k)))
          (K.mul t (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k))))
      (K.mul (WilsonTuranF.α K O F m k) (pwR K (K.mul t t) k)) := by
  have a0 : O.le K.zero (WilsonTuranF.α K O F (m + 1) k) := by
    unfold WilsonTuranF.α
    have hD := WilsonTuranF.fpos K O h1 h10 k (m + 1 + k + 1)
    exact F.inv_pos _ hD.1 hD.2
  have aY := O.mul_nonneg _ _ a0 (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ ht0 ht0) h1 k)
  have d := O.le_trans _ _ _ ht (cN_mono K O h1 (k + 2) (m + k + 2) (by lib_nat_le))
  have w := O.mul_le_mul_right _ _ _ d aY
  rw [← WilsonANon.alpha_step K O F h1 h10 m k]
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

/-- the telescoping invariant for abstract sequences: 2Σ_{k<j}N_k + P_j ≤ 2Σ_{k<j+1}P_k -/
theorem inv_abs (Nf Pf : Nat → R) (hpair : ∀ k, O.le (K.add (Nf k) (Nf k)) (K.add (Pf k) (Pf (k + 1))))
    (hP0 : O.le K.zero (Pf 0)) : ∀ j,
    O.le (K.add (K.add (sumN K Nf j) (sumN K Nf j)) (Pf j)) (K.add (sumN K Pf (j + 1)) (sumN K Pf (j + 1)))
  | 0 => by
    show O.le (K.add (K.add K.zero K.zero) (Pf 0)) (K.add (K.add K.zero (Pf 0)) (K.add K.zero (Pf 0)))
    have := O.add_le_add _ _ _ _ (O.le_refl (Pf 0)) hP0
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
  | j + 1 => by
    have ih := inv_abs Nf Pf hpair hP0 j
    have a1 := O.add_le_add _ _ _ _ (O.le_refl (K.add (K.add (sumN K Nf j) (sumN K Nf j)) (Pf (j + 1)))) (hpair j)
    have a2 := O.add_le_add _ _ _ _ ih (O.le_refl (K.add (Pf (j + 1)) (Pf (j + 1))))
    show O.le (K.add (K.add (K.add (sumN K Nf j) (Nf j)) (K.add (sumN K Nf j) (Nf j))) (Pf (j + 1)))
      (K.add (K.add (sumN K Pf (j + 1)) (Pf (j + 1))) (K.add (sumN K Pf (j + 1)) (Pf (j + 1))))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a1 (O.le_trans _ _ _
      (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a2 (TripleE.le_of_eq' K O _ _ ?_)))) <;> lib_ring

/-- Σ_{k<K'+1} N ≤ Σ_{k<K'+1} P from the pair bounds and the last bound -/
theorem sum_abs (F' : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Nf Pf : Nat → R) (K' : Nat)
    (hpair : ∀ k, O.le (K.add (Nf k) (Nf k)) (K.add (Pf k) (Pf (k + 1)))) (hP0 : O.le K.zero (Pf 0))
    (hlast : O.le (K.add (Nf K') (Nf K')) (Pf K')) : O.le (sumN K Nf (K' + 1)) (sumN K Pf (K' + 1)) := by
  have iv := inv_abs K O Nf Pf hpair hP0 K'
  have a := O.add_le_add _ _ _ _ (O.le_refl (K.add (sumN K Nf K') (sumN K Nf K'))) hlast
  have two : O.le (K.mul (K.add K.one K.one) (sumN K Nf (K' + 1))) (K.mul (K.add K.one K.one) (sumN K Pf (K' + 1))) := by
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _ iv (TripleE.le_of_eq' K O _ _ ?_)))
    · show K.mul (K.add K.one K.one) (K.add (sumN K Nf K') (Nf K')) = _
      lib_ring
    · lib_ring
  have p2 : O.le K.zero (K.add K.one K.one) := TopLC.add_nn K O _ _ h1 h1
  have n2 : K.add K.one K.one ≠ K.zero := by
    have := (pos_of_ge_one K O h1 h10 2 (Nat.le_succ 1)).2
    rw [show cN K 2 = K.add K.one K.one by unfold cN; lib_ring] at this
    exact this
  exact GridQ.cancel K O F' _ _ _ p2 n2 two

/-- **A_{m+1} ≤ A_m for 0 ≤ t, 2t ≤ Kk + 2, truncation Kk + 1** -/
theorem A_anti_big (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m Kk : Nat)
    (ht : O.le (K.add t t) (cN K (Kk + 2))) :
    O.le (WilsonTuranF.A K O F t (m + 1) (Kk + 1)) (WilsonTuranF.A K O F t m (Kk + 1)) := by
  unfold WilsonTuranF.A
  rw [WilsonTuranF.ev_pL, WilsonTuranF.ev_pL]
  have p0 : O.le K.zero (K.mul (WilsonTuranF.α K O F m 0) (pwR K (K.mul t t) 0)) := by
    unfold WilsonTuranF.α
    have hD := WilsonTuranF.fpos K O h1 h10 0 (m + 0 + 1)
    exact O.mul_nonneg _ _ (F.inv_pos _ hD.1 hD.2) (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ ht0 ht0) h1 0)
  have half := sum_abs K O F h1 h10
    (fun k => K.mul t (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k)))
    (fun k => K.mul (WilsonTuranF.α K O F m k) (pwR K (K.mul t t) k)) Kk
    (fun k => pair K O F h1 h10 t ht0 m k) p0 (last K O F h1 h10 t ht0 m Kk ht)
  have tm := AreaLower.pw_nn K O t ht0 h1 m
  have w := O.mul_le_mul_right _ _ (pwR K t m) half tm
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
  · show K.mul (K.mul (pwR K t m) t) _ = _
    rw [sumN_mul]
    lib_ring
  · lib_ring

/-- **a_n nonincreasing for the truncated Wilson weight, 2t ≤ Kk + 2** -/
theorem wilson_anoninc_big (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (Kk n : Nat) (ht : O.le (K.add t t) (cN K (Kk + 2))) :
    O.le (K.mul (cS K O F t (n + 1) (Kk + 1)) (cN K (n + 1))) (K.mul (cS K O F t n (Kk + 1)) (cN K (n + 2))) := by
  rw [WilsonTuranF.cS_eq K O F h1 h10 t (n + 1) (Kk + 1), WilsonTuranF.cS_eq K O F h1 h10 t n (Kk + 1)]
  have a := A_anti_big K O F h1 h10 t ht0 n Kk ht
  have c := O.mul_nonneg _ _ (cN_nn K O h1 (n + 1)) (cN_nn K O h1 (n + 2))
  have w := O.mul_le_mul_right _ _ _ a c
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
  · show K.mul (K.mul (cN K (n + 2)) (WilsonTuranF.A K O F t (n + 1) (Kk + 1))) (cN K (n + 1)) = _
    lib_ring
  · lib_ring

end WilsonANonT

#print axioms WilsonANonT.alpha_succ
#print axioms WilsonANonT.amgm
#print axioms WilsonANonT.pair
#print axioms WilsonANonT.last
#print axioms WilsonANonT.inv_abs
#print axioms WilsonANonT.sum_abs
#print axioms WilsonANonT.A_anti_big
#print axioms WilsonANonT.wilson_anoninc_big
