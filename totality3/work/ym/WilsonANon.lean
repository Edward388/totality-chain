/-
  ym/WilsonANon — T45, G70 piece: the truncated SU(2) Wilson weight has a_n = c_n/(n+1) nonincreasing for
  0 ≤ t ≤ 2 (β = 2t ≤ 4) and every truncation Kk:  (n+1) c_{n+1} ≤ (n+2) c_n.
  Termwise: α(m+1,k)·(m+k+2) = α(m,k) and t ≤ 2 ≤ m+k+2. Lean 4 core only, no axioms.
-/
import ym.WilsonTuranF
import ym.FlowStep

namespace WilsonANon

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem alpha_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m k : Nat) :
    K.mul (WilsonTuranF.α K O F (m + 1) k) (cN K (m + k + 2)) = WilsonTuranF.α K O F m k := by
  unfold WilsonTuranF.α
  have hD := WilsonTuranF.fpos K O h1 h10 k (m + k + 1)
  have hc := pos_of_ge_one K O h1 h10 (m + k + 2) (Nat.le_add_left 1 (m + k + 1))
  have e : cN K (fact k * fact (m + 1 + k + 1)) = K.mul (cN K (fact k * fact (m + k + 1))) (cN K (m + k + 2)) := by
    rw [show m + 1 + k + 1 = (m + k + 1) + 1 by lib_nat]
    show cN K (fact k * (fact (m + k + 1) * (m + k + 1 + 1))) = _
    rw [show fact k * (fact (m + k + 1) * (m + k + 1 + 1)) = fact k * fact (m + k + 1) * (m + k + 2) by lib_nat, cN_mul]
  rw [e]
  have hDc : K.mul (cN K (fact k * fact (m + k + 1))) (cN K (m + k + 2)) ≠ K.zero :=
    FlowStep.mul_ne K O F h10 _ _ hD.2 hc.2
  generalize cN K (fact k * fact (m + k + 1)) = D at hD hDc ⊢
  generalize cN K (m + k + 2) = c at hc hDc ⊢
  have i1 := F.mul_inv _ hDc
  have i2 := F.mul_inv _ hD.2
  have s : K.mul (F.inv (K.mul D c)) c
      = K.mul (K.mul (F.inv (K.mul D c)) c) (K.mul D (F.inv D)) := by rw [i2]; lib_ring
  rw [s, show K.mul (K.mul (F.inv (K.mul D c)) c) (K.mul D (F.inv D))
      = K.mul (K.mul (K.mul D c) (F.inv (K.mul D c))) (F.inv D) by lib_ring, i1]
  lib_ring

/-- A_{m+1} ≤ A_m for 0 ≤ t ≤ 2 -/
theorem A_anti (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 2))
    (m Kk : Nat) : O.le (WilsonTuranF.A K O F t (m + 1) Kk) (WilsonTuranF.A K O F t m Kk) := by
  unfold WilsonTuranF.A
  rw [WilsonTuranF.ev_pL, WilsonTuranF.ev_pL]
  have tt0 : O.le K.zero (K.mul t t) := O.mul_nonneg _ _ ht0 ht0
  have hs := SecondRingC1.sumN_mono K O
    (fun k => K.mul t (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k)))
    (fun k => K.mul (WilsonTuranF.α K O F m k) (pwR K (K.mul t t) k)) (fun k => by
      have hc := pos_of_ge_one K O h1 h10 (m + k + 2) (Nat.le_add_left 1 (m + k + 1))
      have a0 : O.le K.zero (WilsonTuranF.α K O F (m + 1) k) := by
        unfold WilsonTuranF.α
        have hD := WilsonTuranF.fpos K O h1 h10 k (m + 1 + k + 1)
        exact F.inv_pos _ hD.1 hD.2
      have t2 : O.le t (cN K (m + k + 2)) := O.le_trans _ _ _ ht (cN_mono K O h1 2 (m + k + 2) (Nat.le_add_left 2 (m + k)))
      have w := O.mul_le_mul_right _ _ (K.mul (WilsonTuranF.α K O F (m + 1) k) (pwR K (K.mul t t) k)) t2
        (O.mul_nonneg _ _ a0 (AreaLower.pw_nn K O _ tt0 h1 k))
      refine O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)
      rw [← alpha_step K O F h1 h10 m k]
      lib_ring) Kk
  have tm := AreaLower.pw_nn K O t ht0 h1 m
  have w := O.mul_le_mul_right _ _ (pwR K t m) hs tm
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
  · show K.mul (K.mul (pwR K t m) t) _ = _
    rw [sumN_mul]
    lib_ring
  · lib_ring

/-- **the truncated Wilson weight has a_n nonincreasing for β ≤ 4**: (n+1) c_{n+1} ≤ (n+2) c_n -/
theorem wilson_anoninc (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht : O.le t (cN K 2)) (Kk n : Nat) :
    O.le (K.mul (cS K O F t (n + 1) Kk) (cN K (n + 1))) (K.mul (cS K O F t n Kk) (cN K (n + 2))) := by
  rw [WilsonTuranF.cS_eq K O F h1 h10 t (n + 1) Kk, WilsonTuranF.cS_eq K O F h1 h10 t n Kk]
  have a := A_anti K O F h1 h10 t ht0 ht n Kk
  have c := O.mul_nonneg _ _ (cN_nn K O h1 (n + 1)) (cN_nn K O h1 (n + 2))
  have w := O.mul_le_mul_right _ _ _ a c
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
  · show K.mul (K.mul (cN K (n + 2)) (WilsonTuranF.A K O F t (n + 1) Kk)) (cN K (n + 1)) = _
    lib_ring
  · lib_ring

end WilsonANon

#print axioms WilsonANon.alpha_step
#print axioms WilsonANon.A_anti
#print axioms WilsonANon.wilson_anoninc
