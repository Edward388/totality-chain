/-
  ym/RungFull — T45, G78g route (B): the head hypothesis of RungB.rung_B from one kernel check. The reference Mr
  (nonnegative, length M + 2) lies between natural-number heads Hlo ≤ · ≤ Hup on its first M0 + 2 characters, its
  mass error is below e, and the next reference M′ is a nonnegative multiple s of the natural-number list K2 on the
  first N + 1 characters; then rungsLU gives the cross inequalities mk(Mr)_{n+1}·M′_n ≤ mk(Mr)_n·M′_{n+1}, n < N.
  Lean 4 core only, no axioms.
-/
import ym.RungCheck
import ym.RungB

namespace RungFull

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **the head of one rung from one kernel check** -/
theorem hhead_of_cert (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Mr M' : List R) (Hlo Hup K2 : List Nat)
    (M M0 N e : Nat) (s : R) (hs : O.le K.zero s) (hMr : Mr.length = M + 2) (hMn : ∀ k, O.le K.zero (co K Mr k))
    (hlo : Hlo.length = M0 + 2) (hupl : Hup.length = M0 + 2) (hN : M0 + 2 ≤ M + 2)
    (hHn : ∀ k, O.le K.zero (co K (Hlo.map (cN K)) k))
    (hle : ∀ k, O.le (co K (Hlo.map (cN K)) k) (co K (lmap (fun j => co K Mr j) 0 (M0 + 2)) k))
    (hge : ∀ k, O.le (co K (lmap (fun j => co K Mr j) 0 (M0 + 2)) k) (co K (Hup.map (cN K)) k))
    (hW : O.le (K.mul (K.mul (WMass.W K (HeatTrunc.tlL K Mr (M0 + 2) (M + 2)))
            (K.add (WMass.W K Mr) (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2)))))
          (K.add (K.mul (WMass.W K Mr) (WMass.W K Mr))
            (K.mul (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2))) (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2))))))
        (cN K e))
    (hM' : ∀ n, n ≤ N → co K M' n = K.mul s (cN K (HeatLadder.coN K2 n)))
    (hc : RungCheck.rungsLU Hlo Hup K2 M0 M0 e N = true) :
    ∀ n, n < N → O.le (K.mul (co K (FlowStep.mk K O F Mr M) (n + 1)) (co K M' n))
      (K.mul (co K (FlowStep.mk K O F Mr M) n) (co K M' (n + 1))) := fun n hn =>
  RungCheck.cross_scale K O M' n s _ _ _ _ hs (hM' n (Nat.le_of_lt hn)) (hM' (n + 1) hn)
    (RungCheck.heads_cross K O F h1 h10 Mr Hlo Hup K2 M M0 N e hMr hMn hlo hupl hN hHn hle hge hW hc n hn)

/-- **the mass error from head and tail mass bounds**: W(head) ≤ P, W(tail) ≤ τ and τ(P + τ + P)((P + τ)² + P²) ≤ e
  give the hypothesis hW of hhead_of_cert -/
theorem hW_of_bounds (h1 : O.le K.zero K.one) (Mr : List R) (M M0 e : Nat) (hMr : Mr.length = M + 2)
    (hMn : ∀ k, O.le K.zero (co K Mr k)) (P τ : R)
    (hP : O.le (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2))) P)
    (hτ : O.le (WMass.W K (HeatTrunc.tlL K Mr (M0 + 2) (M + 2))) τ)
    (he : O.le (K.mul (K.mul τ (K.add (K.add P τ) P)) (K.add (K.mul (K.add P τ) (K.add P τ)) (K.mul P P))) (cN K e)) :
    O.le (K.mul (K.mul (WMass.W K (HeatTrunc.tlL K Mr (M0 + 2) (M + 2)))
            (K.add (WMass.W K Mr) (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2)))))
          (K.add (K.mul (WMass.W K Mr) (WMass.W K Mr))
            (K.mul (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2))) (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2))))))
        (cN K e) := by
  have t0 := HeadUpper.W_nn K O h1 _ (HeatTrunc.tlL_nn K O Mr hMn (M0 + 2) (M + 2))
  have a0 := HeadUpper.W_nn K O h1 _ (fun k => (HeatTrunc.trL_le K O Mr hMn (M0 + 2) (M + 2) k).1)
  have x0 := HeadUpper.W_nn K O h1 Mr hMn
  have hx : O.le (WMass.W K Mr) (K.add P τ) := by
    rw [RungCheck.W_split K Mr (M0 + 2) (M + 2) hMr]
    exact O.add_le_add _ _ _ _ hP hτ
  exact O.le_trans _ _ _ (RungCheck.err_mono K O _ _ _ _ _ _ t0 a0 x0 hτ hP hx) he

/-- **the head mass from the natural-number upper head**: W(first M0 + 2 coefficients of Mr) ≤ W(Hup) -/
theorem hP_of_head (h1 : O.le K.zero K.one) (Mr : List R) (Hup : List Nat) (M M0 : Nat) (hN : M0 + 2 ≤ M + 2)
    (hHn : ∀ k, O.le K.zero (co K (Hup.map (cN K)) k))
    (hge : ∀ k, O.le (co K (lmap (fun j => co K Mr j) 0 (M0 + 2)) k) (co K (Hup.map (cN K)) k)) :
    O.le (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2))) (WMass.W K (Hup.map (cN K))) := by
  unfold WMass.W
  exact FlowBridge.dot_mono K O (fun k => cN K (k + 1)) (fun k => SU2CharExp.cN_nn K O h1 _) _ _ 0
    (fun k => by rw [HeadBound.co_trL_lmap K Mr (M0 + 2) (M + 2) hN k]; exact hge k) hHn

/-- **the tail mass from a weighted ratio bound**: if (k+1)·Mr_k decays at ratio ρ < 1 from k = M0 + 2 on, then
  (1 − ρ)·W(tail) ≤ (M0 + 3)·Mr_{M0+2}; so W(tail) ≤ τ whenever (M0 + 3)·Mr_{M0+2} ≤ (1 − ρ)·τ -/
theorem hτ_of_ratio (Mr : List R) (M M0 T : Nat) (hT : M + 2 = M0 + 2 + T) (ρ τ : R)
    (hn : ∀ i, O.le K.zero (K.mul (co K Mr (M0 + 2 + i)) (cN K (M0 + 2 + i + 1))))
    (hr : ∀ i, O.le (K.mul (co K Mr (M0 + 2 + (i + 1))) (cN K (M0 + 2 + (i + 1) + 1)))
      (K.mul ρ (K.mul (co K Mr (M0 + 2 + i)) (cN K (M0 + 2 + i + 1)))))
    (hρ : O.le K.zero (K.add K.one (K.neg ρ))) (hρne : K.add K.one (K.neg ρ) ≠ K.zero)
    (hτ : O.le (K.mul (co K Mr (M0 + 2 + 0)) (cN K (M0 + 2 + 0 + 1))) (K.mul (K.add K.one (K.neg ρ)) τ)) :
    O.le (WMass.W K (HeatTrunc.tlL K Mr (M0 + 2) (M + 2))) τ := by
  rw [hT]
  have w := WMass.W_tail_le K O Mr (M0 + 2) T ρ hn hr
  refine O.pos_cancel _ _ (K.add K.one (K.neg ρ)) hρ hρne ?_
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring))
    (O.le_trans _ _ _ w (O.le_trans _ _ _ hτ (TripleE.le_of_eq' K O _ _ (by lib_ring))))

/-- **one certified rung**: X ≼ Mr (both v-good, Mr with nonincreasing a), the head of mk(Mr) against M′ from one
  kernel check (hhead_of_cert), the VV-equality tail z of M′ and the junction bound give mk(X) ≼ M′ -/
theorem rung_of_cert (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Mr M' : List R) (M : Nat)
    (hXg : L1Full.Good K O X) (hMg : L1Full.Good K O Mr) (haM : FlowStep.ANoninc K O Mr)
    (hX : X.length = M + 2) (hM : Mr.length = M + 2) (hb : FlowCmp.Below K O X Mr)
    (hM'g : L1Full.Good K O M') (N T : Nat) (hNT : 4 * M + 5 = N + T + 1) (hM'l : M'.length = 4 * M + 5)
    (Hlo Hup K2 : List Nat) (M0 e : Nat) (s : R) (hs : O.le K.zero s)
    (hlo : Hlo.length = M0 + 2) (hupl : Hup.length = M0 + 2) (hN0 : M0 + 2 ≤ M + 2)
    (hHn : ∀ k, O.le K.zero (co K (Hlo.map (cN K)) k))
    (hle : ∀ k, O.le (co K (Hlo.map (cN K)) k) (co K (lmap (fun j => co K Mr j) 0 (M0 + 2)) k))
    (hge : ∀ k, O.le (co K (lmap (fun j => co K Mr j) 0 (M0 + 2)) k) (co K (Hup.map (cN K)) k))
    (hW : O.le (K.mul (K.mul (WMass.W K (HeatTrunc.tlL K Mr (M0 + 2) (M + 2)))
            (K.add (WMass.W K Mr) (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2)))))
          (K.add (K.mul (WMass.W K Mr) (WMass.W K Mr))
            (K.mul (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2))) (WMass.W K (HeatTrunc.trL K Mr (M0 + 2) (M + 2))))))
        (cN K e))
    (hM' : ∀ n, n ≤ N → co K M' n = K.mul s (cN K (HeatLadder.coN K2 n)))
    (hc : RungCheck.rungsLU Hlo Hup K2 M0 M0 e N = true)
    (z : Nat → R) (hz : ∀ n, N ≤ n → co K M' (n + 1) = K.mul (z n) (co K M' n))
    (hz0 : ∀ k, O.le K.zero (z (N + k))) (hzne : ∀ k, k < T → z (N + k) ≠ K.zero)
    (hzd : ∀ k, k + 1 ≤ T → O.le (z (N + (k + 1))) (z (N + k)))
    (hZ : ∀ k, k + 2 ≤ T → K.mul (z (N + (k + 1))) (K.add K.one (K.mul (z (N + k)) (z (N + (k + 1)))))
      = K.mul (z (N + k)) (K.add K.one (K.mul (z (N + (k + 1))) (z (N + (k + 2))))))
    (hzE : z (N + T) = K.zero) (hJ : O.le (RatioSeq.yr K O F (FlowStep.mk K O F Mr M) N) (z N)) :
    FlowCmp.Below K O (FlowStep.mk K O F X M) M' :=
  RungB.rung_B K O F h1 h10 X Mr M' M hXg hMg haM hX hM hb hM'g N T hNT hM'l
    (hhead_of_cert K O F h1 h10 Mr M' Hlo Hup K2 M M0 N e s hs hM hMg.1 hlo hupl hN0 hHn hle hge hW hM' hc)
    z hz hz0 hzne hzd hZ hzE hJ

end RungFull

#print axioms RungFull.hhead_of_cert
#print axioms RungFull.hW_of_bounds
#print axioms RungFull.hP_of_head
#print axioms RungFull.hτ_of_ratio
#print axioms RungFull.rung_of_cert
