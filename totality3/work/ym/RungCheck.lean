/-
  ym/RungCheck — T45, G78g route (B): the natural-number check of the head cross inequalities of one rung, with
  separate lower (Hlo) and upper (Hup, plus the mass error e) lists:
    ((Hup·Hup)·(Hup·Hup))_{n+1} + e)⁴ (n+1)³ K₂(n) ≤ ((Hlo·Hlo)·(Hlo·Hlo))_n⁴ (n+2)³ K₂(n+1)   for n < N.
  Lean 4 core only, no axioms.
-/
import ym.HeadUpper
import ym.HeatLadder

namespace RungCheck

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

/-- the Bool check on n < N -/
def rungsLU (Hlo Hup K2 : List Nat) (Mlo Mup e : Nat) : Nat → Bool
  | 0 => true
  | N + 1 => rungsLU Hlo Hup K2 Mlo Mup e N &&
      Nat.ble ((CertSound.cgcN (HeatLadder.ZN Hup Mup) (HeatLadder.ZN Hup Mup) (N + 1) + e) ^ 4 * (N + 1) ^ 3 *
          HeatLadder.coN K2 N)
        (CertSound.cgcN (HeatLadder.ZN Hlo Mlo) (HeatLadder.ZN Hlo Mlo) N ^ 4 * (N + 2) ^ 3 * HeatLadder.coN K2 (N + 1))

theorem rungsLU_le (Hlo Hup K2 : List Nat) (Mlo Mup e : Nat) : ∀ N, rungsLU Hlo Hup K2 Mlo Mup e N = true →
    ∀ n, n < N →
      (CertSound.cgcN (HeatLadder.ZN Hup Mup) (HeatLadder.ZN Hup Mup) (n + 1) + e) ^ 4 * (n + 1) ^ 3 * HeatLadder.coN K2 n
        ≤ CertSound.cgcN (HeatLadder.ZN Hlo Mlo) (HeatLadder.ZN Hlo Mlo) n ^ 4 * (n + 2) ^ 3 * HeatLadder.coN K2 (n + 1)
  | 0, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | N + 1, h, n, hn => by
    have h' : rungsLU Hlo Hup K2 Mlo Mup e N = true ∧ Nat.ble
        ((CertSound.cgcN (HeatLadder.ZN Hup Mup) (HeatLadder.ZN Hup Mup) (N + 1) + e) ^ 4 * (N + 1) ^ 3 * HeatLadder.coN K2 N)
        (CertSound.cgcN (HeatLadder.ZN Hlo Mlo) (HeatLadder.ZN Hlo Mlo) N ^ 4 * (N + 2) ^ 3 * HeatLadder.coN K2 (N + 1)) = true := by
      change (rungsLU Hlo Hup K2 Mlo Mup e N && _) = true at h
      cases hr : rungsLU Hlo Hup K2 Mlo Mup e N with
      | false => rw [hr] at h; exact absurd h (by intro e; cases e)
      | true => rw [hr] at h; exact ⟨rfl, h⟩
    cases Nat.lt_or_ge n N with
    | inl hl => exact rungsLU_le Hlo Hup K2 Mlo Mup e N h'.1 n hl
    | inr hg =>
      have e' : n = N := Nat.le_antisymm (Nat.le_of_lt_succ hn) hg
      rw [e']
      exact Nat.le_of_ble_eq_true h'.2

/-- **upper chain**: for G′ ≥ 0 of length M + 2 and the exact part of M0 + 2 characters,
  (n+1)·Ysq(G′)_n ≤ (n+1)·Ysq(first M0 + 2 coefficients of G′)_n + W(T)(W(G′) + W(P))(W(G′)² + W(P)²) with
  P, T the truncation and the tail -/
theorem upper_chain {R : Type} (K : DetChain.CRing R) (O : ORing K) (h1 : O.le K.zero K.one) (G : List R)
    (M M0 : Nat) (hG : G.length = M + 2) (hGn : ∀ k, O.le K.zero (co K G k)) (hN : M0 + 2 ≤ M + 2) (n : Nat) :
    O.le (K.mul (co K (FlowStep.Ysq K G M) n) (cN K (n + 1)))
      (K.add (K.mul (co K (FlowStep.Ysq K (lmap (fun j => co K G j) 0 (M0 + 2)) M0) n) (cN K (n + 1)))
        (K.mul (K.mul (WMass.W K (HeatTrunc.tlL K G (M0 + 2) (M + 2)))
            (K.add (WMass.W K G) (WMass.W K (HeatTrunc.trL K G (M0 + 2) (M + 2)))))
          (K.add (K.mul (WMass.W K G) (WMass.W K G))
            (K.mul (WMass.W K (HeatTrunc.trL K G (M0 + 2) (M + 2))) (WMass.W K (HeatTrunc.trL K G (M0 + 2) (M + 2))))))) := by
  have u := HeadUpper.upper_Z K O h1 G (HeatTrunc.trL K G (M0 + 2) (M + 2)) (HeatTrunc.tlL K G (M0 + 2) (M + 2)) M hG
    (HeatTrunc.len_trL K G (M0 + 2) (M + 2)) (HeatTrunc.len_tlL K G (M0 + 2) (M + 2))
    (HeatTrunc.split_trL K G (M0 + 2) (M + 2) hG) (fun k => (HeatTrunc.trL_le K O G hGn (M0 + 2) (M + 2) k).1)
    (HeatTrunc.tlL_nn K O G hGn (M0 + 2) (M + 2)) n
  rw [MkExt.ysq_ext K (HeatTrunc.trL K G (M0 + 2) (M + 2)) (lmap (fun j => co K G j) 0 (M0 + 2)) M M0
    (HeatTrunc.len_trL K G (M0 + 2) (M + 2)) (WilsonGood.len_lmap _ 0 (M0 + 2))
    (HeadBound.co_trL_lmap K G (M0 + 2) (M + 2) hN) n] at u
  exact u

/-- **one head cross inequality from two-sided bounds of the second product**: if
  0 ≤ Ysq(Y)_{n+1} ≤ A + e and B ≤ Ysq(Y)_n and the natural-number check (A + e)⁴ (n+1)³ k₀ ≤ B⁴ (n+2)³ k₁ holds,
  then mk(Y)_{n+1}·k₀ ≤ mk(Y)_n·k₁ -/
theorem cross_LU {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) (h1 : O.le K.zero K.one)
    (h10 : K.one ≠ K.zero) (Y : List R) (M n A B e k0 k1 : Nat)
    (hs0 : O.le K.zero (co K (FlowStep.Ysq K Y M) (n + 1)))
    (hup : O.le (co K (FlowStep.Ysq K Y M) (n + 1)) (cN K (A + e)))
    (hlo : O.le (cN K B) (co K (FlowStep.Ysq K Y M) n))
    (hN : (A + e) ^ 4 * (n + 1) ^ 3 * k0 ≤ B ^ 4 * (n + 2) ^ 3 * k1) :
    O.le (K.mul (co K (FlowStep.mk K O F Y M) (n + 1)) (cN K k0))
      (K.mul (co K (FlowStep.mk K O F Y M) n) (cN K k1)) := by
  have hB0 : O.le K.zero (cN K B) := SU2CharExp.cN_mono K O h1 0 B (Nat.zero_le B)
  have k0n : O.le K.zero (cN K k0) := SU2CharExp.cN_mono K O h1 0 k0 (Nat.zero_le k0)
  have k1n : O.le K.zero (cN K k1) := SU2CharExp.cN_mono K O h1 0 k1 (Nat.zero_le k1)
  have bu := (HeadUpper.mk_bounds K O F h1 h10 Y M (n + 1) K.zero (cN K (A + e)) (O.le_refl _) hs0 hup).2
  have bl := (HeadUpper.mk_bounds K O F h1 h10 Y M n (cN K B) (co K (FlowStep.Ysq K Y M) n) hB0 hlo (O.le_refl _)).1
  rw [show 0 + (n + 1) + 1 = n + 2 by lib_nat] at bu
  rw [show 0 + n + 1 = n + 1 by lib_nat] at bl
  have s1 := O.mul_le_mul_right _ _ (cN K k0) bu k0n
  have s3 := O.mul_le_mul_right _ _ (cN K k1) bl k1n
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ ?_ s3)
  -- the middle: U⁴ (n+2)⁻³ k₀ ≤ B⁴ (n+1)⁻³ k₁
  have p1 := SU2CharExp.pos_of_ge_one K O h1 h10 (n + 1) (Nat.le_add_left 1 n)
  have p2 := SU2CharExp.pos_of_ge_one K O h1 h10 (n + 2) (Nat.le_add_left 1 (n + 1))
  have i1 := F.mul_inv _ p1.2
  have i2 := F.mul_inv _ p2.2
  have hP : 1 ≤ (n + 1) ^ 3 * (n + 2) ^ 3 := by lib_nat_le
  have pP := SU2CharExp.pos_of_ge_one K O h1 h10 _ hP
  refine GridQ.cancel K O F (cN K ((n + 1) ^ 3 * (n + 2) ^ 3)) _ _ pP.1 pP.2 ?_
  have le := SU2CharExp.cN_mono K O h1 _ _ hN
  rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K,
    CertSound.cN_pow K, CertSound.cN_pow K, CertSound.cN_pow K, CertSound.cN_pow K] at le
  rw [SU2CharExp.cN_mul K, CertSound.cN_pow K, CertSound.cN_pow K]
  generalize cN K (A + e) = U at le ⊢
  generalize cN K B = Bc at le ⊢
  generalize cN K k0 = c0 at le ⊢
  generalize cN K k1 = c1' at le ⊢
  generalize cN K (n + 1) = c1 at le i1 ⊢
  generalize cN K (n + 2) = c2 at le i2 ⊢
  have q1 := HeatLadder.pw_inv K O F c1 i1 3
  have q2 := HeatLadder.pw_inv K O F c2 i2 3
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ le (TripleE.le_of_eq' K O _ _ ?_))
  · rw [show K.mul (K.mul (pwR K c1 3) (pwR K c2 3)) (K.mul (K.mul (pwR K U 4) (pwR K (F.inv c2) 3)) c0)
        = K.mul (K.mul (K.mul (pwR K U 4) (pwR K c1 3)) c0) (K.mul (pwR K c2 3) (pwR K (F.inv c2) 3)) by lib_ring, q2]
    lib_ring
  · rw [show K.mul (K.mul (pwR K c1 3) (pwR K c2 3)) (K.mul (K.mul (pwR K Bc 4) (pwR K (F.inv c1) 3)) c1')
        = K.mul (K.mul (K.mul (pwR K Bc 4) (pwR K c2 3)) c1') (K.mul (pwR K c1 3) (pwR K (F.inv c1) 3)) by lib_ring, q1]
    lib_ring

/-- the second product is coefficientwise monotone on nonnegative lists of the same length -/
theorem ysq_mono {R : Type} (K : DetChain.CRing R) (O : ORing K) (h1 : O.le K.zero K.one) (X Y : List R) (M : Nat)
    (hX : X.length = M + 2) (hY : Y.length = M + 2) (hXn : ∀ k, O.le K.zero (co K X k))
    (hXY : ∀ k, O.le (co K X k) (co K Y k)) (n : Nat) :
    O.le K.zero (co K (FlowStep.Ysq K X M) n) ∧ O.le (co K (FlowStep.Ysq K X M) n) (co K (FlowStep.Ysq K Y M) n) := by
  have lX : (L1Full.prodL K X M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K X M
  have lY : (L1Full.prodL K Y M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K Y M
  have p := HeatTrunc.prodL_mono K O h1 X Y M hX hY hXn hXY
  unfold FlowStep.Ysq
  exact HeatTrunc.prodL_mono K O h1 _ _ (2 * M + 1) lX lY (fun k => (p k).1) (fun k => (p k).2) n

/-- **lower bound of the second product by the head**: Ysq(first M0 + 2 coefficients of X) ≤ Ysq(X) -/
theorem ysq_head_le {R : Type} (K : DetChain.CRing R) (O : ORing K) (h1 : O.le K.zero K.one) (X : List R) (M M0 : Nat)
    (hX : X.length = M + 2) (hXn : ∀ k, O.le K.zero (co K X k)) (hN : M0 + 2 ≤ M + 2) (n : Nat) :
    O.le (co K (FlowStep.Ysq K (lmap (fun j => co K X j) 0 (M0 + 2)) M0) n) (co K (FlowStep.Ysq K X M) n) := by
  rw [← MkExt.ysq_ext K (HeatTrunc.trL K X (M0 + 2) (M + 2)) (lmap (fun j => co K X j) 0 (M0 + 2)) M M0
    (HeatTrunc.len_trL K X (M0 + 2) (M + 2)) (WilsonGood.len_lmap _ 0 (M0 + 2))
    (HeadBound.co_trL_lmap K X (M0 + 2) (M + 2) hN) n]
  exact (ysq_mono K O h1 _ X M (HeatTrunc.len_trL K X (M0 + 2) (M + 2)) hX
    (fun k => (HeatTrunc.trL_le K O X hXn (M0 + 2) (M + 2) k).1)
    (fun k => (HeatTrunc.trL_le K O X hXn (M0 + 2) (M + 2) k).2) n).2

/-- **scaling the next reference**: a cross inequality against k₀, k₁ transfers to M′ with M′_n = s·k₀,
  M′_{n+1} = s·k₁, s ≥ 0 -/
theorem cross_scale {R : Type} (K : DetChain.CRing R) (O : ORing K) (M' : List R) (n : Nat) (s y0 y1 k0 k1 : R)
    (hs : O.le K.zero s) (h0 : co K M' n = K.mul s k0) (h1' : co K M' (n + 1) = K.mul s k1)
    (h : O.le (K.mul y1 k0) (K.mul y0 k1)) :
    O.le (K.mul y1 (co K M' n)) (K.mul y0 (co K M' (n + 1))) := by
  rw [h0, h1']
  have w := O.mul_le_mul_right _ _ s h hs
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring)))

theorem len_map {R : Type} (K : DetChain.CRing R) : ∀ (H : List Nat), (H.map (cN K)).length = H.length
  | [] => rfl
  | _ :: t => by show (t.map (cN K)).length + 1 = t.length + 1; rw [len_map K t]

/-- **the certified lower bound of the second product**: a natural-number head Hlo (length M0 + 2) below the first
  M0 + 2 coefficients of Y ≥ 0 gives ((Hlo·Hlo)·(Hlo·Hlo))_n ≤ Ysq(Y)_n -/
theorem ysq_lo {R : Type} (K : DetChain.CRing R) (O : ORing K) (h1 : O.le K.zero K.one) (Y : List R) (Hlo : List Nat)
    (M M0 : Nat) (hY : Y.length = M + 2) (hYn : ∀ k, O.le K.zero (co K Y k)) (hH : Hlo.length = M0 + 2)
    (hN : M0 + 2 ≤ M + 2) (hHn : ∀ k, O.le K.zero (co K (Hlo.map (cN K)) k))
    (hle : ∀ k, O.le (co K (Hlo.map (cN K)) k) (co K (lmap (fun j => co K Y j) 0 (M0 + 2)) k)) (n : Nat) :
    O.le (cN K (CertSound.cgcN (HeatLadder.ZN Hlo M0) (HeatLadder.ZN Hlo M0) n)) (co K (FlowStep.Ysq K Y M) n) := by
  rw [← HeatLadder.co_Ysq K Hlo M0 hH n]
  have hl : (Hlo.map (cN K)).length = M0 + 2 := by rw [len_map K Hlo]; exact hH
  exact O.le_trans _ _ _
    (ysq_mono K O h1 _ _ M0 hl (WilsonGood.len_lmap _ 0 (M0 + 2)) hHn hle n).2
    (ysq_head_le K O h1 Y M M0 hY hYn hN n)

/-- **from the upper chain to a plain upper bound**: y·c ≤ P·c + E with c ≥ 1, P ≤ A, E ≤ ε, ε ≥ 0 gives y ≤ A + ε -/
theorem up_of_chain {R : Type} (K : DetChain.CRing R) (O : ORing K) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (y P E A ε c : R) (hc : O.le K.one c) (hε : O.le K.zero ε) (hP : O.le P A) (hE : O.le E ε)
    (h : O.le (K.mul y c) (K.add (K.mul P c) E)) : O.le y (K.add A ε) := by
  have c0 : O.le K.zero c := O.le_trans _ _ _ h1 hc
  have cne : c ≠ K.zero := fun e => h10 (O.le_antisymm _ _ (by rw [← e]; exact hc) h1)
  refine O.pos_cancel _ _ c c0 cne (O.le_trans _ _ _ h ?_)
  -- P·c + E ≤ A·c + ε ≤ (A + ε)·c = A·c + ε·c, ε ≤ ε·c
  have s1 := O.add_le_add _ _ _ _ (O.mul_le_mul_right _ _ c hP c0) hE
  have s2 : O.le ε (K.mul ε c) := O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring))
    (O.le_trans _ _ _ (O.mul_le_mul_right _ _ ε hc hε) (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.le_refl _) s2) (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- **one certified head cross inequality of a rung**: Y ≥ 0 of length M + 2 whose first M0 + 2 coefficients lie
  between the natural-number heads Hlo ≤ · ≤ Hup, the mass error of the upper chain at level n + 1 below e, and the
  natural-number check (Q_up(n+1) + e)⁴ (n+1)³ k₀ ≤ Q_lo(n)⁴ (n+2)³ k₁ give mk(Y)_{n+1}·k₀ ≤ mk(Y)_n·k₁ -/
theorem head_cross {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) (h1 : O.le K.zero K.one)
    (h10 : K.one ≠ K.zero) (Y : List R) (Hlo Hup : List Nat) (M M0 n e k0 k1 : Nat) (hY : Y.length = M + 2)
    (hYn : ∀ k, O.le K.zero (co K Y k)) (hlo : Hlo.length = M0 + 2) (hupl : Hup.length = M0 + 2) (hN : M0 + 2 ≤ M + 2)
    (hHn : ∀ k, O.le K.zero (co K (Hlo.map (cN K)) k))
    (hle : ∀ k, O.le (co K (Hlo.map (cN K)) k) (co K (lmap (fun j => co K Y j) 0 (M0 + 2)) k))
    (hge : ∀ k, O.le (co K (lmap (fun j => co K Y j) 0 (M0 + 2)) k) (co K (Hup.map (cN K)) k))
    (hW : O.le (K.mul (K.mul (WMass.W K (HeatTrunc.tlL K Y (M0 + 2) (M + 2)))
            (K.add (WMass.W K Y) (WMass.W K (HeatTrunc.trL K Y (M0 + 2) (M + 2)))))
          (K.add (K.mul (WMass.W K Y) (WMass.W K Y))
            (K.mul (WMass.W K (HeatTrunc.trL K Y (M0 + 2) (M + 2))) (WMass.W K (HeatTrunc.trL K Y (M0 + 2) (M + 2))))))
        (cN K e))
    (hNat : (CertSound.cgcN (HeatLadder.ZN Hup M0) (HeatLadder.ZN Hup M0) (n + 1) + e) ^ 4 * (n + 1) ^ 3 * k0
        ≤ CertSound.cgcN (HeatLadder.ZN Hlo M0) (HeatLadder.ZN Hlo M0) n ^ 4 * (n + 2) ^ 3 * k1) :
    O.le (K.mul (co K (FlowStep.mk K O F Y M) (n + 1)) (cN K k0))
      (K.mul (co K (FlowStep.mk K O F Y M) n) (cN K k1)) := by
  have hl : (Hup.map (cN K)).length = M0 + 2 := by rw [len_map K Hup]; exact hupl
  have hs0 := (ysq_mono K O h1 Y Y M hY hY hYn (fun k => O.le_refl _) (n + 1)).1
  have hlo' := ysq_lo K O h1 Y Hlo M M0 hY hYn hlo hN hHn hle n
  -- the head part at level n + 1 is below the Hup value
  have hhead : O.le (co K (FlowStep.Ysq K (lmap (fun j => co K Y j) 0 (M0 + 2)) M0) (n + 1))
      (cN K (CertSound.cgcN (HeatLadder.ZN Hup M0) (HeatLadder.ZN Hup M0) (n + 1))) := by
    rw [← HeatLadder.co_Ysq K Hup M0 hupl (n + 1)]
    exact (ysq_mono K O h1 _ _ M0 (WilsonGood.len_lmap _ 0 (M0 + 2)) hl
      (fun k => O.le_trans _ _ _ (hHn k) (hle k)) hge (n + 1)).2
  have uc := upper_chain K O h1 Y M M0 hY hYn hN (n + 1)
  have c1 : O.le K.one (cN K (n + 1 + 1)) := by
    rw [← SU2CharExp.cN_one K]; exact SU2CharExp.cN_mono K O h1 1 (n + 1 + 1) (Nat.le_add_left 1 (n + 1))
  have e0 : O.le K.zero (cN K e) := SU2CharExp.cN_mono K O h1 0 e (Nat.zero_le e)
  have up := up_of_chain K O h1 h10 _ _ _ _ _ _ c1 e0 hhead hW uc
  rw [← SU2Char.cN_add K] at up
  exact cross_LU K O F h1 h10 Y M n _ _ e k0 k1 hs0 up hlo' hNat

/-- **all head cross inequalities of a rung from one kernel check** (rungsLU, levels n < N) -/
theorem heads_cross {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) (h1 : O.le K.zero K.one)
    (h10 : K.one ≠ K.zero) (Y : List R) (Hlo Hup K2 : List Nat) (M M0 N e : Nat) (hY : Y.length = M + 2)
    (hYn : ∀ k, O.le K.zero (co K Y k)) (hlo : Hlo.length = M0 + 2) (hupl : Hup.length = M0 + 2) (hN : M0 + 2 ≤ M + 2)
    (hHn : ∀ k, O.le K.zero (co K (Hlo.map (cN K)) k))
    (hle : ∀ k, O.le (co K (Hlo.map (cN K)) k) (co K (lmap (fun j => co K Y j) 0 (M0 + 2)) k))
    (hge : ∀ k, O.le (co K (lmap (fun j => co K Y j) 0 (M0 + 2)) k) (co K (Hup.map (cN K)) k))
    (hW : O.le (K.mul (K.mul (WMass.W K (HeatTrunc.tlL K Y (M0 + 2) (M + 2)))
            (K.add (WMass.W K Y) (WMass.W K (HeatTrunc.trL K Y (M0 + 2) (M + 2)))))
          (K.add (K.mul (WMass.W K Y) (WMass.W K Y))
            (K.mul (WMass.W K (HeatTrunc.trL K Y (M0 + 2) (M + 2))) (WMass.W K (HeatTrunc.trL K Y (M0 + 2) (M + 2))))))
        (cN K e))
    (hc : rungsLU Hlo Hup K2 M0 M0 e N = true) (n : Nat) (hn : n < N) :
    O.le (K.mul (co K (FlowStep.mk K O F Y M) (n + 1)) (cN K (HeatLadder.coN K2 n)))
      (K.mul (co K (FlowStep.mk K O F Y M) n) (cN K (HeatLadder.coN K2 (n + 1)))) :=
  head_cross K O F h1 h10 Y Hlo Hup M M0 n e _ _ hY hYn hlo hupl hN hHn hle hge hW
    (rungsLU_le Hlo Hup K2 M0 M0 e N hc n hn)

theorem mul_both {R : Type} (K : DetChain.CRing R) (O : ORing K) (a b c d : R) (hb : O.le K.zero b)
    (hc : O.le K.zero c) (h1 : O.le a b) (h2 : O.le c d) : O.le (K.mul a c) (K.mul b d) :=
  O.le_trans _ _ _ (O.mul_le_mul_right _ _ c h1 hc)
    (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring))
      (O.le_trans _ _ _ (O.mul_le_mul_right _ _ b h2 hb) (TripleE.le_of_eq' K O _ _ (by lib_ring))))

/-- **monotone mass error**: 0 ≤ t ≤ τ, 0 ≤ a ≤ P, 0 ≤ x ≤ X give t(x + a)(x² + a²) ≤ τ(X + P)(X² + P²) -/
theorem err_mono {R : Type} (K : DetChain.CRing R) (O : ORing K) (t a x τ P X : R) (ht : O.le K.zero t)
    (ha : O.le K.zero a) (hx : O.le K.zero x) (htτ : O.le t τ) (haP : O.le a P) (hxX : O.le x X) :
    O.le (K.mul (K.mul t (K.add x a)) (K.add (K.mul x x) (K.mul a a)))
      (K.mul (K.mul τ (K.add X P)) (K.add (K.mul X X) (K.mul P P))) := by
  have P0 := O.le_trans _ _ _ ha haP
  have X0 := O.le_trans _ _ _ hx hxX
  have τ0 := O.le_trans _ _ _ ht htτ
  have s1 := O.add_le_add _ _ _ _ hxX haP
  have s2 := O.add_le_add _ _ _ _ (mul_both K O _ _ _ _ X0 hx hxX hxX) (mul_both K O _ _ _ _ P0 ha haP haP)
  have xa0 : O.le K.zero (K.add x a) :=
    O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ hx ha)
  have q1 := mul_both K O t τ (K.add x a) (K.add X P) τ0 xa0 htτ s1
  have n2 : O.le K.zero (K.add (K.mul x x) (K.mul a a)) :=
    O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ (O.mul_nonneg _ _ hx hx) (O.mul_nonneg _ _ ha ha))
  exact mul_both K O _ _ _ _ (O.mul_nonneg _ _ τ0 (O.le_trans _ _ _ xa0 s1)) n2 q1 s2

/-- **the mass splits** at the truncation point: W(X) = W(first N) + W(tail) -/
theorem W_split {R : Type} (K : DetChain.CRing R) (X : List R) (N L : Nat) (hX : X.length = L) :
    WMass.W K X = K.add (WMass.W K (HeatTrunc.trL K X N L)) (WMass.W K (HeatTrunc.tlL K X N L)) := by
  unfold WMass.W
  rw [TripleA.dot_sumN K _ X 0, TripleA.dot_sumN K _ _ 0, TripleA.dot_sumN K _ _ 0, hX, HeatTrunc.len_trL K X N L,
    HeatTrunc.len_tlL K X N L, ← QBinom.sumN_add K]
  exact QBinom.sumN_ext K _ _ (fun j => by rw [HeatTrunc.split_trL K X N L hX j]; lib_ring) L

end RungCheck

#print axioms RungCheck.rungsLU_le
#print axioms RungCheck.upper_chain
#print axioms RungCheck.cross_LU
#print axioms RungCheck.ysq_mono
#print axioms RungCheck.ysq_head_le
#print axioms RungCheck.cross_scale
#print axioms RungCheck.len_map
#print axioms RungCheck.ysq_lo
#print axioms RungCheck.up_of_chain
#print axioms RungCheck.head_cross
#print axioms RungCheck.heads_cross
#print axioms RungCheck.mul_both
#print axioms RungCheck.err_mono
#print axioms RungCheck.W_split
