/-
  ym/PairNMidE — T45, G78m 6f-A′-2c-i (even n ≥ 2, middle x): for n = 2k with k = j + 1 every σ-grouped pair is
  ≥ 0 when 5x ≤ 4 (x ≤ 0.8), uniformly in j.
  Head pair (m = 0): on 4x ≤ 3 the centre term alone (64A − 27B = 208 + 312j + 264j² + 80j³); on 3 ≤ 4x it borrows
  from the first twin (t = 1, exponent + 4):
    260·(A − Bx³ + A1x⁴ − B1x^{11}) = 20A(13 − 25x³) + x³Δ + 65A1x³(4x − 3) + 52B1x³(1 − 5x⁸),
    Δ = 500A + 195A1 − 260B − 52B1 = 8288 + 16592j + 10272j² + 2128j³.
  Inner twins: PairN.domT with G = 5; pairs m ≥ 1: PairN.pairE_tail.
    sum_ge_last  terms with t′ ≥ 1 nonnegative ⇒ Σ_{pts (k+1)} f ≥ f (0, k)
    pw_cN        (c)^n = c^n for numerals
    domPQ        d + 3 = d′ + G, q x^G ≤ p, pB ≤ qA (in R) ⇒ 0 ≤ tm3 A B e d x
    low_eq, delta_eq   the coefficient identities (coefficient lists, N0BandM.hN)
    pair2        the borrowing step
    pairE_mid    0 ≤ x, 5x ≤ 4 ⇒ 0 ≤ pairE (j+1) m x
  Lean 4 core only, no axioms.
-/
import ym.PairNMid
import ym.N0BandM

namespace PairNMidE

open YMChain LinkIntegral SU2Char PairN N0BandM

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_ge_last (h1 : O.le K.zero K.one) : ∀ k (f : Nat × Nat → R), (∀ p : Nat × Nat, 1 ≤ p.1 → O.le K.zero (f p)) →
    O.le (f (0, k)) (sumK K f (pts (k + 1)))
  | 0, f, _ => N0Close.le_eq K O _ _ (DetChain.add_zero' K (f (0, 0))).symm
  | k + 1, f, h => by
    have ih := sum_ge_last h1 k (fun p => f (p.1, p.2 + 1)) (fun p hp => h (p.1, p.2 + 1) hp)
    have hm : sumK K f ((pts (k + 1)).map (fun p => (p.1, p.2 + 1)))
        = sumK K (fun p => f (p.1, p.2 + 1)) (pts (k + 1)) := sumK_map K _ _ _
    show O.le (f (0, k + 1)) (K.add (f (k + 1, 0)) (sumK K f ((pts (k + 1)).map (fun p => (p.1, p.2 + 1)))))
    rw [hm]
    have h0 := h (k + 1, 0) (Nat.le_add_left 1 k)
    have := O.add_le_add _ _ _ _ h0 ih
    rw [K.zero_add] at this
    exact this

theorem pw_cN (a : Nat) : ∀ n, pwR K (cN K a) n = cN K (a ^ n)
  | 0 => (SU2CharExp.cN_one K).symm
  | n + 1 => (congrArg (fun z => K.mul z (cN K a)) (pw_cN a n)).trans (SU2CharExp.cN_mul K (a ^ n) a).symm

theorem domPQ (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (A B e d G d' p q : Nat) (hq : 1 ≤ q) (hG : d + 3 = d' + G) (hy : O.le (K.mul (cN K q) (pwR K x G)) (cN K p))
    (hN : O.le (K.mul (cN K p) (cN K B)) (K.mul (cN K q) (cN K A))) : O.le K.zero (tm3 K A B e d x) := by
  unfold tm3
  rw [hG]
  apply AltSum.le_sub K O
  have pG := ThetaDup5.pw_nn K O x hx0 h1 G
  have pe := ThetaDup5.pw_nn K O x hx0 h1 e
  have pd1 := HeatClass.pw_le_one K O x hx0 hx1 d'
  have cB := SU2CharExp.cN_nn K O h1 B
  have qq : O.le (K.mul (pwR K x d') (pwR K x G)) (pwR K x G) := by
    have := O.mul_le_mul_right _ _ _ pd1 pG
    rw [K.one_mul] at this
    exact this
  have bq := N0CellC.mul_le_l K O _ _ _ cB qq
  have cq := N0CellD.one_le_cN K O h1 q hq
  have bA : O.le (K.mul (cN K B) (pwR K x G)) (cN K A) := by
    apply O.pos_cancel _ _ (cN K q) (O.le_trans _ _ _ h1 cq) (N0CellD.ne_of_one_le K O h1 h10 _ cq)
    have s1 := N0CellC.mul_le_l K O _ _ _ cB hy
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s1
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ hN (N0Close.le_eq K O _ _ ?_))))
    · generalize cN K B = b; generalize cN K q = c; generalize pwR K x G = w; lib_ring
    · generalize cN K B = b; generalize cN K p = c; lib_ring
    · generalize cN K A = a; generalize cN K q = c; lib_ring
  have all := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ bq bA) pe
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) all
  rw [GKS.pwR_add K x e (d' + G), GKS.pwR_add K x d' G]
  generalize cN K B = b; generalize pwR K x e = u; generalize pwR K x d' = v; generalize pwR K x G = w; lib_ring

/-- 64A = 27B + (208 + 312j + 264j² + 80j³) for the m = 0 centre term of n = 2(j+1) -/
theorem low_eq (j : Nat) :
    K.mul (cN K 64) (cN K ((2 * (j + 1) + 2) * (4 * (j + 1 + 0 + 1) * (j + 1 + 0 + 1))))
      = K.add (K.mul (cN K 27) (cN K ((2 * (j + 1) + 1) * (8 * (j + 1 + 0 + 1) * (j + 1 + 0 + 1 + 1)))))
          (hN K (cN K j) [208, 312, 264, 80]) := by
  show _ = K.add _ (K.add (cN K 208) (K.mul (cN K j) (K.add (cN K 312) (K.mul (cN K j)
    (K.add (cN K 264) (K.mul (cN K j) (K.add (cN K 80) (K.mul (cN K j) K.zero))))))))
  repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
  unfold SU2Char.cN
  ring_z

/-- 500A + 195A1 = 260B + 52B1 + (8288 + 16592j + 10272j² + 2128j³) -/
theorem delta_eq (j : Nat) :
    K.add (K.mul (cN K 500) (cN K ((2 * (j + 1) + 2) * (4 * (j + 1 + 0 + 1) * (j + 1 + 0 + 1)))))
        (K.mul (cN K 195) (cN K (8 * (2 * (0 + 1 + j) + 2) * (j + 1 + 0) * (2 * (0 + 1) + j + 0 + 1))))
      = K.add (K.add (K.mul (cN K 260) (cN K ((2 * (j + 1) + 1) * (8 * (j + 1 + 0 + 1) * (j + 1 + 0 + 1 + 1)))))
          (K.mul (cN K 52) (cN K (8 * (2 * (0 + 1 + j) + 1) * (j + 1 + 0) * (2 * (0 + 1) + j + 0 + 1 + 1)))))
          (hN K (cN K j) [8288, 16592, 10272, 2128]) := by
  show _ = K.add _ (K.add (cN K 8288) (K.mul (cN K j) (K.add (cN K 16592) (K.mul (cN K j)
    (K.add (cN K 10272) (K.mul (cN K j) (K.add (cN K 2128) (K.mul (cN K j) K.zero))))))))
  repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
  unfold SU2Char.cN
  ring_z

/-- the borrowing step: centre term + first twin ≥ 0 on 3 ≤ 4x -/
theorem pair2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (A B A1 B1 e e1 d d1 : Nat) (hd : d = 0) (hd1 : d1 = 4) (he1 : e1 = e + 4)
    (h34 : O.le (cN K 3) (K.mul (cN K 4) x)) (h25 : O.le (K.mul (cN K 25) (pwR K x 3)) (cN K 13))
    (h58 : O.le (K.mul (cN K 5) (pwR K x 8)) K.one) (Δ : R) (hΔ0 : O.le K.zero Δ)
    (hΔ : K.add (K.mul (cN K 500) (cN K A)) (K.mul (cN K 195) (cN K A1))
      = K.add (K.add (K.mul (cN K 260) (cN K B)) (K.mul (cN K 52) (cN K B1))) Δ) :
    O.le K.zero (K.add (tm3 K A B e d x) (tm3 K A1 B1 e1 d1 x)) := by
  subst hd hd1 he1
  unfold tm3
  rw [show e + 4 + (4 + 3) = e + (8 + 3) by lib_nat]
  rw [GKS.pwR_add K x e (0 + 3), GKS.pwR_add K x e 4, GKS.pwR_add K x e (8 + 3), GKS.pwR_add K x 8 3]
  have p4 : pwR K x 4 = K.mul (pwR K x 3) x := rfl
  have p03 : pwR K x (0 + 3) = pwR K x 3 := rfl
  rw [p4, p03]
  have hw := ThetaDup5.pw_nn K O x hx0 h1 e
  have hu := ThetaDup5.pw_nn K O x hx0 h1 3
  have cA := SU2CharExp.cN_nn K O h1 A
  have cA1 := SU2CharExp.cN_nn K O h1 A1
  have cB1 := SU2CharExp.cN_nn K O h1 B1
  have hΔ' : Δ = K.add (K.add (K.mul (cN K 500) (cN K A)) (K.mul (cN K 195) (cN K A1)))
      (K.neg (K.add (K.mul (cN K 260) (cN K B)) (K.mul (cN K 52) (cN K B1)))) := by
    rw [hΔ]
    generalize K.add (K.mul (cN K 260) (cN K B)) (K.mul (cN K 52) (cN K B1)) = y
    lib_ring
  have T1 : O.le K.zero (K.mul (K.mul (cN K 20) (cN K A)) (K.add (cN K 13) (K.neg (K.mul (cN K 25) (pwR K x 3))))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 20) cA) (AltSum.le_sub K O _ _ h25)
  have T3 : O.le K.zero (K.mul (K.mul (K.mul (cN K 65) (cN K A1)) (pwR K x 3)) (K.add (K.mul (cN K 4) x) (K.neg (cN K 3)))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 65) cA1) hu) (AltSum.le_sub K O _ _ h34)
  have T4 : O.le K.zero (K.mul (K.mul (K.mul (cN K 52) (cN K B1)) (pwR K x 3)) (K.add K.one (K.neg (K.mul (cN K 5) (pwR K x 8))))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 52) cB1) hu) (AltSum.le_sub K O _ _ h58)
  have T2 : O.le K.zero (K.mul (pwR K x 3) Δ) := O.mul_nonneg _ _ hu hΔ0
  have S := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ T1 T3) T4) T2
  rw [K.zero_add, K.zero_add, K.zero_add] at S
  have c260 := N0CellD.one_le_cN K O h1 260 (by decide)
  have hL : O.le K.zero (K.add (K.add (cN K A) (K.neg (K.mul (cN K B) (pwR K x 3))))
      (K.add (K.mul (cN K A1) (K.mul (pwR K x 3) x)) (K.neg (K.mul (cN K B1) (K.mul (pwR K x 8) (pwR K x 3)))))) := by
    apply O.pos_cancel _ _ (cN K 260) (O.le_trans _ _ _ h1 c260) (N0CellD.ne_of_one_le K O h1 h10 _ c260)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ S (N0Close.le_eq K O _ _ ?_))
    · generalize cN K 260 = c; lib_ring
    · rw [hΔ']
      generalize cN K A = a; generalize cN K B = b; generalize cN K A1 = a1; generalize cN K B1 = b1
      generalize pwR K x 3 = u; generalize pwR K x 8 = v
      unfold SU2Char.cN
      ring_z
  have := O.mul_nonneg _ _ hw hL
  refine O.le_trans _ _ _ this (N0Close.le_eq K O _ _ ?_)
  generalize cN K A = a; generalize cN K B = b; generalize cN K A1 = a1; generalize cN K B1 = b1
  generalize pwR K x e = w; generalize pwR K x 3 = u; generalize pwR K x 8 = v; lib_ring

/-- 5x ≤ 4 gives 25x³ ≤ 13 and 5x⁸ ≤ 1 -/
theorem high_facts (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (h4 : O.le (K.mul (cN K 5) x) (cN K 4)) :
    O.le (K.mul (cN K 25) (pwR K x 3)) (cN K 13) ∧ O.le (K.mul (cN K 5) (pwR K x 8)) K.one := by
  have y0 : O.le K.zero (K.mul (cN K 5) x) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 5) hx0
  refine ⟨?_, ?_⟩
  · have pm := SU2Strong4D.pw_mono K O h1 _ _ y0 h4 3
    rw [GKS2.pwR_mul K, pw_cN K, pw_cN K] at pm
    have c5 := N0CellD.one_le_cN K O h1 5 (by decide)
    apply O.pos_cancel _ _ (cN K 5) (O.le_trans _ _ _ h1 c5) (N0CellD.ne_of_one_le K O h1 h10 _ c5)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ pm
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 (4 ^ 3) 65 (by decide)) (N0Close.le_eq K O _ _ ?_)))
    · rw [show cN K (5 ^ 3) = K.mul (cN K 25) (cN K 5) from SU2CharExp.cN_mul K 25 5]
      generalize cN K 25 = a; generalize cN K 5 = b; generalize pwR K x 3 = p; lib_ring
    · exact SU2CharExp.cN_mul K 13 5
  · have pm := SU2Strong4D.pw_mono K O h1 _ _ y0 h4 8
    rw [GKS2.pwR_mul K, pw_cN K, pw_cN K] at pm
    have c7 := N0CellD.one_le_cN K O h1 78125 (by decide)
    apply O.pos_cancel _ _ (cN K 78125) (O.le_trans _ _ _ h1 c7) (N0CellD.ne_of_one_le K O h1 h10 _ c7)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ pm
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 (4 ^ 8) 78125 (by decide)) (N0Close.le_eq K O _ _ (K.one_mul _).symm)))
    rw [show cN K (5 ^ 8) = K.mul (cN K 5) (cN K 78125) from SU2CharExp.cN_mul K 5 78125]
    generalize cN K 5 = a; generalize cN K 78125 = b; generalize pwR K x 8 = p; lib_ring

/-- **6f-A′-2c-i (even n = 2(j+1))**: 0 ≤ x, 5x ≤ 4 ⇒ every σ-grouped pair is ≥ 0 -/
theorem pairE_mid (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (h4 : O.le (K.mul (cN K 5) x) (cN K 4)) (j m : Nat) : O.le K.zero (pairE K (j + 1) m x) := by
  have f := PairNMid.mid_facts K O h1 h10 x hx0 h4
  cases m with
  | zero =>
    unfold pairE
    have tw : ∀ p, O.le K.zero (funE K 0 x p) := fun p => by
      unfold funE
      exact domT K O h1 h10 x hx0 f.1 _ _ _ _ 5 (4 * p.1 + 2) (by lib_nat) f.2.2
        (natFE (p.1 + 1 + p.2) (2 * (p.1 + 1) + p.2 + 0) (p.2 + 1 + 0))
    cases O.le_total (K.mul (cN K 4) x) (cN K 3) with
    | inl h43 =>
      have y0 : O.le K.zero (K.mul (cN K 4) x) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 4) hx0
      have pm := SU2Strong4D.pw_mono K O h1 _ _ y0 h43 3
      rw [GKS2.pwR_mul K, pw_cN K, pw_cN K] at pm
      have hh : O.le K.zero (headE K (j + 1) 0 x) := by
        unfold headE
        exact domPQ K O h1 h10 x hx0 f.1 _ _ _ _ 3 0 27 64 (by decide) rfl pm
          (le_slack K O _ _ _ (hN_nn K O h1 (cN K j) (SU2CharExp.cN_nn K O h1 j) _) (low_eq K j))
      have := O.add_le_add _ _ _ _ hh (BridgeChain.zero_le_sum K O _ tw (pts (j + 1)))
      rw [K.zero_add] at this
      exact this
    | inr h34 =>
      have g := high_facts K O h1 h10 x hx0 h4
      have hs := sum_ge_last K O h1 j (funE K 0 x) (fun p _ => tw p)
      have hp : O.le K.zero (K.add (headE K (j + 1) 0 x) (funE K 0 x (0, j))) := by
        unfold headE funE
        exact pair2 K O h1 h10 x hx0 _ _ _ _ _ _ _ _ rfl rfl
          (by show 4 * (0 + 1 + j + 0 + 1) * (0 + 1 + j + 0 + 1) + 4 * (0 + 1) * (0 + 1) + 4 * (0 + 1 + j) + 3
                = 4 * (j + 1 + 0 + 1) * (j + 1 + 0 + 1) + 4 * (j + 1) + 3 + 4
              lib_nat)
          h34 g.1 g.2 _ (hN_nn K O h1 (cN K j) (SU2CharExp.cN_nn K O h1 j) _) (delta_eq K j)
      exact O.le_trans _ _ _ hp (O.add_le_add _ _ _ _ (O.le_refl _) hs)
  | succ m' =>
    apply pairE_tail K O h1 h10 x hx0 f.1 (j + 1) (m' + 1)
    have hp : O.le (pwR K x (4 * (m' + 1) + 1)) (pwR K x 5) := by
      rw [show 4 * (m' + 1) + 1 = 5 + 4 * m' by lib_nat]
      exact SmallQ.pw_anti K O h1 x hx0 f.1 _ _
    exact O.le_trans _ _ _ (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 5) hp) f.2.2

end PairNMidE

#print axioms PairNMidE.sum_ge_last
#print axioms PairNMidE.pw_cN
#print axioms PairNMidE.domPQ
#print axioms PairNMidE.low_eq
#print axioms PairNMidE.delta_eq
#print axioms PairNMidE.pair2
#print axioms PairNMidE.high_facts
#print axioms PairNMidE.pairE_mid
