/-
  ym/PairCert — T45, G78m 6f-A′-1d (middle range): an interval certificate for the n = 0 pair sum.
  With a_m = (2m+2)², b_m = (2m+2)(2m+4), e_m = (2m+2)² + 2, pairT x m = a_m x^{e_m} − b_m x^{e_m + 4m+3}
  (N0Small.pairT), and e_{m+1} = e_m + 8m + 12:
    Tr x m r      = a_m − b_m x^{4m+3} + x^{8m+12} Tr x (m+1) (r−1)     (Horner form, Tr x m 0 = 0)
    sumR x m r    = Σ_{i<r} pairT x (m+i)
    sumR_eq       sumR x m r = x^{e_m} · Tr x m r
    pw_lo / pw_hi cN p ≤ cN Q·x ⇒ cN p^n ≤ cN Q^n·x^n;   cN Q·x ≤ cN p′ ⇒ cN Q^n·x^n ≤ cN p′^n   (0 ≤ x)
    chk p p′ Q m r = (P, M, D)  (Nat): lower bound P − M of Q^D·Tr on the cell [p/Q, p′/Q]
    chk_sound     cN P ≤ cN M + cN Q^D · Tr x m r
    cell_pos      M ≤ P for chk p p′ (q+1) 0 J and p ≤ (q+1)x ≤ p′  ⇒  0 ≤ Σ_{m<J} pairT x m
  Lean 4 core only, no axioms.
-/
import ym.N0Split
import ym.N0Close
import ym.N0Core

namespace PairCert

open YMChain LinkIntegral SU2Char N0Small

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- Horner form of the pair sum from index m, r pairs -/
def Tr (x : R) : Nat → Nat → R
  | _, 0 => K.zero
  | m, r + 1 => K.add (K.add (cN K ((2 * m + 2) * (2 * m + 2)))
      (K.neg (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (pwR K x (4 * m + 3)))))
      (K.mul (pwR K x (8 * m + 12)) (Tr x (m + 1) r))

/-- Σ_{i<r} pairT x (m+i), front first -/
def sumR (x : R) : Nat → Nat → R
  | _, 0 => K.zero
  | m, r + 1 => K.add (pairT K x m) (sumR x (m + 1) r)

theorem sumR_eq (x : R) : ∀ r m, sumR K x m r = K.mul (pwR K x ((2 * m + 2) * (2 * m + 2) + 2)) (Tr K x m r)
  | 0, m => by
    show K.zero = K.mul (pwR K x ((2 * m + 2) * (2 * m + 2) + 2)) K.zero
    lib_ring
  | r + 1, m => by
    show K.add (pairT K x m) (sumR K x (m + 1) r) = _
    rw [sumR_eq x r (m + 1)]
    show K.add (K.add (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K x ((2 * m + 2) * (2 * m + 2) + 2)))
        (K.neg (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (pwR K x ((2 * m + 3) * (2 * m + 3))))))
        (K.mul (pwR K x ((2 * (m + 1) + 2) * (2 * (m + 1) + 2) + 2)) (Tr K x (m + 1) r))
      = K.mul (pwR K x ((2 * m + 2) * (2 * m + 2) + 2)) (K.add (K.add (cN K ((2 * m + 2) * (2 * m + 2)))
          (K.neg (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (pwR K x (4 * m + 3)))))
          (K.mul (pwR K x (8 * m + 12)) (Tr K x (m + 1) r)))
    rw [show (2 * m + 3) * (2 * m + 3) = ((2 * m + 2) * (2 * m + 2) + 2) + (4 * m + 3) by lib_nat,
      show (2 * (m + 1) + 2) * (2 * (m + 1) + 2) + 2 = ((2 * m + 2) * (2 * m + 2) + 2) + (8 * m + 12) by lib_nat,
      GKS.pwR_add K x _ (4 * m + 3), GKS.pwR_add K x _ (8 * m + 12)]
    generalize pwR K x ((2 * m + 2) * (2 * m + 2) + 2) = p
    generalize pwR K x (4 * m + 3) = q
    generalize pwR K x (8 * m + 12) = w
    generalize Tr K x (m + 1) r = t
    generalize cN K ((2 * m + 2) * (2 * m + 2)) = a
    generalize cN K ((2 * m + 2) * (2 * m + 4)) = b
    lib_ring

/-- sumT x J = sumR x 0 J -/
theorem sumR_snoc (x : R) : ∀ r m, sumR K x m (r + 1) = K.add (sumR K x m r) (pairT K x (m + r))
  | 0, m => by
    show K.add (pairT K x m) K.zero = K.add K.zero (pairT K x (m + 0))
    generalize pairT K x m = q
    show K.add q K.zero = K.add K.zero q
    lib_ring
  | r + 1, m => by
    show K.add (pairT K x m) (sumR K x (m + 1) (r + 1)) = K.add (K.add (pairT K x m) (sumR K x (m + 1) r)) (pairT K x (m + (r + 1)))
    rw [sumR_snoc x r (m + 1), show m + 1 + r = m + (r + 1) by lib_nat]
    generalize pairT K x m = q
    generalize sumR K x (m + 1) r = s
    generalize pairT K x (m + (r + 1)) = t
    lib_ring

theorem sumT_eq (x : R) : ∀ J, N0Split.sumT K x J = sumR K x 0 J
  | 0 => rfl
  | J + 1 => by
    show K.add (N0Split.sumT K x J) (pairT K x J) = _
    rw [sumT_eq x J, sumR_snoc K x J 0, Nat.zero_add]

theorem pw_lo (h1 : O.le K.zero K.one) (x : R) (p Q : Nat) (hx0 : O.le K.zero x) (hl : O.le (cN K p) (K.mul (cN K Q) x)) :
    ∀ n, O.le (cN K (p ^ n)) (K.mul (cN K (Q ^ n)) (pwR K x n))
  | 0 => by
    show O.le (cN K 1) (K.mul (cN K 1) K.one)
    rw [show K.mul (cN K 1) K.one = cN K 1 by lib_ring]
    exact O.le_refl _
  | n + 1 => by
    have ih := pw_lo h1 x p Q hx0 hl n
    have hp := SU2CharExp.cN_nn K O h1 p
    show O.le (cN K (p ^ n * p)) (K.mul (cN K (Q ^ n * Q)) (K.mul (pwR K x n) x))
    rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K]
    have m := N0Core.mul_le2 K O _ _ _ _ (SU2CharExp.cN_nn K O h1 _) hp ih hl
    apply O.le_trans _ _ _ m
    exact N0Close.le_eq K O _ _ (by
      generalize cN K (Q ^ n) = A; generalize pwR K x n = B; generalize cN K Q = C; lib_ring)

theorem pw_hi (h1 : O.le K.zero K.one) (x : R) (p Q : Nat) (hx0 : O.le K.zero x) (hu : O.le (K.mul (cN K Q) x) (cN K p)) :
    ∀ n, O.le (K.mul (cN K (Q ^ n)) (pwR K x n)) (cN K (p ^ n))
  | 0 => by
    show O.le (K.mul (cN K 1) K.one) (cN K 1)
    rw [show K.mul (cN K 1) K.one = cN K 1 by lib_ring]
    exact O.le_refl _
  | n + 1 => by
    have ih := pw_hi h1 x p Q hx0 hu n
    have hq : O.le K.zero (K.mul (cN K Q) x) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 Q) hx0
    show O.le (K.mul (cN K (Q ^ n * Q)) (K.mul (pwR K x n) x)) (cN K (p ^ n * p))
    rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K]
    have m := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (ThetaDup5.pw_nn K O x hx0 h1 n)) hq ih hu
    apply O.le_trans _ _ _ _ m
    exact N0Close.le_eq K O _ _ (by
      generalize cN K (Q ^ n) = A; generalize pwR K x n = B; generalize cN K Q = C; lib_ring)


/-- the Nat certificate: (P, M, D) with Q^D · Tr ≥ P − M on the cell [p/Q, p′/Q] -/
def chk (p p' Q : Nat) : Nat → Nat → Nat × Nat × Nat
  | _, 0 => (0, 0, 0)
  | m, r + 1 =>
    ((2 * m + 2) * (2 * m + 2) * Q ^ ((chk p p' Q (m + 1) r).2.2 + (8 * m + 12))
        + (if Nat.ble (chk p p' Q (m + 1) r).2.1 (chk p p' Q (m + 1) r).1 then p else p') ^ (8 * m + 12) * (chk p p' Q (m + 1) r).1,
     (2 * m + 2) * (2 * m + 4) * p' ^ (4 * m + 3) * Q ^ ((chk p p' Q (m + 1) r).2.2 + (4 * m + 9))
        + (if Nat.ble (chk p p' Q (m + 1) r).2.1 (chk p p' Q (m + 1) r).1 then p else p') ^ (8 * m + 12) * (chk p p' Q (m + 1) r).2.1,
     (chk p p' Q (m + 1) r).2.2 + (8 * m + 12))

theorem cN_le_of_ble (h1 : O.le K.zero K.one) (a b : Nat) (h : Nat.ble a b = true) : O.le (cN K a) (cN K b) :=
  SU2CharExp.cN_mono K O h1 a b (Nat.le_of_ble_eq_true h)

/-- a·(P − M) ≤ c·(P − M) style step: scaled lower bound of x^k · (Q^{D1} Tr) -/
theorem scale_step (lo hi y P M : R) (hlo : O.le K.zero lo) (hy : O.le K.zero y) (hlo1 : O.le lo y) (hhi : O.le y hi)
    (Tq : R) (ih : O.le P (K.add M Tq)) (pos : Bool) (hpos : pos = true → O.le M P) (hneg : pos = false → O.le P M) :
    O.le (K.mul (if pos then lo else hi) P) (K.add (K.mul (if pos then lo else hi) M) (K.mul y Tq)) := by
  cases pos with
  | true =>
    show O.le (K.mul lo P) (K.add (K.mul lo M) (K.mul y Tq))
    have d := AltSum.le_sub K O _ _ (hpos rfl)
    have d2 := O.mul_le_mul_right _ _ _ hlo1 d
    have e := AltSum.le_sub K O _ _ ih
    have e2 := O.mul_nonneg _ _ hy e
    apply ThetaLow.le_of_sub K O
    have t := O.add_le_add _ _ _ _ (AltSum.le_sub K O _ _ d2) e2
    rw [K.zero_add] at t
    exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring))
  | false =>
    show O.le (K.mul hi P) (K.add (K.mul hi M) (K.mul y Tq))
    have d := AltSum.le_sub K O _ _ (hneg rfl)
    have d2 := O.mul_le_mul_right _ _ _ hhi d
    have e := AltSum.le_sub K O _ _ ih
    have e2 := O.mul_nonneg _ _ hy e
    apply ThetaLow.le_of_sub K O
    have t := O.add_le_add _ _ _ _ (AltSum.le_sub K O _ _ d2) e2
    rw [K.zero_add] at t
    exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring))


theorem scale_step2 (lo y P M Tq : R) (hy : O.le K.zero y) (ih : O.le P (K.add M Tq))
    (hcase : (O.le M P ∧ O.le lo y) ∨ (O.le P M ∧ O.le y lo)) :
    O.le (K.mul lo P) (K.add (K.mul lo M) (K.mul y Tq)) := by
  have e := AltSum.le_sub K O _ _ ih
  have e2 := O.mul_nonneg _ _ hy e
  apply ThetaLow.le_of_sub K O
  cases hcase with
  | inl h =>
    have d2 := O.mul_le_mul_right _ _ _ h.2 (AltSum.le_sub K O _ _ h.1)
    have t := O.add_le_add _ _ _ _ (AltSum.le_sub K O _ _ d2) e2
    rw [K.zero_add] at t
    exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring))
  | inr h =>
    have d2 := O.mul_le_mul_right _ _ _ h.2 (AltSum.le_sub K O _ _ h.1)
    have t := O.add_le_add _ _ _ _ (AltSum.le_sub K O _ _ d2) e2
    rw [K.zero_add] at t
    exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring))

theorem cN_pow (Q : Nat) : ∀ n, cN K (Q ^ n) = pwR K (cN K Q) n
  | 0 => by show K.add K.one K.zero = K.one; lib_ring
  | n + 1 => by
    show cN K (Q ^ n * Q) = K.mul (pwR K (cN K Q) n) (cN K Q)
    rw [SU2CharExp.cN_mul K, cN_pow Q n]

theorem ble_false (a b : Nat) (h : Nat.ble a b = false) : b ≤ a := by
  cases Nat.le_total b a with
  | inl hh => exact hh
  | inr hh =>
    have := Nat.ble_eq_true_of_le hh
    rw [h] at this
    exact Bool.noConfusion this

/-- **soundness of the Nat certificate** -/
theorem chk_sound (h1 : O.le K.zero K.one) (x : R) (p p' Q : Nat) (hx0 : O.le K.zero x)
    (hl : O.le (cN K p) (K.mul (cN K Q) x)) (hu : O.le (K.mul (cN K Q) x) (cN K p')) : ∀ r m,
    O.le (cN K (chk p p' Q m r).1)
      (K.add (cN K (chk p p' Q m r).2.1) (K.mul (cN K (Q ^ (chk p p' Q m r).2.2)) (Tr K x m r)))
  | 0, m => by
    show O.le K.zero (K.add K.zero (K.mul (cN K (Q ^ 0)) K.zero))
    exact N0Close.le_eq K O _ _ (by generalize cN K (Q ^ 0) = c; lib_ring)
  | r + 1, m => by
    have ih := chk_sound h1 x p p' Q hx0 hl hu r (m + 1)
    show O.le (cN K ((2 * m + 2) * (2 * m + 2) * Q ^ ((chk p p' Q (m + 1) r).2.2 + (8 * m + 12))
        + (if Nat.ble (chk p p' Q (m + 1) r).2.1 (chk p p' Q (m + 1) r).1 then p else p') ^ (8 * m + 12) * (chk p p' Q (m + 1) r).1))
      (K.add (cN K ((2 * m + 2) * (2 * m + 4) * p' ^ (4 * m + 3) * Q ^ ((chk p p' Q (m + 1) r).2.2 + (4 * m + 9))
        + (if Nat.ble (chk p p' Q (m + 1) r).2.1 (chk p p' Q (m + 1) r).1 then p else p') ^ (8 * m + 12) * (chk p p' Q (m + 1) r).2.1))
        (K.mul (cN K (Q ^ ((chk p p' Q (m + 1) r).2.2 + (8 * m + 12)))) (Tr K x m (r + 1))))
    -- case data
    have hcase : ∀ b : Bool, Nat.ble (chk p p' Q (m + 1) r).2.1 (chk p p' Q (m + 1) r).1 = b →
        (O.le (cN K (chk p p' Q (m + 1) r).2.1) (cN K (chk p p' Q (m + 1) r).1)
          ∧ O.le (cN K ((if b then p else p') ^ (8 * m + 12))) (K.mul (cN K (Q ^ (8 * m + 12))) (pwR K x (8 * m + 12))))
        ∨ (O.le (cN K (chk p p' Q (m + 1) r).1) (cN K (chk p p' Q (m + 1) r).2.1)
          ∧ O.le (K.mul (cN K (Q ^ (8 * m + 12))) (pwR K x (8 * m + 12))) (cN K ((if b then p else p') ^ (8 * m + 12)))) := by
      intro b hb
      cases b with
      | true => exact Or.inl ⟨cN_le_of_ble K O h1 _ _ hb, pw_lo K O h1 x p Q hx0 hl _⟩
      | false => exact Or.inr ⟨SU2CharExp.cN_mono K O h1 _ _ (ble_false _ _ hb), pw_hi K O h1 x p' Q hx0 hu _⟩
    have hc := hcase _ rfl
    generalize Nat.ble (chk p p' Q (m + 1) r).2.1 (chk p p' Q (m + 1) r).1 = bb at hc ⊢
    generalize (if bb = true then p else p') = xp at hc ⊢
    generalize chk p p' Q (m + 1) r = cc at ih hc ⊢
    obtain ⟨P1, M1, D1⟩ := cc
    show O.le _ (K.add _ (K.mul _ (K.add (K.add (cN K ((2 * m + 2) * (2 * m + 2)))
      (K.neg (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (pwR K x (4 * m + 3)))))
      (K.mul (pwR K x (8 * m + 12)) (Tr K x (m + 1) r)))))
    have st := scale_step2 K O (cN K (xp ^ (8 * m + 12))) (K.mul (cN K (Q ^ (8 * m + 12))) (pwR K x (8 * m + 12)))
      (cN K P1) (cN K M1) (K.mul (cN K (Q ^ D1)) (Tr K x (m + 1) r))
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (ThetaDup5.pw_nn K O x hx0 h1 _)) ih hc
    have hb := pw_hi K O h1 x p' Q hx0 hu (4 * m + 3)
    have hb2 := O.mul_le_mul_right _ _ _ hb (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 ((2 * m + 2) * (2 * m + 4)))
      (SU2CharExp.cN_nn K O h1 (Q ^ (D1 + (4 * m + 9)))))
    have t := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ st (AltSum.le_sub K O _ _ hb2))
      (O.le_refl (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (cN K (Q ^ (D1 + (8 * m + 12))))))
    generalize (2 * m + 2) * (2 * m + 2) = na at t ⊢
    generalize (2 * m + 2) * (2 * m + 4) = nb at t ⊢
    generalize p' ^ (4 * m + 3) = np at t ⊢
    generalize xp ^ (8 * m + 12) = nx at t ⊢
    show O.le (cN K (na * Q ^ (D1 + (8 * m + 12)) + nx * P1)) _
    rw [SU2Char.cN_add K (na * Q ^ (D1 + (8 * m + 12))), SU2CharExp.cN_mul K na, SU2CharExp.cN_mul K nx P1,
      SU2Char.cN_add K (nb * np * Q ^ (D1 + (4 * m + 9))), SU2CharExp.cN_mul K (nb * np), SU2CharExp.cN_mul K nb np,
      SU2CharExp.cN_mul K nx M1]
    rw [cN_pow K Q (D1 + (8 * m + 12)), cN_pow K Q (D1 + (4 * m + 9))] at t ⊢
    rw [cN_pow K Q D1, cN_pow K Q (8 * m + 12), cN_pow K Q (4 * m + 3)] at t
    have e8 : pwR K (cN K Q) (8 * m + 12) = K.mul (pwR K (cN K Q) (4 * m + 3)) (pwR K (cN K Q) (4 * m + 9)) := by
      rw [← GKS.pwR_add, show 4 * m + 3 + (4 * m + 9) = 8 * m + 12 by lib_nat]
    rw [e8] at t
    rw [GKS.pwR_add K (cN K Q) D1 (8 * m + 12), e8, GKS.pwR_add K (cN K Q) D1 (4 * m + 9)] at t ⊢
    generalize pwR K (cN K Q) D1 = g at t ⊢
    generalize pwR K (cN K Q) (4 * m + 3) = g3 at t ⊢
    generalize pwR K (cN K Q) (4 * m + 9) = g9 at t ⊢
    generalize pwR K x (4 * m + 3) = X3 at t ⊢
    generalize pwR K x (8 * m + 12) = Xk at t ⊢
    generalize Tr K x (m + 1) r = T1 at t ⊢
    generalize cN K na = a at t ⊢
    generalize cN K nb = b at t ⊢
    generalize cN K np = pp at t ⊢
    generalize cN K nx = c at t ⊢
    generalize cN K P1 = P at t ⊢
    generalize cN K M1 = M at t ⊢
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by lib_ring)))


theorem pw_ge_one (h1 : O.le K.zero K.one) (c : R) (hc : O.le K.one c) : ∀ n, O.le K.one (pwR K c n)
  | 0 => O.le_refl _
  | n + 1 => by
    have ih := pw_ge_one h1 c hc n
    have m := N0Core.mul_le2 K O _ _ _ _ h1 h1 ih hc
    rw [show K.mul K.one K.one = K.one by lib_ring] at m
    exact m

/-- **cell certificate**: on [p/Q, p′/Q] (Q = q+1) the first J pairs sum to ≥ 0 -/
theorem cell_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (p p' q J : Nat) (hx0 : O.le K.zero x)
    (hl : O.le (cN K p) (K.mul (cN K (q + 1)) x)) (hu : O.le (K.mul (cN K (q + 1)) x) (cN K p'))
    (hc : Nat.ble (chk p p' (q + 1) 0 J).2.1 (chk p p' (q + 1) 0 J).1 = true) :
    O.le K.zero (N0Split.sumT K x J) := by
  have s := chk_sound K O h1 x p p' (q + 1) hx0 hl hu J 0
  have hm := cN_le_of_ble K O h1 _ _ hc
  rw [cN_pow K (q + 1)] at s
  have g1 : O.le K.one (cN K (q + 1)) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) (SU2CharExp.cN_nn K O h1 q)
    rw [show K.add K.one K.zero = K.one by lib_ring] at this
    exact this
  have gp := pw_ge_one K O h1 _ g1 (chk p p' (q + 1) 0 J).2.2
  generalize pwR K (cN K (q + 1)) (chk p p' (q + 1) 0 J).2.2 = g at s gp
  generalize cN K (chk p p' (q + 1) 0 J).1 = P at s hm
  generalize cN K (chk p p' (q + 1) 0 J).2.1 = M at s hm
  have hg0 : O.le K.zero g := O.le_trans _ _ _ h1 gp
  have hgne : g ≠ K.zero := by
    intro e; rw [e] at gp; exact h10 (O.le_antisymm _ _ gp h1)
  have hT : O.le K.zero (Tr K x 0 J) := by
    apply O.pos_cancel _ _ _ hg0 hgne
    have t := O.le_trans _ _ _ hm s
    have u := AltSum.le_sub K O _ _ t
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ u (N0Close.le_eq K O _ _ (by
      generalize Tr K x 0 J = T; lib_ring)))
  rw [sumT_eq K x J, sumR_eq K x J 0]
  exact O.mul_nonneg _ _ (ThetaDup5.pw_nn K O x hx0 h1 _) hT

end PairCert

#print axioms PairCert.sumR_eq
#print axioms PairCert.sumR_snoc
#print axioms PairCert.sumT_eq
#print axioms PairCert.pw_lo
#print axioms PairCert.pw_hi
#print axioms PairCert.cN_le_of_ble
#print axioms PairCert.scale_step
#print axioms PairCert.scale_step2
#print axioms PairCert.cN_pow
#print axioms PairCert.ble_false
#print axioms PairCert.chk_sound
#print axioms PairCert.pw_ge_one
#print axioms PairCert.cell_pos
