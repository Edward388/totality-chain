/-
  ym/PairCover — T45, G78m 6f-A′-1d (middle range): tail pairs and covering an interval by certified cells.
    pair_nn_of     0 ≤ x ≤ 1, (m+2) x^{4m+3} ≤ m+1 (as cN)  ⇒  0 ≤ pairT x m
    tail_step      (J+2) x^{4J+3} ≤ J+1, J ≤ m  ⇒  (m+2) x^{4m+3} ≤ m+1
    sumT_mono      all pairs from J on are ≥ 0  ⇒  sumT x J ≤ sumT x (J + d)
    Cells / cover  a chain of cells [p_i/Q, p_{i+1}/Q] each with a property G ⇒ G on [p_0/Q, p_n/Q]
  Lean 4 core only, no axioms.
-/
import ym.PairCert

namespace PairCover

open YMChain LinkIntegral SU2Char N0Small

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- a pair is ≥ 0 when (m+2) x^{4m+3} ≤ m+1 -/
theorem pair_nn_of (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (m : Nat)
    (h : O.le (K.mul (cN K (m + 2)) (pwR K x (4 * m + 3))) (cN K (m + 1))) : O.le K.zero (pairT K x m) := by
  have hp := ThetaDup5.pw_nn K O x hx0 h1 ((2 * m + 2) * (2 * m + 2) + 2)
  have c2 : O.le K.zero (K.mul (cN K 2) (cN K (2 * (m + 1)))) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (SU2CharExp.cN_nn K O h1 (2 * (m + 1)))
  have m2 := O.mul_le_mul_right _ _ _ h c2
  have d := AltSum.le_sub K O _ _ m2
  have e : pairT K x m = K.mul (pwR K x ((2 * m + 2) * (2 * m + 2) + 2))
      (K.add (K.mul (cN K (m + 1)) (K.mul (cN K 2) (cN K (2 * (m + 1))))) (K.neg (K.mul (K.mul (cN K (m + 2)) (pwR K x (4 * m + 3))) (K.mul (cN K 2) (cN K (2 * (m + 1))))))) := by
    show K.add (K.mul (cN K ((2 * m + 2) * (2 * m + 2))) (pwR K x ((2 * m + 2) * (2 * m + 2) + 2)))
      (K.neg (K.mul (cN K ((2 * m + 2) * (2 * m + 4))) (pwR K x ((2 * m + 3) * (2 * m + 3))))) = _
    rw [show (2 * m + 3) * (2 * m + 3) = ((2 * m + 2) * (2 * m + 2) + 2) + (4 * m + 3) by lib_nat,
      GKS.pwR_add K x _ (4 * m + 3),
      show (2 * m + 2) * (2 * m + 2) = 2 * (m + 1) * (2 * (m + 1)) by lib_nat,
      show (2 * m + 2) * (2 * m + 4) = 2 * (m + 1) * (2 * (m + 2)) by lib_nat,
      SU2CharExp.cN_mul K (2 * (m + 1)) (2 * (m + 1)), SU2CharExp.cN_mul K (2 * (m + 1)) (2 * (m + 2)),
      SU2CharExp.cN_mul K 2 (m + 1), SU2CharExp.cN_mul K 2 (m + 2)]
    rw [show 2 * (m + 1) * (2 * (m + 1)) + 2 = (2 * m + 2) * (2 * m + 2) + 2 by lib_nat]
    generalize pwR K x ((2 * m + 2) * (2 * m + 2) + 2) = P
    generalize pwR K x (4 * m + 3) = X
    generalize cN K 2 = t
    generalize cN K (m + 1) = a
    generalize cN K (m + 2) = b
    lib_ring
  rw [e]
  exact O.mul_nonneg _ _ hp d


theorem cN_ne_succ (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) : cN K (n + 1) ≠ K.zero := by
  intro e
  have a : O.le K.one (cN K (n + 1)) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) (SU2CharExp.cN_nn K O h1 n)
    rw [show K.add K.one (cN K n) = cN K (n + 1) from rfl] at this
    rw [show K.add K.one K.zero = K.one by lib_ring] at this
    exact this
  rw [e] at a
  exact h10 (O.le_antisymm _ _ a h1)

/-- (J+2)x^{4J+3} ≤ J+1 and J ≤ m ⇒ (m+2)x^{4m+3} ≤ m+1 -/
theorem tail_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (J d : Nat) (hJ : O.le (K.mul (cN K (J + 2)) (pwR K x (4 * J + 3))) (cN K (J + 1))) :
    O.le (K.mul (cN K (J + d + 2)) (pwR K x (4 * (J + d) + 3))) (cN K (J + d + 1)) := by
  have hY : O.le (pwR K x (4 * (J + d) + 3)) (pwR K x (4 * J + 3)) :=
    ConeBound.pw_anti K O h1 x hx0 hx1 _ _ (Nat.le.intro (show 4 * J + 3 + 4 * d = 4 * (J + d) + 3 by lib_nat))
  have a1 := O.mul_le_mul_right _ _ _ hY (SU2CharExp.cN_nn K O h1 (J + d + 2))
  have a2 := O.mul_le_mul_right _ _ _ hJ (SU2CharExp.cN_nn K O h1 (J + d + 2))
  have nat : (J + d + 2) * (J + 1) ≤ (J + d + 1) * (J + 2) :=
    Nat.le.intro (show (J + d + 2) * (J + 1) + d = (J + d + 1) * (J + 2) by lib_nat)
  have a3 := SU2CharExp.cN_mono K O h1 _ _ nat
  rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K] at a3
  apply O.pos_cancel _ _ _ (SU2CharExp.cN_nn K O h1 (J + 2)) (cN_ne_succ K O h1 h10 (J + 1))
  have a1' := O.mul_le_mul_right _ _ _ a1 (SU2CharExp.cN_nn K O h1 (J + 2))
  refine O.le_trans _ _ _ (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) a1') (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
    (O.le_trans _ _ _ a2 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a3 (N0Close.le_eq K O _ _ ?_)))))
  · generalize pwR K x (4 * (J + d) + 3) = Y; generalize cN K (J + d + 2) = A; lib_ring
  · generalize pwR K x (4 * J + 3) = X; generalize cN K (J + d + 2) = A; generalize cN K (J + 2) = B; lib_ring
  · generalize cN K (J + 1) = C; generalize cN K (J + d + 2) = A; lib_ring
  · generalize cN K (J + d + 1) = C; generalize cN K (J + 2) = B; lib_ring

/-- pairs from J on are ≥ 0 ⇒ the partial sums increase from J on -/
theorem sumT_mono (x : R) (J : Nat) (h : ∀ d, O.le K.zero (pairT K x (J + d))) : ∀ d,
    O.le (N0Split.sumT K x J) (N0Split.sumT K x (J + d))
  | 0 => O.le_refl _
  | d + 1 => by
    have ih := sumT_mono x J h d
    have := O.add_le_add _ _ _ _ ih (h d)
    rw [show K.add (N0Split.sumT K x J) K.zero = N0Split.sumT K x J by lib_ring] at this
    exact this

/-- **one cell, all truncations ≥ J** -/
theorem cell_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (p p' q J : Nat) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one)
    (hl : O.le (cN K p) (K.mul (cN K (q + 1)) x)) (hu : O.le (K.mul (cN K (q + 1)) x) (cN K p'))
    (hc : Nat.ble (PairCert.chk p p' (q + 1) 0 J).2.1 (PairCert.chk p p' (q + 1) 0 J).1 = true)
    (ht : Nat.ble ((J + 2) * p' ^ (4 * J + 3)) ((J + 1) * (q + 1) ^ (4 * J + 3)) = true) :
    ∀ d, O.le K.zero (N0Split.sumT K x (J + d)) := by
  have c0 := PairCert.cell_pos K O h1 h10 x p p' q J hx0 hl hu hc
  -- (J+2) x^{4J+3} ≤ J+1
  have hw := PairCert.pw_hi K O h1 x p' (q + 1) hx0 hu (4 * J + 3)
  have hw2 := O.mul_le_mul_right _ _ _ hw (SU2CharExp.cN_nn K O h1 (J + 2))
  have hn := PairCert.cN_le_of_ble K O h1 _ _ ht
  rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, PairCert.cN_pow K p', PairCert.cN_pow K (q + 1)] at hn
  rw [PairCert.cN_pow K p', PairCert.cN_pow K (q + 1)] at hw2
  have g1 : O.le K.one (cN K (q + 1)) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) (SU2CharExp.cN_nn K O h1 q)
    rw [show K.add K.one K.zero = K.one by lib_ring] at this
    exact this
  have gp := PairCert.pw_ge_one K O h1 _ g1 (4 * J + 3)
  have hJ : O.le (K.mul (cN K (J + 2)) (pwR K x (4 * J + 3))) (cN K (J + 1)) := by
    apply O.pos_cancel _ _ _ (O.le_trans _ _ _ h1 gp) (by intro e; rw [e] at gp; exact h10 (O.le_antisymm _ _ gp h1))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ hw2 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
      (O.le_trans _ _ _ hn (N0Close.le_eq K O _ _ ?_))))
    · generalize pwR K (cN K (q + 1)) (4 * J + 3) = G; generalize pwR K x (4 * J + 3) = X; generalize cN K (J + 2) = A; lib_ring
    · generalize pwR K (cN K p') (4 * J + 3) = G; generalize cN K (J + 2) = A; lib_ring
    · generalize pwR K (cN K (q + 1)) (4 * J + 3) = G; generalize cN K (J + 1) = A; lib_ring
  have hp : ∀ d, O.le K.zero (pairT K x (J + d)) := fun d =>
    pair_nn_of K O h1 x hx0 (J + d) (by
      have := tail_step K O h1 h10 x hx0 hx1 J d hJ
      rw [show J + d + 2 = (J + d) + 2 from rfl, show J + d + 1 = (J + d) + 1 from rfl] at this
      exact this)
  intro d
  exact O.le_trans _ _ _ c0 (sumT_mono K O x J hp d)

end PairCover

#print axioms PairCover.pair_nn_of
#print axioms PairCover.cN_ne_succ
#print axioms PairCover.tail_step
#print axioms PairCover.sumT_mono
#print axioms PairCover.cell_all
