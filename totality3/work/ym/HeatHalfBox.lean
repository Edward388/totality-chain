/-
  ym/HeatHalfBox — T45, G78m 6f-A′-2e (large n, every truncation): for 0 < Q ≤ 1 and (n+1)(1 − Q) ≥ 1,
      (n+1) C_{n+1}(L) ≤ (n+2) Q^{2n+3} C_n(L)      for every L,
  by the half-split groups of HeatHalf on the box-truncated diagonals of HeatAsmG. Each negative diagonal takes one
  copy of each neighbouring positive diagonal (the two copies μ = 2 of an inner positive diagonal go to its two
  neighbours); the negative ranges are never longer than the positive ones, leftover positive terms are ≥ 0.
    regroupE / regroupO   the diagonal regrouping (induction on p)
    lin5, lin6            one group summed over the outer index
    grpE, endE, grpO, g0O, endO   one group at length L
    lr_halfE, lr_halfO, upper_half   the inequality (4q² form, then C(hH) form)
  Lean 4 core only, no axioms.
-/
import ym.HeatHalf
import ym.HeatLRPairG

namespace HeatHalfBox

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatWin HeatAsm MigdalCone
  HeatLRPair HeatLRPairG

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-! ## regrouping -/

theorem regroupE (a u b : R) (f g : Nat → R) : ∀ p,
    K.add (K.mul a (K.mul u (QBinom.sumN K (fun c => mulS K (2 * c) (f c)) (p + 1))))
        (K.neg (K.mul b (QBinom.sumN K (fun c => mulS K (2 * c + 1) (g c)) (p + 1))))
      = K.add (QBinom.sumN K (fun c => K.add (K.mul a (K.mul u (K.add (f c) (f (c + 1))))) (K.neg (K.mul b (K.add (g c) (g c))))) p)
          (K.add (K.mul a (K.mul u (f p))) (K.neg (K.mul b (K.add (g p) (g p)))))
  | 0 => by
    show K.add (K.mul a (K.mul u (K.add K.zero (f 0)))) (K.neg (K.mul b (K.add K.zero (K.add (g 0) (g 0)))))
      = K.add K.zero (K.add (K.mul a (K.mul u (f 0))) (K.neg (K.mul b (K.add (g 0) (g 0)))))
    generalize f 0 = x; generalize g 0 = y; lib_ring
  | p + 1 => by
    have ih := regroupE a u b f g p
    show K.add (K.mul a (K.mul u (K.add (QBinom.sumN K (fun c => mulS K (2 * c) (f c)) (p + 1)) (K.add (f (p + 1)) (f (p + 1))))))
        (K.neg (K.mul b (K.add (QBinom.sumN K (fun c => mulS K (2 * c + 1) (g c)) (p + 1)) (K.add (g (p + 1)) (g (p + 1))))))
      = K.add (K.add (QBinom.sumN K (fun c => K.add (K.mul a (K.mul u (K.add (f c) (f (c + 1))))) (K.neg (K.mul b (K.add (g c) (g c))))) p)
            (K.add (K.mul a (K.mul u (K.add (f p) (f (p + 1))))) (K.neg (K.mul b (K.add (g p) (g p))))))
          (K.add (K.mul a (K.mul u (f (p + 1)))) (K.neg (K.mul b (K.add (g (p + 1)) (g (p + 1))))))
    have e : K.add (K.mul a (K.mul u (K.add (QBinom.sumN K (fun c => mulS K (2 * c) (f c)) (p + 1)) (K.add (f (p + 1)) (f (p + 1))))))
        (K.neg (K.mul b (K.add (QBinom.sumN K (fun c => mulS K (2 * c + 1) (g c)) (p + 1)) (K.add (g (p + 1)) (g (p + 1))))))
      = K.add (K.add (K.mul a (K.mul u (QBinom.sumN K (fun c => mulS K (2 * c) (f c)) (p + 1))))
          (K.neg (K.mul b (QBinom.sumN K (fun c => mulS K (2 * c + 1) (g c)) (p + 1)))))
          (K.add (K.mul a (K.mul u (K.add (f (p + 1)) (f (p + 1))))) (K.neg (K.mul b (K.add (g (p + 1)) (g (p + 1)))))) := by
      generalize QBinom.sumN K (fun c => mulS K (2 * c) (f c)) (p + 1) = s1
      generalize QBinom.sumN K (fun c => mulS K (2 * c + 1) (g c)) (p + 1) = s2
      generalize f (p + 1) = x; generalize g (p + 1) = y; lib_ring
    rw [e, ih]
    generalize QBinom.sumN K (fun c => K.add (K.mul a (K.mul u (K.add (f c) (f (c + 1))))) (K.neg (K.mul b (K.add (g c) (g c))))) p = S
    generalize f p = x0; generalize f (p + 1) = x1; generalize g p = y0; generalize g (p + 1) = y1
    lib_ring

theorem regroupO (a u b : R) (f g : Nat → R) : ∀ p,
    K.add (K.mul a (K.mul u (QBinom.sumN K (fun c => mulS K (2 * c + 1) (f c)) (p + 1))))
        (K.neg (K.mul b (QBinom.sumN K (fun c => mulS K (2 * c) (g c)) (p + 1 + 1))))
      = K.add (K.add (K.add (K.mul a (K.mul u (f 0))) (K.neg (K.mul b (g 0))))
          (QBinom.sumN K (fun c => K.add (K.mul a (K.mul u (K.add (f c) (f (c + 1))))) (K.neg (K.mul b (K.add (g (c + 1)) (g (c + 1)))))) p))
          (K.add (K.mul a (K.mul u (f p))) (K.neg (K.mul b (K.add (g (p + 1)) (g (p + 1))))))
  | 0 => by
    show K.add (K.mul a (K.mul u (K.add K.zero (K.add (f 0) (f 0)))))
        (K.neg (K.mul b (K.add (K.add K.zero (g 0)) (K.add (g (0 + 1)) (g (0 + 1))))))
      = K.add (K.add (K.add (K.mul a (K.mul u (f 0))) (K.neg (K.mul b (g 0)))) K.zero)
          (K.add (K.mul a (K.mul u (f 0))) (K.neg (K.mul b (K.add (g (0 + 1)) (g (0 + 1))))))
    generalize f 0 = x; generalize g 0 = y; generalize g (0 + 1) = z; lib_ring
  | p + 1 => by
    have ih := regroupO a u b f g p
    show K.add (K.mul a (K.mul u (K.add (QBinom.sumN K (fun c => mulS K (2 * c + 1) (f c)) (p + 1)) (K.add (f (p + 1)) (f (p + 1))))))
        (K.neg (K.mul b (K.add (QBinom.sumN K (fun c => mulS K (2 * c) (g c)) (p + 1 + 1)) (K.add (g (p + 1 + 1)) (g (p + 1 + 1))))))
      = K.add (K.add (K.add (K.mul a (K.mul u (f 0))) (K.neg (K.mul b (g 0))))
          (K.add (QBinom.sumN K (fun c => K.add (K.mul a (K.mul u (K.add (f c) (f (c + 1))))) (K.neg (K.mul b (K.add (g (c + 1)) (g (c + 1)))))) p)
            (K.add (K.mul a (K.mul u (K.add (f p) (f (p + 1))))) (K.neg (K.mul b (K.add (g (p + 1)) (g (p + 1))))))))
          (K.add (K.mul a (K.mul u (f (p + 1)))) (K.neg (K.mul b (K.add (g (p + 1 + 1)) (g (p + 1 + 1))))))
    have e : K.add (K.mul a (K.mul u (K.add (QBinom.sumN K (fun c => mulS K (2 * c + 1) (f c)) (p + 1)) (K.add (f (p + 1)) (f (p + 1))))))
        (K.neg (K.mul b (K.add (QBinom.sumN K (fun c => mulS K (2 * c) (g c)) (p + 1 + 1)) (K.add (g (p + 1 + 1)) (g (p + 1 + 1))))))
      = K.add (K.add (K.mul a (K.mul u (QBinom.sumN K (fun c => mulS K (2 * c + 1) (f c)) (p + 1))))
          (K.neg (K.mul b (QBinom.sumN K (fun c => mulS K (2 * c) (g c)) (p + 1 + 1)))))
          (K.add (K.mul a (K.mul u (K.add (f (p + 1)) (f (p + 1))))) (K.neg (K.mul b (K.add (g (p + 1 + 1)) (g (p + 1 + 1)))))) := by
      generalize QBinom.sumN K (fun c => mulS K (2 * c + 1) (f c)) (p + 1) = s1
      generalize QBinom.sumN K (fun c => mulS K (2 * c) (g c)) (p + 1 + 1) = s2
      generalize f (p + 1) = x; generalize g (p + 1 + 1) = y; lib_ring
    rw [e, ih]
    generalize QBinom.sumN K (fun c => K.add (K.mul a (K.mul u (K.add (f c) (f (c + 1))))) (K.neg (K.mul b (K.add (g (c + 1)) (g (c + 1)))))) p = S
    generalize f 0 = x00; generalize g 0 = y00
    generalize f p = x0; generalize f (p + 1) = x1; generalize g (p + 1) = y1; generalize g (p + 1 + 1) = y2
    lib_ring

/-! ## one group over the outer index -/

theorem lin5 (a u b : R) (f g h : Nat → R) : ∀ N,
    K.add (K.mul a (K.mul u (K.add (QBinom.sumN K f (N + 1)) (QBinom.sumN K g N))))
        (K.neg (K.mul b (K.add (QBinom.sumN K h N) (QBinom.sumN K h N))))
      = K.add (QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (K.add (f t) (g t)))) (K.neg (K.mul b (K.add (h t) (h t))))) N)
          (K.mul a (K.mul u (f N)))
  | 0 => by
    show K.add (K.mul a (K.mul u (K.add (K.add K.zero (f 0)) K.zero))) (K.neg (K.mul b (K.add K.zero K.zero)))
      = K.add K.zero (K.mul a (K.mul u (f 0)))
    generalize f 0 = x; lib_ring
  | N + 1 => by
    have ih := lin5 a u b f g h N
    show K.add (K.mul a (K.mul u (K.add (K.add (QBinom.sumN K f (N + 1)) (f (N + 1))) (K.add (QBinom.sumN K g N) (g N)))))
        (K.neg (K.mul b (K.add (K.add (QBinom.sumN K h N) (h N)) (K.add (QBinom.sumN K h N) (h N)))))
      = K.add (K.add (QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (K.add (f t) (g t)))) (K.neg (K.mul b (K.add (h t) (h t))))) N)
          (K.add (K.mul a (K.mul u (K.add (f N) (g N)))) (K.neg (K.mul b (K.add (h N) (h N))))))
          (K.mul a (K.mul u (f (N + 1))))
    have ih' : QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (K.add (f t) (g t)))) (K.neg (K.mul b (K.add (h t) (h t))))) N
        = K.add (K.add (K.mul a (K.mul u (K.add (QBinom.sumN K f (N + 1)) (QBinom.sumN K g N))))
            (K.neg (K.mul b (K.add (QBinom.sumN K h N) (QBinom.sumN K h N))))) (K.neg (K.mul a (K.mul u (f N)))) := by
      rw [ih]
      generalize QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (K.add (f t) (g t)))) (K.neg (K.mul b (K.add (h t) (h t))))) N = S
      generalize f N = x; lib_ring
    have hf : QBinom.sumN K f (N + 1) = K.add (QBinom.sumN K f N) (f N) := rfl
    rw [ih', hf]
    generalize QBinom.sumN K f N = sf; generalize QBinom.sumN K g N = sg; generalize QBinom.sumN K h N = sh
    generalize f N = x0; generalize f (N + 1) = x1; generalize g N = y; generalize h N = z
    lib_ring

/-! ## the groups at length L -/

theorem hk_up (Q : R) (n : Nat) (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add K.one (K.neg Q))))
    (h1 : O.le K.zero K.one) (hQ1 : O.le Q K.one) (m : Nat) (h : n ≤ m) :
    O.le K.one (K.mul (cN K (m + 1)) (K.add K.one (K.neg Q))) :=
  O.le_trans _ _ _ hk (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ (Nat.succ_le_succ h)) (AltSum.le_sub K O _ _ hQ1))

/-- even n = 2p: an inner group c < p at length L -/
theorem grpE (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L c : Nat) (hc : c + 1 ≤ p) (hk : O.le K.one (K.mul (cN K (2 * p + 1)) (K.add K.one (K.neg Q)))) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))
          (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * (c + 1))) (L - (p + (c + 1)))))))
      (K.neg (K.mul (cN K (2 * p + 1)) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))
        (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1))))))) := by
  rw [show p + (c + 1) = p + c + 1 from rfl, sub_succ L (p + c)]
  cases L - (p + c) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (K.add K.zero K.zero)))
      (K.neg (K.mul (cN K (2 * p + 1)) (K.add K.zero K.zero))))
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1, lin5 K]
    have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (K.add (wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (wgt K Q (2 * p + 2 + 2 * t) (2 * (c + 1))))))
        (K.neg (K.mul (cN K (2 * p + 1)) (K.add (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1))
          (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)))))) N) := by
      apply sumN_nn_lt K O _ N
      intro t _
      have g := HeatHalf.gInt K O h1 h10 Q hQ0 hQ1 (2 * p) (2 * p + 2 + 2 * t) (2 * c)
        (by rw [show 2 * c + 2 = 2 * (c + 1) by lib_nat]; exact Nat.mul_le_mul_left 2 hc) (by lib_nat_le) hk
      rw [show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat, show 2 * p + 2 + 2 * t + 1 = 2 * p + 3 + 2 * t by lib_nat,
        show 2 * c + 2 = 2 * (c + 1) by lib_nat] at g
      refine O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_)
      generalize wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1) = w; generalize cN K (2 * p + 1) = b
      rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]; lib_ring
    have hx : O.le K.zero (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (wgt K Q (2 * p + 2 + 2 * N) (2 * c)))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _)
        (wgt_nn K O h1 Q hQ0 _ _ (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_succ_le hc)) (by lib_nat_le))))
    have := O.add_le_add _ _ _ _ hg hx
    rw [K.zero_add] at this
    exact this

theorem lin6 (a u b : R) (f h : Nat → R) : ∀ N,
    K.add (K.mul a (K.mul u (QBinom.sumN K f (N + 1)))) (K.neg (K.mul b (K.add (QBinom.sumN K h N) (QBinom.sumN K h N))))
      = K.add (QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (f t))) (K.neg (K.mul b (K.add (h t) (h t))))) N)
          (K.mul a (K.mul u (f N)))
  | 0 => by
    show K.add (K.mul a (K.mul u (K.add K.zero (f 0)))) (K.neg (K.mul b (K.add K.zero K.zero)))
      = K.add K.zero (K.mul a (K.mul u (f 0)))
    generalize f 0 = x; lib_ring
  | N + 1 => by
    have ih := lin6 a u b f h N
    show K.add (K.mul a (K.mul u (K.add (QBinom.sumN K f (N + 1)) (f (N + 1)))))
        (K.neg (K.mul b (K.add (K.add (QBinom.sumN K h N) (h N)) (K.add (QBinom.sumN K h N) (h N)))))
      = K.add (K.add (QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (f t))) (K.neg (K.mul b (K.add (h t) (h t))))) N)
          (K.add (K.mul a (K.mul u (f N))) (K.neg (K.mul b (K.add (h N) (h N))))))
          (K.mul a (K.mul u (f (N + 1))))
    have ih' : QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (f t))) (K.neg (K.mul b (K.add (h t) (h t))))) N
        = K.add (K.add (K.mul a (K.mul u (QBinom.sumN K f (N + 1))))
            (K.neg (K.mul b (K.add (QBinom.sumN K h N) (QBinom.sumN K h N))))) (K.neg (K.mul a (K.mul u (f N)))) := by
      rw [ih]
      generalize QBinom.sumN K (fun t => K.add (K.mul a (K.mul u (f t))) (K.neg (K.mul b (K.add (h t) (h t))))) N = S
      generalize f N = x; lib_ring
    have hf : QBinom.sumN K f (N + 1) = K.add (QBinom.sumN K f N) (f N) := rfl
    rw [ih', hf]
    generalize QBinom.sumN K f N = sf; generalize QBinom.sumN K h N = sh
    generalize f N = x0; generalize f (N + 1) = x1; generalize h N = z
    lib_ring

/-- even n = 2p: the endpoint group at length L -/
theorem endE (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hk : O.le K.one (K.mul (cN K (2 * p + 1)) (K.add K.one (K.neg Q)))) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * p)) (L - (p + p)))))
      (K.neg (K.mul (cN K (2 * p + 1)) (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1)) (L - (p + p + 1)))
        (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1)) (L - (p + p + 1))))))) := by
  rw [sub_succ L (p + p)]
  cases L - (p + p) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) K.zero))
      (K.neg (K.mul (cN K (2 * p + 1)) (K.add K.zero K.zero))))
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1, lin6 K]
    have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3))
        (wgt K Q (2 * p + 2 + 2 * t) (2 * p))))
        (K.neg (K.mul (cN K (2 * p + 1)) (K.add (wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1))
          (wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1)))))) N) := by
      apply sumN_nn_lt K O _ N
      intro t _
      have g := HeatHalf.gEnd K O h1 h10 Q hQ0 hQ1 (2 * p) (2 * p + 2 + 2 * t) (by lib_nat_le) hk
      rw [show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat, show 2 * p + 2 + 2 * t + 1 = 2 * p + 3 + 2 * t by lib_nat] at g
      refine O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_)
      generalize wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1) = w; generalize cN K (2 * p + 1) = b
      rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]; lib_ring
    have hx : O.le K.zero (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (wgt K Q (2 * p + 2 + 2 * N) (2 * p)))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _)
        (wgt_nn K O h1 Q hQ0 _ _ (by lib_nat_le)))
    have := O.add_le_add _ _ _ _ hg hx
    rw [K.zero_add] at this
    exact this

/-- odd n = 2p+1: an inner group (positive diagonals c, c+1, negative diagonal c+1) at length L -/
theorem grpO (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L c : Nat) (hc : c + 1 ≤ p) (hk : O.le K.one (K.mul (cN K (2 * p + 2)) (K.add K.one (K.neg Q)))) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))
          (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)) (L - (p + (c + 1) + 1))))))
      (K.neg (K.mul (cN K (2 * p + 2))
        (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1))) (L - (p + 1 + (c + 1))))
          (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1))) (L - (p + 1 + (c + 1)))))))) := by
  rw [show p + (c + 1) + 1 = p + c + 1 + 1 from rfl, show p + 1 + (c + 1) = p + c + 1 + 1 by lib_nat,
    sub_succ L (p + c + 1)]
  cases L - (p + c + 1) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (K.add K.zero K.zero)))
      (K.neg (K.mul (cN K (2 * p + 2)) (K.add K.zero K.zero))))
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1, lin5 K]
    have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (K.add (wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (wgt K Q (2 * p + 3 + 2 * t) (2 * (c + 1) + 1)))))
        (K.neg (K.mul (cN K (2 * p + 2)) (K.add (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1)))
          (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1))))))) N) := by
      apply sumN_nn_lt K O _ N
      intro t _
      have g := HeatHalf.gInt K O h1 h10 Q hQ0 hQ1 (2 * p + 1) (2 * p + 3 + 2 * t) (2 * c + 1)
        (by rw [show 2 * c + 1 + 2 = 2 * (c + 1) + 1 by lib_nat]; exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 hc))
        (by lib_nat_le) hk
      rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat, show 2 * p + 3 + 2 * t + 1 = 2 * (p + 1) + 2 + 2 * t by lib_nat,
        show 2 * c + 1 + 2 = 2 * (c + 1) + 1 by lib_nat, show 2 * c + 1 + 1 = 2 * (c + 1) by lib_nat,
        show 2 * p + 1 + 2 = 2 * p + 3 by lib_nat, show 2 * p + 1 + 1 = 2 * p + 2 by lib_nat] at g
      refine O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_)
      generalize wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (c + 1)) = w; generalize cN K (2 * p + 2) = b
      rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]; lib_ring
    have hx : O.le K.zero (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (wgt K Q (2 * p + 3 + 2 * N) (2 * c + 1)))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _)
        (wgt_nn K O h1 Q hQ0 _ _ (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_of_succ_le hc))) (by lib_nat_le))))
    have := O.add_le_add _ _ _ _ hg hx
    rw [K.zero_add] at this
    exact this

/-- odd n = 2p+1: the δ′ = 0 group at length L -/
theorem g0O (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hk : O.le K.one (K.mul (cN K (2 * p + 2)) (K.add K.one (K.neg Q)))) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))))
      (K.neg (K.mul (cN K (2 * p + 2))
        (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * 0)) (L - (p + 1 + 0)))))) := by
  rw [show p + 1 + 0 = p + 0 + 1 by lib_nat, ← lin3 K]
  apply sumN_nn_lt K O _ _
  intro t _
  have g := HeatHalf.g0 K O h1 h10 Q hQ0 hQ1 (2 * p + 1) (2 * p + 3 + 2 * t) (by lib_nat_le) hk
  rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat, show 2 * p + 3 + 2 * t + 1 = 2 * (p + 1) + 2 + 2 * t by lib_nat,
    show 2 * p + 1 + 2 = 2 * p + 3 by lib_nat] at g
  exact g

/-- odd n = 2p+1: the endpoint group at length L -/
theorem endO (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hk : O.le K.one (K.mul (cN K (2 * p + 2)) (K.add K.one (K.neg Q)))) :
    O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1)) (L - (p + p + 1)))))
      (K.neg (K.mul (cN K (2 * p + 2))
        (K.add (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1))) (L - (p + 1 + (p + 1))))
          (QBinom.sumN K (fun t => wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1))) (L - (p + 1 + (p + 1)))))))) := by
  rw [show p + 1 + (p + 1) = p + p + 1 + 1 by lib_nat, sub_succ L (p + p + 1)]
  cases L - (p + p + 1) with
  | zero =>
    show O.le K.zero (K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) K.zero))
      (K.neg (K.mul (cN K (2 * p + 2)) (K.add K.zero K.zero))))
    exact N0Close.le_eq K O _ _ (by lib_ring)
  | succ N =>
    rw [LibNatSub.add_sub_r N 1, lin6 K]
    have hg : O.le K.zero (QBinom.sumN K (fun t => K.add (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5))
        (wgt K Q (2 * p + 3 + 2 * t) (2 * p + 1))))
        (K.neg (K.mul (cN K (2 * p + 2)) (K.add (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1)))
          (wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1))))))) N) := by
      apply sumN_nn_lt K O _ N
      intro t _
      have g := HeatHalf.gEnd K O h1 h10 Q hQ0 hQ1 (2 * p + 1) (2 * p + 3 + 2 * t) (by lib_nat_le) hk
      rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat, show 2 * p + 3 + 2 * t + 1 = 2 * (p + 1) + 2 + 2 * t by lib_nat,
        show 2 * p + 1 + 1 = 2 * (p + 1) by lib_nat, show 2 * p + 1 + 2 = 2 * p + 3 by lib_nat] at g
      refine O.le_trans _ _ _ g (N0Close.le_eq K O _ _ ?_)
      rw [show 2 * p + 2 = 2 * (p + 1) by lib_nat]
      generalize wgt K Q (2 * (p + 1) + 2 + 2 * t) (2 * (p + 1)) = w; generalize cN K (2 * (p + 1)) = b
      rw [show cN K 2 = K.add K.one (K.add K.one K.zero) from rfl]; lib_ring
    have hx : O.le K.zero (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (wgt K Q (2 * p + 3 + 2 * N) (2 * p + 1)))) :=
      O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O Q hQ0 h1 _)
        (wgt_nn K O h1 Q hQ0 _ _ (by lib_nat_le)))
    have := O.add_le_add _ _ _ _ hg hx
    rw [K.zero_add] at this
    exact this

/-- **6f-A′-2e (even n = 2p)**: (2p+1)(1 − Q) ≥ 1 ⇒ the heat-lr inequality at every L (4q² form) -/
theorem lr_halfE (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hk : O.le K.one (K.mul (cN K (2 * p + 1)) (K.add K.one (K.neg Q)))) :
    O.le (K.mul (cN K (2 * p + 1)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p)) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q p L, HeatAsmG.cgc_oddG K Q p L]
  apply ThetaLow.le_of_sub K O
  rw [regroupE K (cN K (2 * p + 2)) (pwR K Q (4 * p + 3)) (cN K (2 * p + 1))]
  have hs := sumN_nn_lt K O _ p (fun c hc => grpE K O h1 h10 Q hQ0 hQ1 p L c hc hk)
  have := O.add_le_add _ _ _ _ hs (endE K O h1 h10 Q hQ0 hQ1 p L hk)
  rw [K.zero_add] at this
  exact this

/-- **6f-A′-2e (odd n = 2p+1)**: (2p+2)(1 − Q) ≥ 1 ⇒ the heat-lr inequality at every L (4q² form) -/
theorem lr_halfO (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (p L : Nat) (hk : O.le K.one (K.mul (cN K (2 * p + 2)) (K.add K.one (K.neg Q)))) :
    O.le (K.mul (cN K (2 * p + 2)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * (p + 1))) (pwR K (K.mul Q Q) 2))))
      (K.mul (cN K (2 * p + 3)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4)
        (K.mul (cgc K (hl K Q L) (hl K Q L) (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) := by
  rw [HeatAsmG.cgc_evenG K Q (p + 1) L, HeatAsmG.cgc_oddG K Q p L]
  apply ThetaLow.le_of_sub K O
  rw [regroupO K (cN K (2 * p + 3)) (pwR K Q (4 * p + 5)) (cN K (2 * p + 2))]
  have hs := sumN_nn_lt K O _ p (fun c hc => grpO K O h1 h10 Q hQ0 hQ1 p L c hc hk)
  have := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (g0O K O h1 h10 Q hQ0 hQ1 p L hk) hs) (endO K O h1 h10 Q hQ0 hQ1 p L hk)
  rw [K.zero_add, K.zero_add] at this
  exact this

end HeatHalfBox

#print axioms HeatHalfBox.regroupE
#print axioms HeatHalfBox.regroupO
#print axioms HeatHalfBox.lin5
#print axioms HeatHalfBox.lin6
#print axioms HeatHalfBox.hk_up
#print axioms HeatHalfBox.grpE
#print axioms HeatHalfBox.endE
#print axioms HeatHalfBox.grpO
#print axioms HeatHalfBox.g0O
#print axioms HeatHalfBox.endO
#print axioms HeatHalfBox.lr_halfE
#print axioms HeatHalfBox.lr_halfO
