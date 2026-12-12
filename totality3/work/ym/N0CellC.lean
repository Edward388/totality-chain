/-
  ym/N0CellC — T45, G78m 6f-A′-1d (core2 cells): the left side of core2 is 6 + v + O(box errors).
  With t = 2N+1, G = x^{(N+1)²}, cE N = 2 t⁷ Mn(N) (Nat) and η = cE·G:
    sumN_const   Σ_{i<n} b = n b
    th3_le_t     0 ≤ z ≤ 1  ⇒  ϑ₃⁽ᴺ⁾(z) ≤ 2N+1;    th3_ge_one  0 ≤ z ⇒ 1 ≤ ϑ₃⁽ᴺ⁾(z)
    bx_le        0 ≤ z ≤ x ≤ 1  ⇒  B(z) ≤ t·2G
    bet_le       0 ≤ y ≤ x ≤ 1  ⇒  bet(y) ≤ ((1+η)² + η)² + η
    poly_le      0 ≤ η, v ≤ 1   ⇒  (6+v)(((1+η)²+η)² + η) + 2vη ≤ 6 + v + 177η
    core2_of     η ≤ 1 and 6 + v + 177η ≤ (right side of core2)  ⇒  N0Core.core2P x N
  Lean 4 core only, no axioms.
-/
import ym.N0CellB

namespace N0CellC

open YMChain LinkIntegral SU2Char ThetaBound3

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem cN2 : cN K 2 = AltDiff.two K := by
  rw [show (2 : Nat) = 1 + 1 from rfl, SU2Char.cN_add K 1 1, SU2CharExp.cN_one K]; rfl

theorem sumN_const (b : R) : ∀ n, QBinom.sumN K (fun _ => b) n = K.mul (cN K n) b
  | 0 => by show K.zero = K.mul K.zero b; lib_ring
  | n + 1 => by
    show K.add (QBinom.sumN K (fun _ => b) n) b = K.mul (cN K (n + 1)) b
    rw [sumN_const b n, SU2Char.cN_add K n 1, SU2CharExp.cN_one K]
    generalize cN K n = c; lib_ring

theorem th3_le_t (h1 : O.le K.zero K.one) (z : R) (hz0 : O.le K.zero z) (hz1 : O.le z K.one) :
    ∀ N, O.le (th3 K z N) (cN K (2 * N + 1))
  | 0 => by
    show O.le (pwR K z 0) (cN K 1)
    rw [SU2CharExp.cN_one K]; exact O.le_refl _
  | N + 1 => by
    have ih := th3_le_t h1 z hz0 hz1 N
    have p := ConeBound.pw_anti K O h1 z hz0 hz1 ((N + 1) * (N + 1)) 0 (Nat.zero_le _)
    have m := O.mul_le_mul_right _ _ _ p (ThetaDup5.two_nn K O h1)
    have s := O.add_le_add _ _ _ _ ih m
    show O.le (K.add (th3 K z N) (K.mul (AltDiff.two K) (pwR K z ((N + 1) * (N + 1))))) _
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by lib_nat, SU2Char.cN_add K _ 1, SU2Char.cN_add K _ 1,
      SU2CharExp.cN_one K]
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · rw [show AltDiff.two K = K.add K.one K.one from rfl]
      generalize th3 K z N = T; generalize pwR K z ((N + 1) * (N + 1)) = P; lib_ring
    · rw [show AltDiff.two K = K.add K.one K.one from rfl, show pwR K z 0 = K.one from rfl]
      generalize cN K (2 * N + 1) = c; lib_ring

theorem th3_ge_one (h1 : O.le K.zero K.one) (z : R) (hz0 : O.le K.zero z) (N : Nat) : O.le K.one (th3 K z N) := by
  have mo := ThetaLow.tU_mono K O h1 (fun c => pwR K z (c * c)) (fun c => ThetaDup5.pw_nn K O z hz0 h1 (c * c)) 0 N
  rw [Nat.zero_add] at mo
  exact mo

theorem mul_le_l (a b c : R) (hc : O.le K.zero c) (h : O.le a b) : O.le (K.mul c a) (K.mul c b) := by
  have m := O.mul_le_mul_right _ _ _ h hc
  rw [K.mul_comm a c, K.mul_comm b c] at m; exact m

theorem one_le_mul (a b : R) (h1 : O.le K.zero K.one) (ha : O.le K.one a) (hb : O.le K.one b) : O.le K.one (K.mul a b) := by
  have m := N0Core.mul_le2 K O _ _ _ _ h1 h1 ha hb
  rw [show K.mul K.one K.one = K.one by lib_ring] at m; exact m

theorem le_mul_ge1 (a s : R) (ha : O.le K.zero a) (hs : O.le K.one s) : O.le a (K.mul a s) := by
  have m := mul_le_l K O _ _ _ ha hs
  rw [show K.mul a K.one = a by lib_ring] at m; exact m

theorem bx_le (h1 : O.le K.zero K.one) (z x : R) (hz0 : O.le K.zero z) (hzx : O.le z x) (N : Nat) :
    O.le (bx K z N) (K.mul (cN K (2 * N + 1)) (K.mul (AltDiff.two K) (pwR K x ((N + 1) * (N + 1))))) := by
  rw [show bx K z N = QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (pwR K z ((N + 1) * (N + 1)))) (2 * N + 1) from rfl,
    sumN_const K]
  exact mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 _)
    (mul_le_l K O _ _ _ (ThetaDup5.two_nn K O h1) (AreaG.pw_base_mono K O h1 _ _ hz0 hzx _))

theorem sq_le (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) : O.le (K.mul x x) x := by
  have m := O.mul_le_mul_right _ _ _ hx1 hx0
  rw [show K.mul K.one x = x by lib_ring] at m; exact m

/-- 2 t⁷ Mn as a Nat -/
def cE (N : Nat) : Nat :=
  2 * (2 * N + 1) * (((2 * N + 1) * (2 * N + 1)) * (((2 * N + 1) * (2 * N + 1)) * ((2 * N + 1) * (2 * N + 1)))) * ThetaDErr2.Mn N

theorem Mn_pos (N : Nat) : 1 ≤ ThetaDErr2.Mn N :=
  Nat.le.intro (show 1 + (2 * (N * N * N) + 8 * (N * N) + 6 * N + 1) = ThetaDErr2.Mn N by
    show _ = (N + 1) * (2 * ((N + 1) * (N + 1))) + 2 * (N * N); lib_nat)

/-- **bet bound** -/
theorem bet_le (h1 : O.le K.zero K.one) (x y : R) (hx1 : O.le x K.one) (hy0 : O.le K.zero y) (hyx : O.le y x) (N : Nat) :
    O.le (N0Inst.bet K y N)
      (K.add (K.mul (K.add (K.mul (K.add K.one (K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1)))))
            (K.add K.one (K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1)))))) (K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1)))))
          (K.add (K.mul (K.add K.one (K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1)))))
            (K.add K.one (K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1)))))) (K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1))))))
        (K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1))))) := by
  unfold N0Inst.bet
  have hx0 := O.le_trans _ _ _ hy0 hyx
  have hy1 := O.le_trans _ _ _ hyx hx1
  have q2 := sq_unit K O y hy0 hy1
  have q4 := sq_unit K O (K.mul y y) q2.1 q2.2
  have y2x := O.le_trans _ _ _ (sq_le K O y hy0 hy1) hyx
  have y4x := O.le_trans _ _ _ (sq_le K O (K.mul y y) q2.1 q2.2) y2x
  have nn := SU2CharExp.cN_nn K O h1
  have ht1 : O.le K.one (cN K (2 * N + 1)) := by
    have := SU2CharExp.cN_mono K O h1 1 (2 * N + 1) (Nat.le.intro (show 1 + 2 * N = 2 * N + 1 by lib_nat))
    rw [SU2CharExp.cN_one K] at this; exact this
  have hMn : O.le K.one (cN K (ThetaDErr2.Mn N)) := by
    have := SU2CharExp.cN_mono K O h1 1 _ (Mn_pos N)
    rw [SU2CharExp.cN_one K] at this; exact this
  generalize hG : pwR K x ((N + 1) * (N + 1)) = G
  have hG0 : O.le K.zero G := by rw [← hG]; exact ThetaDup5.pw_nn K O x hx0 h1 _
  generalize ht : cN K (2 * N + 1) = t at ht1
  have ht0 : O.le K.zero t := O.le_trans _ _ _ h1 ht1
  have hη : cN K (cE N) = K.mul (K.mul (K.mul (AltDiff.two K) t) (K.mul (K.mul t t) (K.mul (K.mul t t) (K.mul t t)))) (cN K (ThetaDErr2.Mn N)) := by
    show cN K (2 * (2 * N + 1) * (((2 * N + 1) * (2 * N + 1)) * (((2 * N + 1) * (2 * N + 1)) * ((2 * N + 1) * (2 * N + 1)))) * ThetaDErr2.Mn N) = _
    repeat rw [SU2CharExp.cN_mul K]
    rw [ht, cN2 K]
  rw [hη]
  generalize cN K (ThetaDErr2.Mn N) = mn at hMn ⊢
  have two0 := ThetaDup5.two_nn K O h1
  -- box errors and theta sums
  have b1 : O.le (bx K y N) (K.mul t (K.mul (AltDiff.two K) G)) := by
    have := bx_le K O h1 y x hy0 hyx N; rw [hG, ht] at this; exact this
  have b2 : O.le (bx K (K.mul y y) N) (K.mul t (K.mul (AltDiff.two K) G)) := by
    have := bx_le K O h1 (K.mul y y) x q2.1 y2x N; rw [hG, ht] at this; exact this
  have b4 : O.le (bx K (K.mul (K.mul y y) (K.mul y y)) N) (K.mul t (K.mul (AltDiff.two K) G)) := by
    have := bx_le K O h1 (K.mul (K.mul y y) (K.mul y y)) x q4.1 y4x N; rw [hG, ht] at this; exact this
  generalize AltDiff.two K = w at two0 b1 b2 b4 ⊢
  -- a = t·w·G is the box-error bound; η = (w t)(t² t⁴) mn G
  have ha0 : O.le K.zero (K.mul t (K.mul w G)) := O.mul_nonneg _ _ ht0 (O.mul_nonneg _ _ two0 hG0)
  have t2 := one_le_mul K O _ _ h1 ht1 ht1
  have t4 := one_le_mul K O _ _ h1 t2 t2
  have t6 := one_le_mul K O _ _ h1 t2 t4
  have e0 : O.le (K.mul t (K.mul w G)) (K.mul (K.mul (K.mul (K.mul w t) (K.mul (K.mul t t) (K.mul (K.mul t t) (K.mul t t)))) mn) G) := by
    have := le_mul_ge1 K O _ _ ha0 (one_le_mul K O _ _ h1 t6 hMn)
    exact O.le_trans _ _ _ this (N0Close.le_eq K O _ _ (by lib_ring))
  have e2 : O.le (K.mul (K.mul t (K.mul w G)) (K.mul t t)) (K.mul (K.mul (K.mul (K.mul w t) (K.mul (K.mul t t) (K.mul (K.mul t t) (K.mul t t)))) mn) G) := by
    have := le_mul_ge1 K O _ _ (O.mul_nonneg _ _ ha0 (O.mul_nonneg _ _ ht0 ht0)) (one_le_mul K O _ _ h1 t4 hMn)
    exact O.le_trans _ _ _ this (N0Close.le_eq K O _ _ (by lib_ring))
  have e6 : O.le (K.mul (K.mul t (K.mul w G)) (K.mul (K.mul t (K.mul t t)) (K.mul t (K.mul t t)))) (K.mul (K.mul (K.mul (K.mul w t) (K.mul (K.mul t t) (K.mul (K.mul t t) (K.mul t t)))) mn) G) := by
    have := le_mul_ge1 K O _ _ (O.mul_nonneg _ _ ha0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ ht0 (O.mul_nonneg _ _ ht0 ht0)) (O.mul_nonneg _ _ ht0 (O.mul_nonneg _ _ ht0 ht0)))) hMn
    exact O.le_trans _ _ _ this (N0Close.le_eq K O _ _ (by lib_ring))
  generalize K.mul (K.mul (K.mul (K.mul w t) (K.mul (K.mul t t) (K.mul (K.mul t t) (K.mul t t)))) mn) G = η at e0 e2 e6 ⊢
  have T2 : O.le (th3 K (K.mul y y) N) t := by have := th3_le_t K O h1 _ q2.1 q2.2 N; rw [ht] at this; exact this
  have T4 : O.le (th3 K (K.mul (K.mul y y) (K.mul y y)) N) t := by have := th3_le_t K O h1 _ q4.1 q4.2 N; rw [ht] at this; exact this
  have T20 := O.le_trans _ _ _ h1 (th3_ge_one K O h1 _ q2.1 N)
  have T40 := O.le_trans _ _ _ h1 (th3_ge_one K O h1 _ q4.1 N)
  have bx0 : ∀ z, O.le K.zero z → O.le K.zero (bx K z N) := fun z hz =>
    ThetaBound.sumN_const_nn K O _ (O.mul_nonneg _ _ (ThetaDup5.two_nn K O h1) (ThetaDup5.pw_nn K O z hz h1 _)) _
  have B10 := bx0 y hy0
  have B20 := bx0 _ q2.1
  have B40 := bx0 _ q4.1
  generalize bx K y N = B1 at b1 B10 ⊢
  generalize bx K (K.mul y y) N = B2 at b2 B20 ⊢
  generalize bx K (K.mul (K.mul y y) (K.mul y y)) N = B4 at b4 B40 ⊢
  generalize th3 K (K.mul y y) N = A2 at T2 T20 ⊢
  generalize th3 K (K.mul (K.mul y y) (K.mul y y)) N = A4 at T4 T40 ⊢
  generalize K.mul t (K.mul w G) = a at b1 b2 b4 e0 e2 e6 ha0
  have hη0 : O.le K.zero η := O.le_trans _ _ _ ha0 e0
  have o1 : O.le (K.add K.one B4) (K.add K.one η) := O.add_le_add _ _ _ _ (O.le_refl _) (O.le_trans _ _ _ b4 e0)
  have o10 : O.le K.zero (K.add K.one B4) := by
    have := O.add_le_add _ _ _ _ h1 B40; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have o2 := N0Core.mul_le2 K O _ _ _ _ o10 o10 o1 o1
  have tt4 := N0Core.mul_le2 K O _ _ _ _ T40 T40 T4 T4
  have o3 : O.le (K.mul B2 (K.mul A4 A4)) η :=
    O.le_trans _ _ _ (N0Core.mul_le2 K O _ _ _ _ B20 (O.mul_nonneg _ _ T40 T40) b2 tt4) e2
  have X0 : O.le K.zero (K.add (K.mul (K.add K.one B4) (K.add K.one B4)) (K.mul B2 (K.mul A4 A4))) := by
    have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ o10 o10) (O.mul_nonneg _ _ B20 (O.mul_nonneg _ _ T40 T40))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have X1 := O.add_le_add _ _ _ _ o2 o3
  have XX := N0Core.mul_le2 K O _ _ _ _ X0 X0 X1 X1
  have P0 : O.le K.zero (K.mul A2 (K.mul A4 A4)) := O.mul_nonneg _ _ T20 (O.mul_nonneg _ _ T40 T40)
  have P1 := N0Core.mul_le2 K O _ _ _ _ T20 (O.mul_nonneg _ _ T40 T40) T2 tt4
  have PP := N0Core.mul_le2 K O _ _ _ _ P0 P0 P1 P1
  have o4 : O.le (K.mul B1 (K.mul (K.mul A2 (K.mul A4 A4)) (K.mul A2 (K.mul A4 A4)))) η :=
    O.le_trans _ _ _ (N0Core.mul_le2 K O _ _ _ _ B10 (O.mul_nonneg _ _ P0 P0) b1 PP) e6
  exact O.add_le_add _ _ _ _ XX o4

/-- the scalar inequality -/
theorem poly_le (h1 : O.le K.zero K.one) (η v : R) (he0 : O.le K.zero η) (he1 : O.le η K.one) (hv0 : O.le K.zero v)
    (hv1 : O.le v K.one) :
    O.le (K.add (K.mul (K.add (cN K 6) v) (K.add (K.mul (K.add (K.mul (K.add K.one η) (K.add K.one η)) η)
        (K.add (K.mul (K.add K.one η) (K.add K.one η)) η)) η)) (K.mul (K.add v v) η))
      (K.add (K.add (cN K 6) v) (K.mul (cN K 177) η)) := by
  apply ThetaLow.le_of_sub K O
  have a1 := AltSum.le_sub K O _ _ he1
  have a2 := AltSum.le_sub K O _ _ hv1
  have c6 : O.le K.zero (K.add (cN K 6) v) := by
    have := O.add_le_add _ _ _ _ (SU2CharExp.cN_nn K O h1 6) hv0; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have q' : O.le K.zero (K.add (cN K 18) (K.add (K.mul (cN K 7) η) (K.mul η η))) := by
    have := O.add_le_add _ _ _ _ (SU2CharExp.cN_nn K O h1 18)
      (O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 7) he0) (O.mul_nonneg _ _ he0 he0))
    rw [show K.add K.zero (K.add K.zero K.zero) = K.zero by lib_ring] at this; exact this
  have t1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ c6 (O.mul_nonneg _ _ a1 he0)) q'
  have t2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 27) he0) a2
  have s := O.add_le_add _ _ _ _ t1 t2
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · lib_ring
  · unfold SU2Char.cN; lib_ring

theorem cE_eq (N : Nat) : cN K (cE N) = K.mul (K.mul (K.mul (AltDiff.two K) (cN K (2 * N + 1)))
    (K.mul (K.mul (cN K (2 * N + 1)) (cN K (2 * N + 1))) (K.mul (K.mul (cN K (2 * N + 1)) (cN K (2 * N + 1)))
      (K.mul (cN K (2 * N + 1)) (cN K (2 * N + 1)))))) (cN K (ThetaDErr2.Mn N)) := by
  show cN K (2 * (2 * N + 1) * (((2 * N + 1) * (2 * N + 1)) * (((2 * N + 1) * (2 * N + 1)) * ((2 * N + 1) * (2 * N + 1)))) * ThetaDErr2.Mn N) = _
  repeat rw [SU2CharExp.cN_mul K]
  rw [cN2 K]

/-- **core2 from the scalar bound** -/
theorem core2_of (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (N : Nat)
    (hη : O.le (K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1)))) K.one)
    (h : O.le (K.add (K.add (cN K 6) (K.add K.one (K.neg (K.mul x x)))) (K.mul (cN K 177) (K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1))))))
      (K.mul (K.mul (th3 K x N) (K.mul (K.mul (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N)) (K.mul (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)) (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)))))
        (K.mul (GaussVar2.W K x N) (K.add K.one (K.neg (K.mul x x)))))) :
    N0Core.core2P K O x N := by
  unfold N0Core.core2P
  refine O.le_trans _ _ _ ?_ h
  have q2 := sq_unit K O x hx0 hx1
  have q4 := sq_unit K O _ q2.1 q2.2
  have q8 := sq_unit K O _ q4.1 q4.2
  have B1 := bet_le K O h1 x x hx1 hx0 (O.le_refl x) N
  have B2 := bet_le K O h1 x (K.mul x x) hx1 q2.1 (sq_le K O x hx0 hx1) N
  have T4 := th3_le_t K O h1 _ q4.1 q4.2 N
  have T8 := th3_le_t K O h1 _ q8.1 q8.2 N
  have T40 := O.le_trans _ _ _ h1 (th3_ge_one K O h1 _ q4.1 N)
  have T80 := O.le_trans _ _ _ h1 (th3_ge_one K O h1 _ q8.1 N)
  have hE : N0Inst.Ed K x N = K.mul (cN K (2 * N + 1)) (K.mul (AltDiff.two K) (K.mul (cN K (ThetaDErr2.Mn N)) (pwR K x ((N + 1) * (N + 1))))) := by
    rw [show N0Inst.Ed K x N = QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (K.mul (cN K (ThetaDErr2.Mn N)) (pwR K x ((N + 1) * (N + 1))))) (2 * N + 1) from rfl,
      sumN_const K]
  have E0 : O.le K.zero (N0Inst.Ed K x N) := by
    rw [hE]
    exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (ThetaDup5.two_nn K O h1)
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (ThetaDup5.pw_nn K O x hx0 h1 _)))
  have a44 := N0Core.mul_le2 K O _ _ _ _ T40 T40 T4 T4
  have a88 := N0Core.mul_le2 K O _ _ _ _ T80 T80 T8 T8
  have a8 := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ T80 T80) (O.mul_nonneg _ _ T80 T80) a88 a88
  have a8E := O.mul_le_mul_right _ _ _ a8 E0
  have a4E := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ T40 T40)
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ T80 T80) (O.mul_nonneg _ _ T80 T80)) E0) a44 a8E
  have e3 : O.le (K.mul (K.mul (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N))
      (K.mul (K.mul (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)
        (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N))
        (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)
          (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N))) (N0Inst.Ed K x N)))
      (K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1)))) := by
    refine O.le_trans _ _ _ a4E (N0Close.le_eq K O _ _ ?_)
    rw [hE, cE_eq K N]
    generalize cN K (2 * N + 1) = t; generalize cN K (ThetaDErr2.Mn N) = mn; generalize AltDiff.two K = w
    generalize pwR K x ((N + 1) * (N + 1)) = G; lib_ring
  have v0 : O.le K.zero (K.add K.one (K.neg (K.mul x x))) := AltSum.le_sub K O _ _ q2.2
  have v1 : O.le (K.add K.one (K.neg (K.mul x x))) K.one := by
    apply ThetaLow.le_of_sub K O
    exact O.le_trans _ _ _ q2.1 (N0Close.le_eq K O _ _ (by lib_ring))
  have η0 : O.le K.zero (K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1)))) :=
    O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (ThetaDup5.pw_nn K O x hx0 h1 _)
  have n4 : O.le K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)) := by
    have := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h1) (O.add_le_add _ _ _ _ h1 h1)
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) this
  have n2v : O.le K.zero (K.add (K.add K.one K.one) (K.add K.one (K.neg (K.mul x x)))) := by
    have := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h1) v0
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) this
  have nvv : O.le K.zero (K.add (K.add K.one (K.neg (K.mul x x))) (K.add K.one (K.neg (K.mul x x)))) := by
    have := O.add_le_add _ _ _ _ v0 v0
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) this
  have L := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (mul_le_l K O _ _ _ n4 B2) (mul_le_l K O _ _ _ n2v B1))
    (mul_le_l K O _ _ _ nvv e3)
  refine O.le_trans _ _ _ L ?_
  have pl := poly_le K O h1 _ _ η0 hη v0 v1
  generalize K.mul (cN K (cE N)) (pwR K x ((N + 1) * (N + 1))) = η at pl ⊢
  generalize K.add K.one (K.neg (K.mul x x)) = v at pl ⊢
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) pl
  unfold SU2Char.cN; lib_ring

end N0CellC

#print axioms N0CellC.cN2
#print axioms N0CellC.sumN_const
#print axioms N0CellC.th3_le_t
#print axioms N0CellC.th3_ge_one
#print axioms N0CellC.bx_le
#print axioms N0CellC.Mn_pos
#print axioms N0CellC.bet_le
#print axioms N0CellC.poly_le
#print axioms N0CellC.cE_eq
#print axioms N0CellC.core2_of
