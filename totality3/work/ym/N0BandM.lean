/-
  ym/N0BandM — T45, G78m 6f-A′-1d (integer bands): for m ≥ 9 and u = 1 − x with
      64m²·u ≤ 1 ≤ 64(m+1)²·u
  the n = 0 pair sum is ≥ 0 at every truncation from Jb m = 512(m+1)³ on.
    hN, hN_nn     Horner polynomial with Nat coefficients, ≥ 0 at T ≥ 0 (slack certificates for ring_z)
    le_slack      b = a + c, c ≥ 0 ⇒ a ≤ b
    pwR_pw, pw_up, pw_base     powers: same as LibRing.pw, monotone in the exponent (base ≥ 1) and in the base
    th_q          (1 − z ≤ w, (d+1)k²w ≤ 1) ⇒ d(2k+1) ≤ (d+1)ϑ₃(z)
    oddSqN_mono, oddSq3        Σ_{i≤M}(2i+1)² is monotone, 3·Σ = (M+1)(2M+1)(2M+3)
    wl_win, W_sum, W_low       2W ≥ 2m·(3m+1)·u⁴-type window bound over M ∈ [3m, 5m)
    poly_band     the band polynomial inequality (m = 9 + t, slack with nonnegative coefficients)
    poly_eta      177·cE(N) ≤ (16(m+1))^31 at N = 2·Jb m + 1
    poly_tail     64(m+1)² ≤ 4·Jb m + 3
    eta_le        177·cE(N)·x^{(N+1)²} ≤ 1
    band_core2    core2P x (2·Jb m + 1)
    band_all      ∀ d, 0 ≤ sumT x (Jb m + d)
  Lean 4 core only, no axioms.
-/
import ym.N0CellE
import ym.N0Box
import ym.N0WLow
import ym.RingZ
import lib.NatLe

namespace N0BandM

open YMChain LinkIntegral SU2Char ThetaBound3 N0Small

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def hN (T : R) : List Nat → R
  | [] => K.zero
  | c :: cs => K.add (cN K c) (K.mul T (hN T cs))

theorem hN_nn (h1 : O.le K.zero K.one) (T : R) (hT : O.le K.zero T) : ∀ cs, O.le K.zero (hN K T cs)
  | [] => O.le_refl _
  | c :: cs => by
    have := O.add_le_add _ _ _ _ (SU2CharExp.cN_nn K O h1 c) (O.mul_nonneg _ _ hT (hN_nn h1 T hT cs))
    rw [K.zero_add] at this; exact this

/-- coefficient-list polynomials with Nat coefficients (dense, low degree first) -/
def scaleN (c : Nat) : List Nat → List Nat
  | [] => []
  | b :: q => (c * b) :: scaleN c q

def addN : List Nat → List Nat → List Nat
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addN p q

def mulN : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: p, q => addN (scaleN a q) (0 :: mulN p q)

def powN (p : List Nat) : Nat → List Nat
  | 0 => [1]
  | n + 1 => mulN (powN p n) p

def leN : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: q => Nat.ble a b && leN p q

theorem hN_const (T : R) (c : Nat) : hN K T [c] = cN K c := by
  show K.add (cN K c) (K.mul T K.zero) = cN K c
  generalize cN K c = a; lib_ring

theorem hN_scale (T : R) (c : Nat) : ∀ q, hN K T (scaleN c q) = K.mul (cN K c) (hN K T q)
  | [] => by show K.zero = K.mul (cN K c) K.zero; generalize cN K c = a; lib_ring
  | b :: q => by
    show K.add (cN K (c * b)) (K.mul T (hN K T (scaleN c q))) = K.mul (cN K c) (K.add (cN K b) (K.mul T (hN K T q)))
    rw [hN_scale T c q, SU2CharExp.cN_mul K c b]
    generalize cN K c = a; generalize cN K b = e; generalize hN K T q = h; lib_ring

theorem hN_add (T : R) : ∀ p q, hN K T (addN p q) = K.add (hN K T p) (hN K T q)
  | [], q => by show hN K T q = K.add K.zero (hN K T q); generalize hN K T q = h; lib_ring
  | a :: p, [] => by
    show hN K T (a :: p) = K.add (hN K T (a :: p)) K.zero; generalize hN K T (a :: p) = h; lib_ring
  | a :: p, b :: q => by
    show K.add (cN K (a + b)) (K.mul T (hN K T (addN p q)))
      = K.add (K.add (cN K a) (K.mul T (hN K T p))) (K.add (cN K b) (K.mul T (hN K T q)))
    rw [hN_add T p q, SU2Char.cN_add K a b]
    generalize cN K a = x; generalize cN K b = y; generalize hN K T p = hp; generalize hN K T q = hq; lib_ring

theorem hN_mul (T : R) : ∀ p q, hN K T (mulN p q) = K.mul (hN K T p) (hN K T q)
  | [], q => by show K.zero = K.mul K.zero (hN K T q); generalize hN K T q = h; lib_ring
  | a :: p, q => by
    show hN K T (addN (scaleN a q) (0 :: mulN p q)) = K.mul (K.add (cN K a) (K.mul T (hN K T p))) (hN K T q)
    rw [hN_add K, hN_scale K]
    show K.add (K.mul (cN K a) (hN K T q)) (K.add K.zero (K.mul T (hN K T (mulN p q)))) = _
    rw [hN_mul T p q]
    generalize cN K a = x; generalize hN K T p = hp; generalize hN K T q = hq; lib_ring

theorem hN_pow (T : R) (p : List Nat) : ∀ n, pwR K (hN K T p) n = hN K T (powN p n)
  | 0 => by
    show K.one = K.add (cN K 1) (K.mul T K.zero)
    rw [SU2CharExp.cN_one K]; lib_ring
  | n + 1 => by
    show K.mul (pwR K (hN K T p) n) (hN K T p) = hN K T (mulN (powN p n) p)
    rw [hN_mul K, hN_pow T p n]

theorem hN_le (h1 : O.le K.zero K.one) (T : R) (hT : O.le K.zero T) : ∀ p q, leN p q = true → O.le (hN K T p) (hN K T q)
  | [], q, _ => hN_nn K O h1 T hT q
  | _ :: _, [], h => Bool.noConfusion h
  | a :: p, b :: q, h => by
    have ha := Nat.le_of_ble_eq_true (PairCells.band_l _ _ h)
    have hp := hN_le h1 T hT p q (PairCells.band_r _ _ h)
    show O.le (K.add (cN K a) (K.mul T (hN K T p))) (K.add (cN K b) (K.mul T (hN K T q)))
    exact O.add_le_add _ _ _ _ (SU2CharExp.cN_mono K O h1 _ _ ha) (N0CellC.mul_le_l K O _ _ _ hT hp)

theorem le_slack (a b c : R) (hc : O.le K.zero c) (h : b = K.add a c) : O.le a b := by
  rw [h]
  have := O.add_le_add _ _ _ _ (O.le_refl a) hc
  rw [show K.add a K.zero = a by lib_ring] at this; exact this

theorem pwR_pw (y : R) : ∀ n, pwR K y n = LibRing.pw K y n
  | 0 => rfl
  | n + 1 => by
    show K.mul (pwR K y n) y = K.mul (LibRing.pw K y n) y
    rw [pwR_pw y n]

theorem pw_up (h1 : O.le K.zero K.one) (z : R) (hz : O.le K.one z) (a : Nat) : ∀ j, O.le (pwR K z a) (pwR K z (a + j))
  | 0 => O.le_refl _
  | j + 1 => by
    have ih := pw_up h1 z hz a j
    have p0 : O.le K.zero (pwR K z (a + j)) := ThetaDup5.pw_nn K O z (O.le_trans _ _ _ h1 hz) h1 (a + j)
    have m := N0CellC.mul_le_l K O _ _ _ p0 hz
    show O.le (pwR K z a) (K.mul (pwR K z (a + j)) z)
    exact O.le_trans _ _ _ ih (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by generalize pwR K z (a + j) = w; lib_ring)) m)

theorem pw_base (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hab : O.le a b) : ∀ k, O.le (pwR K a k) (pwR K b k)
  | 0 => O.le_refl _
  | k + 1 => N0Core.mul_le2 K O _ _ _ _ (ThetaDup5.pw_nn K O a ha h1 k) ha (pw_base h1 a b ha hab k) hab

/-- d(2k+1) ≤ (d+1)·ϑ₃(z) when 1 − z ≤ w and (d+1)k²·w ≤ 1 -/
theorem th_q (h1 : O.le K.zero K.one) (z w : R) (hz0 : O.le K.zero z) (hz1 : O.le z K.one)
    (hw : O.le (K.add K.one (K.neg z)) w) (k N d : Nat) (hk : k ≤ N)
    (hc : O.le (K.mul (cN K ((d + 1) * (k * k))) w) K.one) :
    O.le (cN K (d * (2 * k + 1))) (K.mul (cN K (d + 1)) (th3 K z N)) := by
  have t := N0Band.th3_low_gap K O h1 z hz0 hz1 w hw k N hk
  have m := N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 (d + 1)) t
  have g : O.le (cN K d) (K.add (cN K (d + 1)) (K.neg (K.mul (cN K ((d + 1) * (k * k))) w))) := by
    apply ThetaLow.le_of_sub K O
    refine O.le_trans _ _ _ (AltSum.le_sub K O _ _ hc) (N0Close.le_eq K O _ _ ?_)
    generalize K.mul (cN K ((d + 1) * (k * k))) w = q
    rw [SU2Char.cN_add K d 1, SU2CharExp.cN_one K]
    generalize cN K d = e; lib_ring
  have g2 := N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 (2 * k + 1)) g
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ g2 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) m))
  · rw [SU2CharExp.cN_mul K d]; generalize cN K d = e; generalize cN K (2 * k + 1) = f; lib_ring
  · rw [SU2CharExp.cN_mul K (d + 1) (k * k)]
    generalize cN K (d + 1) = e; generalize cN K (2 * k + 1) = f; generalize cN K (k * k) = q; lib_ring

theorem oddSqN_mono (a : Nat) : ∀ j, N0CellB.oddSqN a ≤ N0CellB.oddSqN (a + j)
  | 0 => Nat.le_refl _
  | j + 1 => Nat.le_trans (oddSqN_mono a j) (Nat.le_add_right _ _)

theorem oddSq3 : ∀ M, 3 * N0CellB.oddSqN M = (M + 1) * (2 * M + 1) * (2 * M + 3)
  | 0 => rfl
  | M + 1 => by
    show 3 * (N0CellB.oddSqN M + (2 * M + 3) * (2 * M + 3)) = (M + 1 + 1) * (2 * (M + 1) + 1) * (2 * (M + 1) + 3)
    rw [show 3 * (N0CellB.oddSqN M + (2 * M + 3) * (2 * M + 3)) = 3 * N0CellB.oddSqN M + 3 * ((2 * M + 3) * (2 * M + 3)) by
      generalize N0CellB.oddSqN M = q; lib_nat, oddSq3 M]
    lib_nat

/-- one slack term in the window 3m ≤ M < 5m -/
theorem wl_win (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (m M : Nat)
    (hM0 : 3 * m ≤ M) (hM1 : M + 1 ≤ 5 * m)
    (hA : O.le (K.mul (cN K (64 * m * m)) (K.add K.one (K.neg x))) K.one) :
    O.le (K.mul (cN K (3 * m + 1)) (K.mul (K.add K.one (K.neg x)) (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))
        (cN K (N0CellB.oddSqN (3 * m))))))
      (K.mul (cN K 2) (GaussVar2.wl K x M)) := by
  have nn := SU2CharExp.cN_nn K O h1
  have u0 := AltSum.le_sub K O _ _ hx1
  have w := N0WLow.wl_low K O h1 x hx0 hx1 M
  have hq : 2 * (M * M + 2 * M) ≤ 64 * m * m := by
    have p := Nat.mul_le_mul hM1 hM1
    have e1 : 2 * (M * M + 2 * M) + 2 = 2 * ((M + 1) * (M + 1)) := by lib_nat
    have e2 : 64 * m * m = 2 * (5 * m * (5 * m)) + 14 * m * m := by lib_nat
    have : 2 * (M * M + 2 * M) + 2 ≤ 64 * m * m := by
      rw [e1, e2]; exact Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) p) (Nat.le_add_right _ _)
    exact Nat.le_trans (Nat.le_add_right _ 2) this
  have hg : O.le K.one (K.mul (cN K 2) (K.add K.one (K.neg (K.mul (cN K (M * M + 2 * M)) (K.add K.one (K.neg x)))))) := by
    have c := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ hq) u0
    have c3 := O.le_trans _ _ _ c hA
    apply ThetaLow.le_of_sub K O
    refine O.le_trans _ _ _ (AltSum.le_sub K O _ _ c3) (N0Close.le_eq K O _ _ ?_)
    rw [SU2CharExp.cN_mul K 2]
    generalize cN K (M * M + 2 * M) = q; generalize K.add K.one (K.neg x) = u; unfold SU2Char.cN; lib_ring
  have hc : O.le (cN K (3 * m + 1)) (cN K (M + 1)) := SU2CharExp.cN_mono K O h1 _ _ (Nat.succ_le_succ hM0)
  have ho : O.le (cN K (N0CellB.oddSqN (3 * m))) (GaussVar2.oddSq K M) := by
    obtain ⟨j, hj⟩ := Nat.le.dest hM0
    rw [← N0CellB.cN_oddSq K M, ← hj]
    exact SU2CharExp.cN_mono K O h1 _ _ (oddSqN_mono (3 * m) j)
  have huv : O.le (K.add K.one (K.neg x)) (K.add K.one (K.neg (K.mul x x))) := by
    apply ThetaLow.le_of_sub K O
    exact O.le_trans _ _ _ (AltSum.le_sub K O _ _ (N0CellC.sq_le K O x hx0 hx1)) (N0Close.le_eq K O _ _ (by lib_ring))
  have s1 := N0Core.mul_le2 K O _ _ _ _ h1 (nn _) hg ho
  have s2 := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ u0 u0) (O.mul_nonneg _ _ h1 (nn _))
    (O.le_refl (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))) s1
  have s3 := N0Core.mul_le2 K O _ _ _ _ u0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ u0 u0) (O.mul_nonneg _ _ h1 (nn _))) huv s2
  have s4 := N0Core.mul_le2 K O _ _ _ _ (nn _)
    (O.mul_nonneg _ _ u0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ u0 u0) (O.mul_nonneg _ _ h1 (nn _)))) hc s3
  have w2 := N0CellC.mul_le_l K O _ _ _ (nn 2) w
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s4 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) w2))
  · generalize cN K (3 * m + 1) = a; generalize K.add K.one (K.neg x) = u
    generalize cN K (N0CellB.oddSqN (3 * m)) = o; lib_ring
  · generalize cN K (M + 1) = a; generalize GaussVar2.oddSq K M = o; generalize cN K 2 = c
    generalize K.add K.one (K.neg (K.mul (cN K (M * M + 2 * M)) (K.add K.one (K.neg x)))) = g
    generalize K.add K.one (K.neg (K.mul x x)) = v; generalize K.add K.one (K.neg x) = u; lib_ring

theorem W_sum (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (L : R) (a : Nat) : ∀ n,
    (∀ i, i < n → O.le L (K.mul (cN K 2) (GaussVar2.wl K x (a + i)))) →
    O.le (K.mul (cN K n) L) (K.mul (cN K 2) (GaussVar2.W K x (a + n)))
  | 0, _ => by
    show O.le (K.mul K.zero L) (K.mul (cN K 2) (GaussVar2.W K x a))
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring))
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (N0WLow.W_nn K O h1 x hx0 hx1 a))
  | n + 1, h => by
    have ih := W_sum h1 x hx0 hx1 L a n (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    have s := O.add_le_add _ _ _ _ ih hn
    show O.le (K.mul (cN K (n + 1)) L) (K.mul (cN K 2) (K.add (GaussVar2.W K x (a + n)) (GaussVar2.wl K x (a + n))))
    rw [SU2Char.cN_add K n 1, SU2CharExp.cN_one K]
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · generalize cN K n = c; lib_ring
    · generalize cN K 2 = c; lib_ring

theorem W_low (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (m N : Nat) (hN : 5 * m ≤ N)
    (hA : O.le (K.mul (cN K (64 * m * m)) (K.add K.one (K.neg x))) K.one) :
    O.le (K.mul (cN K (2 * m)) (K.mul (cN K (3 * m + 1)) (K.mul (K.add K.one (K.neg x))
        (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (cN K (N0CellB.oddSqN (3 * m)))))))
      (K.mul (cN K 2) (GaussVar2.W K x N)) := by
  have hs := W_sum K O h1 x hx0 hx1 _ (3 * m) (2 * m) (fun i hi => wl_win K O h1 x hx0 hx1 m (3 * m + i)
    (Nat.le_add_right _ _) (by
      have : 3 * m + i + 1 ≤ 3 * m + 2 * m := Nat.add_le_add_left hi (3 * m)
      rw [show 3 * m + 2 * m = 5 * m by lib_nat] at this; exact this) hA)
  obtain ⟨r, hr⟩ := Nat.le.dest hN
  have hm := N0WLow.W_mono K O h1 x hx0 hx1 (3 * m + 2 * m) r
  rw [show 3 * m + 2 * m + r = N by rw [show 3 * m + 2 * m = 5 * m by lib_nat]; exact hr] at hm
  exact O.le_trans _ _ _ hs (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 2) hm)

/-- the truncation of band m -/
def Jb (m : Nat) : Nat := 512 * ((m + 1) * (m + 1) * (m + 1))

def Nb (m : Nat) : Nat := 2 * Jb m + 1

theorem five_le (m : Nat) : 5 * m ≤ Nb m := by
  have h1 : m ≤ (m + 1) * (m + 1) * (m + 1) := by lib_nat_le
  have h2 := Nat.mul_le_mul (Nat.le_refl 5) h1
  have h3 : 5 * ((m + 1) * (m + 1) * (m + 1)) ≤ Nb m := by
    unfold Nb Jb; generalize (m + 1) * (m + 1) * (m + 1) = y; lib_nat_le
  exact Nat.le_trans h2 h3

theorem aux2 (y : Nat) : y ≤ 2 * y + 1 + 1 := by lib_nat_le

theorem n31 (m : Nat) : 31 ≤ Nb m + 1 := by
  have hX : 1 ≤ (m + 1) * (m + 1) * (m + 1) :=
    N0CellD.one_le_mulN _ _ (N0CellD.one_le_mulN _ _ (Nat.succ_pos m) (Nat.succ_pos m)) (Nat.succ_pos m)
  unfold Nb Jb
  exact Nat.le_trans (Nat.le_trans (show 31 ≤ 512 * 1 by decide) (Nat.mul_le_mul (Nat.le_refl 512) hX))
    (aux2 _)

/-- the theta factors of the band bound -/
def TL (m : Nat) : R :=
  K.mul (K.mul (cN K (3 * (2 * (4 * m) + 1))) (K.mul (cN K (3 * (2 * (2 * m) + 1))) (cN K (3 * (2 * (2 * m) + 1)))))
    (K.mul (K.mul (cN K (7 * (2 * m + 1))) (cN K (7 * (2 * m + 1)))) (K.mul (cN K (7 * (2 * m + 1))) (cN K (7 * (2 * m + 1)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem poly_core (h1 : O.le K.zero K.one) (m : Nat) (hm : 9 ≤ m) :
    O.le (K.mul (cN K 12582912) (pwR K (cN K (64 * (m + 1) * (m + 1))) 4))
      (K.mul (TL K m) (K.mul (cN K (2 * m)) (K.mul (cN K (3 * m + 1)) (cN K ((3 * m + 1) * (2 * (3 * m) + 1) * (2 * (3 * m) + 3)))))) := by
  obtain ⟨t, rfl⟩ := Nat.le.dest hm
  have f1 : cN K (3 * (2 * (4 * (9 + t)) + 1)) = hN K (cN K t) [219, 24] := by
    show _ = (K.add (cN K 219) (K.mul (cN K t) (K.add (cN K 24) (K.mul (cN K t) K.zero))))
    repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN; ring_z
  have f2 : cN K (3 * (2 * (2 * (9 + t)) + 1)) = hN K (cN K t) [111, 12] := by
    show _ = (K.add (cN K 111) (K.mul (cN K t) (K.add (cN K 12) (K.mul (cN K t) K.zero))))
    repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN; ring_z
  have f3 : cN K (7 * (2 * (9 + t) + 1)) = hN K (cN K t) [133, 14] := by
    show _ = (K.add (cN K 133) (K.mul (cN K t) (K.add (cN K 14) (K.mul (cN K t) K.zero))))
    repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN; ring_z
  have f4 : cN K (2 * (9 + t)) = hN K (cN K t) [18, 2] := by
    show _ = (K.add (cN K 18) (K.mul (cN K t) (K.add (cN K 2) (K.mul (cN K t) K.zero))))
    repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN; ring_z
  have f5 : cN K (3 * (9 + t) + 1) = hN K (cN K t) [28, 3] := by
    show _ = (K.add (cN K 28) (K.mul (cN K t) (K.add (cN K 3) (K.mul (cN K t) K.zero))))
    repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN; ring_z
  have f6 : cN K (2 * (3 * (9 + t)) + 1) = hN K (cN K t) [55, 6] := by
    show _ = (K.add (cN K 55) (K.mul (cN K t) (K.add (cN K 6) (K.mul (cN K t) K.zero))))
    repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN; ring_z
  have f7 : cN K (2 * (3 * (9 + t)) + 3) = hN K (cN K t) [57, 6] := by
    show _ = (K.add (cN K 57) (K.mul (cN K t) (K.add (cN K 6) (K.mul (cN K t) K.zero))))
    repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN; ring_z
  have f8 : cN K (64 * (9 + t + 1) * (9 + t + 1)) = hN K (cN K t) [6400, 1280, 64] := by
    show _ = (K.add (cN K 6400) (K.mul (cN K t) (K.add (cN K 1280) (K.mul (cN K t) (K.add (cN K 64) (K.mul (cN K t) K.zero))))))
    repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN; ring_z
  unfold TL
  rw [SU2CharExp.cN_mul K ((3 * (9 + t) + 1) * (2 * (3 * (9 + t)) + 1)) (2 * (3 * (9 + t)) + 3),
    SU2CharExp.cN_mul K (3 * (9 + t) + 1) (2 * (3 * (9 + t)) + 1),
    f1, f2, f3, f4, f6, f7, f5, f8, hN_pow K, ← hN_const K (cN K t) 12582912]
  repeat rw [← hN_mul K]
  exact hN_le K O h1 (cN K t) (SU2CharExp.cN_nn K O h1 t) _ _ (by decide +kernel)

theorem poly_band (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m : Nat) (hm : 9 ≤ m) :
    O.le (K.mul (cN K 4194304) (pwR K (cN K (64 * (m + 1) * (m + 1))) 4))
      (K.mul (TL K m) (K.mul (cN K (2 * m)) (K.mul (cN K (3 * m + 1)) (cN K (N0CellB.oddSqN (3 * m)))))) := by
  have c3 := N0CellD.one_le_cN K O h1 3 (by decide)
  apply O.pos_cancel _ _ (cN K 3) (O.le_trans _ _ _ h1 c3) (N0CellD.ne_of_one_le K O h1 h10 _ c3)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (poly_core K O h1 m hm) (N0Close.le_eq K O _ _ ?_))
  · generalize pwR K (cN K (64 * (m + 1) * (m + 1))) 4 = Y; unfold SU2Char.cN; ring_z
  · rw [← oddSq3 (3 * m), SU2CharExp.cN_mul K 3]
    generalize TL K m = T; generalize cN K (2 * m) = a; generalize cN K (3 * m + 1) = b
    generalize cN K (N0CellB.oddSqN (3 * m)) = o; generalize cN K 3 = c; lib_ring

set_option maxRecDepth 20000 in
theorem poly_eta (h1 : O.le K.zero K.one) (m : Nat) :
    O.le (K.mul (cN K 177) (cN K (N0CellC.cE (Nb m)))) (pwR K (cN K (16 * (m + 1))) 31) := by
  have ea : cN K (2 * Nb m + 1) = hN K (cN K m) [2051, 6144, 6144, 2048] := by
    show _ = (K.add (cN K 2051) (K.mul (cN K m) (K.add (cN K 6144) (K.mul (cN K m) (K.add (cN K 6144) (K.mul (cN K m) (K.add (cN K 2048) (K.mul (cN K m) K.zero))))))))
    unfold Nb Jb
    repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN
    ring_z
  have eM : cN K (ThetaDErr2.Mn (Nb m)) = hN K (cN K m) [2162192402, 19415519232, 77529698304, 180682256384, 270803140608, 270671020032, 180403306496, 77309411328, 19327352832, 2147483648] := by
    show _ = (K.add (cN K 2162192402) (K.mul (cN K m) (K.add (cN K 19415519232) (K.mul (cN K m) (K.add (cN K 77529698304) (K.mul (cN K m) (K.add (cN K 180682256384) (K.mul (cN K m) (K.add (cN K 270803140608) (K.mul (cN K m) (K.add (cN K 270671020032) (K.mul (cN K m) (K.add (cN K 180403306496) (K.mul (cN K m) (K.add (cN K 77309411328) (K.mul (cN K m) (K.add (cN K 19327352832) (K.mul (cN K m) (K.add (cN K 2147483648) (K.mul (cN K m) K.zero))))))))))))))))))))
    unfold ThetaDErr2.Mn Nb Jb
    repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
    unfold SU2Char.cN
    ring_z
  have e16 : cN K (16 * (m + 1)) = hN K (cN K m) [16, 16] := by
    show _ = K.add (cN K 16) (K.mul (cN K m) (K.add (cN K 16) (K.mul (cN K m) K.zero)))
    rw [SU2CharExp.cN_mul K 16, SU2Char.cN_add K m 1, SU2CharExp.cN_one K]
    generalize cN K 16 = a; generalize cN K m = z; lib_ring
  rw [N0CellC.cE_eq K, ← N0CellC.cN2 K, ea, eM, e16, hN_pow K, ← hN_const K (cN K m) 2, ← hN_const K (cN K m) 177]
  repeat rw [← hN_mul K]
  exact hN_le K O h1 (cN K m) (SU2CharExp.cN_nn K O h1 m) _ _ (by decide +kernel)

theorem poly_tail (h1 : O.le K.zero K.one) (m : Nat) :
    O.le (cN K (64 * (m + 1) * (m + 1))) (cN K (4 * Jb m + 3)) := by
  apply le_slack K O _ _ _ (hN_nn K O h1 (cN K m) (SU2CharExp.cN_nn K O h1 m) [1987, 6016, 6080, 2048])
  show _ = K.add _ (K.add (cN K 1987) (K.mul (cN K m) (K.add (cN K 6016) (K.mul (cN K m) (K.add (cN K 6080) (K.mul (cN K m) (K.add (cN K 2048) (K.mul (cN K m) K.zero))))))))
  unfold Jb
  repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
  unfold SU2Char.cN
  ring_z

set_option maxHeartbeats 0 in
/-- the box error at N = Nb m -/
theorem eta_le (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (m : Nat)
    (hB : O.le K.one (K.mul (cN K (64 * (m + 1) * (m + 1))) (K.add K.one (K.neg x)))) :
    O.le (K.mul (cN K 177) (K.mul (cN K (N0CellC.cE (Nb m))) (pwR K x ((Nb m + 1) * (Nb m + 1))))) K.one := by
  have nn := SU2CharExp.cN_nn K O h1
  have u0 := AltSum.le_sub K O _ _ hx1
  have sd := N0Box.sq_decay K O h1 x hx0 hx1 (Nb m + 1)
  -- the base 1 + n·u ≥ 16(m+1)
  have hb : O.le (cN K (16 * (m + 1))) (K.add K.one (K.mul (cN K (Nb m + 1)) (K.add K.one (K.neg x)))) := by
    have a := N0CellC.mul_le_l K O _ _ _ (nn (16 * (m + 1))) hB
    have b : O.le (K.mul (cN K (16 * (m + 1))) (K.mul (cN K (64 * (m + 1) * (m + 1))) (K.add K.one (K.neg x))))
        (K.add K.one (K.mul (cN K (Nb m + 1)) (K.add K.one (K.neg x)))) := by
      apply le_slack K O _ _ (K.add K.one (K.mul (cN K 2) (K.add K.one (K.neg x))))
        (by have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (nn 2) u0); rw [K.zero_add] at this; exact this)
      unfold Nb Jb
      repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
      unfold SU2Char.cN
      ring_z
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by generalize cN K (16 * (m + 1)) = c; lib_ring)) (O.le_trans _ _ _ a b)
  have hb1 : O.le K.one (K.add K.one (K.mul (cN K (Nb m + 1)) (K.add K.one (K.neg x)))) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) (O.mul_nonneg _ _ (nn (Nb m + 1)) u0)
    rw [show K.add K.one K.zero = K.one by lib_ring] at this; exact this
  obtain ⟨r, hr⟩ := Nat.le.dest (n31 m)
  have p1 := pw_up K O h1 _ hb1 31 r
  rw [hr] at p1
  have p2 := pw_base K O h1 _ _ (nn _) hb 31
  have pe := poly_eta K O h1 m
  have big := O.le_trans _ _ _ pe (O.le_trans _ _ _ p2 p1)
  have px := ThetaDup5.pw_nn K O x hx0 h1 ((Nb m + 1) * (Nb m + 1))
  have m2 := O.mul_le_mul_right _ _ _ big px
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m2 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) sd))
  · generalize cN K (N0CellC.cE (Nb m)) = e; generalize pwR K x ((Nb m + 1) * (Nb m + 1)) = X; generalize cN K 177 = c; lib_ring
  · generalize pwR K x ((Nb m + 1) * (Nb m + 1)) = X
    generalize pwR K (K.add K.one (K.mul (cN K (Nb m + 1)) (K.add K.one (K.neg x)))) (Nb m + 1) = P; lib_ring

set_option maxHeartbeats 0 in
/-- **one band ⇒ core2** -/
theorem band_core2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (m : Nat) (hm : 9 ≤ m)
    (hA : O.le (K.mul (cN K (64 * m * m)) (K.add K.one (K.neg x))) K.one)
    (hB : O.le K.one (K.mul (cN K (64 * (m + 1) * (m + 1))) (K.add K.one (K.neg x)))) :
    N0Core.core2P K O x (Nb m) := by
  have nn := SU2CharExp.cN_nn K O h1
  have u0 := AltSum.le_sub K O _ _ hx1
  have q2 := sq_unit K O x hx0 hx1
  have q4 := sq_unit K O _ q2.1 q2.2
  have q8 := sq_unit K O _ q4.1 q4.2
  have h5 := five_le m
  have hk4 : 4 * m ≤ Nb m := Nat.le_trans (Nat.mul_le_mul (by decide : 4 ≤ 5) (Nat.le_refl m)) h5
  have hk2 : 2 * m ≤ Nb m := Nat.le_trans (Nat.mul_le_mul (by decide : 2 ≤ 5) (Nat.le_refl m)) h5
  have hk1 : m ≤ Nb m := Nat.le_trans (by lib_nat_le : m ≤ 5 * m) h5
  have tA := th_q K O h1 x (K.add K.one (K.neg x)) hx0 hx1 (O.le_refl _) (4 * m) (Nb m) 3 hk4 (by
    rw [show (3 + 1) * (4 * m * (4 * m)) = 64 * m * m by lib_nat]; exact hA)
  have tB := th_q K O h1 _ (K.mul (cN K 4) (K.add K.one (K.neg x))) q4.1 q4.2 (N0Band.gap4 K O x hx0 hx1) (2 * m) (Nb m) 3 hk2 (by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) hA
    rw [show (3 + 1) * (2 * m * (2 * m)) = 16 * (m * m) by lib_nat, show 64 * m * m = 64 * (m * m) by lib_nat,
      SU2CharExp.cN_mul K 16, SU2CharExp.cN_mul K 64]
    generalize cN K (m * m) = q; generalize K.add K.one (K.neg x) = u; unfold SU2Char.cN; lib_ring)
  have tC := th_q K O h1 _ (K.mul (cN K 8) (K.add K.one (K.neg x))) q8.1 q8.2 (N0Band.gap8 K O x hx0 hx1) m (Nb m) 7 hk1 (by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) hA
    rw [show (7 + 1) * (m * m) = 8 * (m * m) by lib_nat, show 64 * m * m = 64 * (m * m) by lib_nat,
      SU2CharExp.cN_mul K 8, SU2CharExp.cN_mul K 64]
    generalize cN K (m * m) = q; generalize K.add K.one (K.neg x) = u; unfold SU2Char.cN; lib_ring)
  have hW := W_low K O h1 x hx0 hx1 m (Nb m) h5 hA
  have huv : O.le (K.add K.one (K.neg x)) (K.add K.one (K.neg (K.mul x x))) := by
    apply ThetaLow.le_of_sub K O
    exact O.le_trans _ _ _ (AltSum.le_sub K O _ _ (N0CellC.sq_le K O x hx0 hx1)) (N0Close.le_eq K O _ _ (by lib_ring))
  -- products
  have p4 := N0Core.mul_le2 K O _ _ _ _ (nn _) (nn _) tB tB
  have p8a := N0Core.mul_le2 K O _ _ _ _ (nn _) (nn _) tC tC
  have p8 := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ (nn _) (nn _)) (O.mul_nonneg _ _ (nn _) (nn _)) p8a p8a
  have pA := N0Core.mul_le2 K O _ _ _ _ (nn _) (O.mul_nonneg _ _ (nn _) (nn _)) tA p4
  have pT := N0Core.mul_le2 K O _ _ _ _ (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (nn _) (nn _)))
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn _) (nn _)) (O.mul_nonneg _ _ (nn _) (nn _))) pA p8
  have w0 : O.le K.zero (K.mul (cN K (2 * m)) (K.mul (cN K (3 * m + 1)) (K.mul (K.add K.one (K.neg x))
      (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (cN K (N0CellB.oddSqN (3 * m))))))) :=
    O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ u0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ u0 u0) (nn _))))
  have pwW := N0Core.mul_le2 K O _ _ _ _ w0 u0 hW huv
  have pAll := N0Core.mul_le2 K O _ _ _ _
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (nn _) (nn _)))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (nn _) (nn _)) (O.mul_nonneg _ _ (nn _) (nn _))))
    (O.mul_nonneg _ _ w0 u0) pT pwW
  -- Y·u⁴ ≥ 1
  have hY : O.le K.one (K.mul (pwR K (cN K (64 * (m + 1) * (m + 1))) 4)
      (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))))) := by
    have b := pw_base K O h1 K.one _ h1 hB 4
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b (N0Close.le_eq K O _ _ ?_))
    · rw [pwR_pw K]; lib_ring
    · rw [pwR_pw K, pwR_pw K]
      generalize cN K (64 * (m + 1) * (m + 1)) = c; generalize K.add K.one (K.neg x) = u; lib_ring
  have hP := poly_band K O h1 h10 m hm
  have hP2 := O.mul_le_mul_right _ _ _ hP
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ u0 u0) (O.mul_nonneg _ _ u0 u0))
  have c42 := N0CellC.le_mul_ge1 K O (cN K 4194304)
    (K.mul (pwR K (cN K (64 * (m + 1) * (m + 1))) 4)
      (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))))
    (nn _) hY
  -- 4194304 ≤ 524288 · P
  have hmain := O.le_trans _ _ _ c42 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by
      generalize pwR K (cN K (64 * (m + 1) * (m + 1))) 4 = Y; generalize K.add K.one (K.neg x) = u
      generalize cN K 4194304 = c; lib_ring)) (O.le_trans _ _ _ hP2
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by
      unfold TL
      generalize K.add K.one (K.neg x) = u
      generalize cN K (3 * (2 * (4 * m) + 1)) = a1; generalize cN K (3 * (2 * (2 * m) + 1)) = a4
      generalize cN K (7 * (2 * m + 1)) = a8; generalize cN K (2 * m) = b; generalize cN K (3 * m + 1) = c
      generalize cN K (N0CellB.oddSqN (3 * m)) = o; lib_ring)) pAll)))
  have he := eta_le K O h1 x hx0 hx1 m hB
  have hη0 : O.le K.zero (K.mul (cN K (N0CellC.cE (Nb m))) (pwR K x ((Nb m + 1) * (Nb m + 1)))) :=
    O.mul_nonneg _ _ (nn _) (ThetaDup5.pw_nn K O x hx0 h1 _)
  have hη : O.le (K.mul (cN K (N0CellC.cE (Nb m))) (pwR K x ((Nb m + 1) * (Nb m + 1)))) K.one := by
    have := N0CellC.le_mul_ge1 K O _ (cN K 177) hη0 (N0CellD.one_le_cN K O h1 177 (by decide))
    refine O.le_trans _ _ _ this (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) he)
    generalize K.mul (cN K (N0CellC.cE (Nb m))) (pwR K x ((Nb m + 1) * (Nb m + 1))) = e; generalize cN K 177 = c; lib_ring
  apply N0CellC.core2_of K O h1 x hx0 hx1 (Nb m) hη
  -- 6 + v + 177η ≤ 8 ≤ P
  have hv1 : O.le (K.add K.one (K.neg (K.mul x x))) K.one := by
    apply ThetaLow.le_of_sub K O
    exact O.le_trans _ _ _ q2.1 (N0Close.le_eq K O _ _ (by lib_ring))
  have s8 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.le_refl (cN K 6)) hv1) he
  have c8 := SU2CharExp.cN_nn K O h1 524288
  have c8' := N0CellD.one_le_cN K O h1 524288 (by decide)
  refine O.le_trans _ _ _ s8 (O.le_trans _ _ _ (N0Close.le_eq K O _ (cN K 8) (by unfold SU2Char.cN; ring_z)) ?_)
  apply O.pos_cancel _ _ (cN K 524288) c8 (N0CellD.ne_of_one_le K O h1 h10 _ c8')
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ hmain (N0Close.le_eq K O _ _ ?_))
  · unfold SU2Char.cN; ring_z
  · generalize th3 K x (Nb m) = A; generalize th3 K (K.mul (K.mul x x) (K.mul x x)) (Nb m) = A4
    generalize th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) (Nb m) = A8
    generalize GaussVar2.W K x (Nb m) = W; generalize K.add K.one (K.neg (K.mul x x)) = v
    unfold SU2Char.cN; ring_z

/-- **one band ⇒ every truncation from Jb m on is ≥ 0** -/
theorem band_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (m : Nat) (hm : 9 ≤ m)
    (hA : O.le (K.mul (cN K (64 * m * m)) (K.add K.one (K.neg x))) K.one)
    (hB : O.le K.one (K.mul (cN K (64 * (m + 1) * (m + 1))) (K.add K.one (K.neg x)))) :
    ∀ d, O.le K.zero (N0Split.sumT K x (Jb m + d)) := by
  have nn := SU2CharExp.cN_nn K O h1
  have u0 := AltSum.le_sub K O _ _ hx1
  have h2 := band_core2 K O h1 h10 x hx0 hx1 m hm hA hB
  have huv : O.le (K.add K.one (K.neg x)) (K.add K.one (K.neg (K.mul x x))) := by
    apply ThetaLow.le_of_sub K O
    exact O.le_trans _ _ _ (AltSum.le_sub K O _ _ (N0CellC.sq_le K O x hx0 hx1)) (N0Close.le_eq K O _ _ (by lib_ring))
  have hv : K.add K.one (K.neg (K.mul x x)) ≠ K.zero := by
    intro e
    rw [e] at huv
    have a := N0CellC.mul_le_l K O _ _ _ (nn (64 * (m + 1) * (m + 1))) huv
    have f : O.le K.one K.zero := O.le_trans _ _ _ hB (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ (by
      generalize cN K (64 * (m + 1) * (m + 1)) = c; lib_ring)))
    exact h10 (O.le_antisymm _ _ f h1)
  have c0 := N0Core.n0_pos2 K O h1 x hx0 hx1 (Jb m) h2 hv (N0CellE.sc_ne K O h1 h10 x hx0 hx1 _)
  -- tail: (J+2) x^{4J+3} ≤ J+1
  have pi := N0Box.pw_inv K O h1 x hx0 hx1 (4 * Jb m + 3)
  have hnu : O.le K.one (K.mul (cN K (4 * Jb m + 3)) (K.add K.one (K.neg x))) :=
    O.le_trans _ _ _ hB (O.mul_le_mul_right _ _ _ (poly_tail K O h1 m) u0)
  have hJ : O.le (K.mul (cN K (Jb m + 2)) (pwR K x (4 * Jb m + 3))) (cN K (Jb m + 1)) := by
    have X0 := ThetaDup5.pw_nn K O x hx0 h1 (4 * Jb m + 3)
    have cJ := N0CellD.one_le_cN K O h1 (Jb m + 1) (Nat.succ_pos _)
    have a1 := N0CellC.le_mul_ge1 K O _ _ X0 hnu
    have a2 := N0CellC.le_mul_ge1 K O _ _ (O.le_trans _ _ _ X0 a1) cJ
    have s := O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K (Jb m + 1)) (pwR K x (4 * Jb m + 3)))) (O.le_trans _ _ _ a1 a2)
    have t := N0CellC.mul_le_l K O _ _ _ (nn (Jb m + 1)) pi
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
      (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))))
    · rw [SU2Char.cN_add K (Jb m) 2, SU2Char.cN_add K (Jb m) 1]
      generalize cN K (Jb m) = j; generalize pwR K x (4 * Jb m + 3) = X; unfold SU2Char.cN; lib_ring
    · generalize cN K (Jb m + 1) = j; generalize pwR K x (4 * Jb m + 3) = X
      generalize K.mul (cN K (4 * Jb m + 3)) (K.add K.one (K.neg x)) = q; lib_ring
    · generalize cN K (Jb m + 1) = j; lib_ring
  have hp : ∀ d, O.le K.zero (pairT K x (Jb m + d)) := fun d =>
    PairCover.pair_nn_of K O h1 x hx0 (Jb m + d) (PairCover.tail_step K O h1 h10 x hx0 hx1 (Jb m) d hJ)
  intro d
  exact O.le_trans _ _ _ c0 (PairCover.sumT_mono K O x (Jb m) hp d)

end N0BandM

#print axioms N0BandM.hN_nn
#print axioms N0BandM.hN_const
#print axioms N0BandM.hN_scale
#print axioms N0BandM.hN_add
#print axioms N0BandM.hN_mul
#print axioms N0BandM.hN_pow
#print axioms N0BandM.hN_le
#print axioms N0BandM.le_slack
#print axioms N0BandM.pwR_pw
#print axioms N0BandM.pw_up
#print axioms N0BandM.pw_base
#print axioms N0BandM.th_q
#print axioms N0BandM.oddSqN_mono
#print axioms N0BandM.oddSq3
#print axioms N0BandM.wl_win
#print axioms N0BandM.W_sum
#print axioms N0BandM.W_low
#print axioms N0BandM.five_le
#print axioms N0BandM.aux2
#print axioms N0BandM.n31
#print axioms N0BandM.poly_core
#print axioms N0BandM.poly_band
#print axioms N0BandM.poly_eta
#print axioms N0BandM.poly_tail
#print axioms N0BandM.eta_le
#print axioms N0BandM.band_core2
#print axioms N0BandM.band_all
