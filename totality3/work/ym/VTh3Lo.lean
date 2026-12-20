/-
  ym/VTh3Lo — T45, G78m 6f-A′-2c: a lower bound for ϑ₃: for 656/1000 ≤ y < 1 the box sums A_N(y) = Σ_{|c| ≤ N} y^(c²) satisfy
      3 ≤ A_N(y)²·(1 − y²)        for all large N                                  (the true value is 2π + …)
    blocks   1 + 2k·(t + t⁴ + t⁹ + t¹⁶) ≤ A_N(y),  t = y^(k²),  4k ≤ N
    small    656 ≤ 1000y ≤ 960: k = 1, kernel-checked cells
    large    1 − y ≤ 1/25: k with k²(1 − y) ∈ [0.071, 0.16], Bernoulli for t, kernel-checked cells
    th3_lo   **∃ M, ∀ N ≥ M, 3 ≤ A_N(y)²(1 − y²)**
  Lean 4 core only, no axioms.
-/
import ym.VMomBd
import ym.VBoxRec
import ym.ThetaBound3

namespace VTh3Lo

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def S4 (t : R) : R := K.add (K.add (K.add t (pwR K t 4)) (pwR K t 9)) (pwR K t 16)

theorem mono (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hab : O.le a b) : ∀ n, O.le (pwR K a n) (pwR K b n)
  | 0 => O.le_refl _
  | n + 1 => by
    have ih := mono h1 a b ha hab n
    have hb := O.le_trans _ _ _ ha hab
    have p := O.mul_le_mul_right _ _ _ ih ha
    have q := O.mul_le_mul_right _ _ _ hab (ThetaDup5.pw_nn K O b hb h1 n)
    rw [K.mul_comm a, K.mul_comm b] at q
    exact O.le_trans _ _ _ p q

theorem s4_mono (h1 : O.le K.zero K.one) (a b : R) (ha : O.le K.zero a) (hab : O.le a b) : O.le (S4 K a) (S4 K b) :=
  O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ hab (mono K O h1 a b ha hab 4)) (mono K O h1 a b ha hab 9)) (mono K O h1 a b ha hab 16)

theorem s4_nn (h1 : O.le K.zero K.one) (a : R) (ha : O.le K.zero a) : O.le K.zero (S4 K a) :=
  HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ ha (ThetaDup5.pw_nn K O a ha h1 4)) (ThetaDup5.pw_nn K O a ha h1 9)) (ThetaDup5.pw_nn K O a ha h1 16)

/-! ## blocks -/

theorem block (f : Nat → R) (a k : Nat) (h : ∀ t, t < k → O.le (f (a + k)) (f (a + 1 + t))) (h1 : O.le K.zero K.one) :
    O.le (K.add (AltDiff.tU K f a) (K.mul (K.mul (cN K 2) (cN K k)) (f (a + k)))) (AltDiff.tU K f (a + k)) := by
  rw [VBoxRec.tU_split]
  refine O.add_le_add _ _ _ _ (O.le_refl _) ?_
  have s : ∀ n, n ≤ k → O.le (K.mul (cN K n) (f (a + k))) (QBinom.sumN K (fun t => f (a + 1 + t)) n) := by
    intro n
    induction n with
    | zero => intro _; exact R2aAbs.leq K O _ _ (by show K.mul K.zero _ = K.zero; generalize f (a + k) = x; lib_ring)
    | succ n ih =>
      intro hn
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.add_le_add _ _ _ _ (ih (Nat.le_trans (Nat.le_succ n) hn)) (h n hn))
      show K.mul (K.add K.one (cN K n)) _ = _
      generalize f (a + k) = x
      generalize cN K n = m
      lib_ring
  have t := O.mul_le_mul_right _ _ _ (s k (Nat.le_refl k)) (ThetaDup5.two_nn K O h1)
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) (O.le_trans _ _ _ t (R2aAbs.leq K O _ _ (K.mul_comm _ _)))
  show K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (cN K k)) _ = K.mul _ (K.add K.one K.one)
  generalize f (a + k) = x
  generalize cN K k = m
  lib_ring

theorem blocks (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (k N : Nat) (hN : 4 * k ≤ N) :
    O.le (K.add K.one (K.mul (K.mul (cN K 2) (cN K k)) (S4 K (pwR K y (k * k))))) (AltDiff.tU K (fun c => pwR K y (c * c)) N) := by
  have b : ∀ j, O.le (K.add (AltDiff.tU K (fun c => pwR K y (c * c)) (j * k)) (K.mul (K.mul (cN K 2) (cN K k)) (pwR K (pwR K y (k * k)) ((j + 1) * (j + 1)))))
      (AltDiff.tU K (fun c => pwR K y (c * c)) ((j + 1) * k)) := by
    intro j
    have e : (j + 1) * k = j * k + k := by lib_nat
    have t := block K O (fun c => pwR K y (c * c)) (j * k) k (fun t ht => by
      have h : j * k + 1 + t ≤ j * k + k := by
        rw [show j * k + 1 + t = j * k + (t + 1) by lib_nat]
        exact Nat.add_le_add_left ht _
      exact ConeBound.pw_anti K O h1 y hy0 hy1 _ _ (Nat.mul_le_mul h h)) h1
    rw [e, ← GaussMom.pw_pow, show k * k * ((j + 1) * (j + 1)) = (j * k + k) * (j * k + k) by lib_nat]
    exact t
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  have b3 := b 3
  have z : AltDiff.tU K (fun c => pwR K y (c * c)) (0 * k) = K.one := by
    rw [show 0 * k = 0 by lib_nat]
    rfl
  rw [z] at b0
  have ⟨d, hd⟩ := VQChunk.le_ex hN
  have m := ThetaLow.tU_mono K O h1 (fun c => pwR K y (c * c)) (fun c => ThetaDup5.pw_nn K O y hy0 h1 _) (4 * k) d
  rw [← hd] at m
  refine O.le_trans _ _ _ ?_ m
  have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ b0 b1) (O.add_le_add _ _ _ _ b2 b3)
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ s) (R2aAbs.leq K O _ _ ?_)
  unfold S4
  show K.add (K.add (K.add (AltDiff.tU K (fun c => pwR K y (c * c)) ((0 + 1) * k)) (AltDiff.tU K (fun c => pwR K y (c * c)) (2 * k)))
      (K.add (AltDiff.tU K (fun c => pwR K y (c * c)) (3 * k)) (AltDiff.tU K (fun c => pwR K y (c * c)) (4 * k))))
    (K.neg (K.add (K.add (K.add K.one (K.mul (K.mul (cN K 2) (cN K k)) (K.mul K.one (pwR K y (k * k)))))
        (K.add (AltDiff.tU K (fun c => pwR K y (c * c)) ((0 + 1) * k)) (K.mul (K.mul (cN K 2) (cN K k)) (pwR K (pwR K y (k * k)) 4))))
      (K.add (K.add (AltDiff.tU K (fun c => pwR K y (c * c)) (2 * k)) (K.mul (K.mul (cN K 2) (cN K k)) (pwR K (pwR K y (k * k)) 9)))
        (K.add (AltDiff.tU K (fun c => pwR K y (c * c)) (3 * k)) (K.mul (K.mul (cN K 2) (cN K k)) (pwR K (pwR K y (k * k)) 16)))))) = _
  generalize AltDiff.tU K (fun c => pwR K y (c * c)) ((0 + 1) * k) = u1
  generalize AltDiff.tU K (fun c => pwR K y (c * c)) (2 * k) = u2
  generalize AltDiff.tU K (fun c => pwR K y (c * c)) (3 * k) = u3
  generalize AltDiff.tU K (fun c => pwR K y (c * c)) (4 * k) = u4
  generalize pwR K (pwR K y (k * k)) 4 = t4
  generalize pwR K (pwR K y (k * k)) 9 = t9
  generalize pwR K (pwR K y (k * k)) 16 = t16
  generalize pwR K y (k * k) = t
  generalize K.mul (cN K 2) (cN K k) = c
  lib_ring

/-! ## cells of width 1/1000 -/

def allOK (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | a, n + 1 => cond (f a) (allOK f (a + 1) n) false

theorem allOK_hd (f : Nat → Bool) (a n : Nat) (h : allOK f a (n + 1) = true) : f a = true ∧ allOK f (a + 1) n = true := by
  have h' : cond (f a) (allOK f (a + 1) n) false = true := h
  cases e : f a with
  | true => rw [e] at h'; exact ⟨rfl, h'⟩
  | false => rw [e] at h'; exact Bool.noConfusion h'

/-- a cell containing X -/
theorem find (f : Nat → Bool) (P : Prop) (X : R) (hP : ∀ i, f i = true → O.le (cN K i) X → O.le X (cN K (i + 1)) → P) :
    ∀ n a, allOK f a (n + 1) = true → O.le (cN K a) X → O.le X (cN K (a + n + 1)) → P
  | 0, a, h, h0, h1 => hP a (allOK_hd f a 0 h).1 h0 h1
  | n + 1, a, h, h0, h1 => by
    have k := allOK_hd f a (n + 1) h
    cases O.le_total X (cN K (a + 1)) with
    | inl c => exact hP a k.1 h0 c
    | inr c => exact find f P X hP n (a + 1) k.2 c (by rw [show a + 1 + n + 1 = a + (n + 1) + 1 by lib_nat]; exact h1)

theorem cN_pow (i : Nat) : ∀ n, cN K (i ^ n) = pwR K (cN K i) n
  | 0 => by
    show K.add K.one K.zero = K.one
    lib_ring
  | n + 1 => by
    show cN K (i ^ n * i) = K.mul (pwR K (cN K i) n) (cN K i)
    rw [SU2CharExp.cN_mul, cN_pow i n]

def Si (i : Nat) : Nat := i * 1000 ^ 15 + i ^ 4 * 1000 ^ 12 + i ^ 9 * 1000 ^ 7 + i ^ 16

theorem si_le (h1 : O.le K.zero K.one) (t : R) (i : Nat) (hi : O.le (cN K i) (K.mul (cN K 1000) t)) :
    O.le (cN K (Si i)) (K.mul (cN K (1000 ^ 16)) (S4 K t)) := by
  have c := fun n => mono K O h1 _ _ (B2Box.cN_nn K O h1 i) hi n
  have c' : ∀ n, O.le (cN K (i ^ n)) (K.mul (cN K (1000 ^ n)) (pwR K t n)) := fun n => by
    have a := c n
    rw [GKS2.pwR_mul, ← cN_pow, ← cN_pow] at a
    exact a
  have m : ∀ n d, 1000 ^ d * 1000 ^ n = 1000 ^ 16 → O.le (cN K (i ^ n * 1000 ^ d)) (K.mul (cN K (1000 ^ 16)) (pwR K t n)) := by
    intro n d e
    have a := O.mul_le_mul_right _ _ _ (c' n) (B2Box.cN_nn K O h1 (1000 ^ d))
    rw [← SU2CharExp.cN_mul] at a
    refine O.le_trans _ _ _ a (R2aAbs.leq K O _ _ ?_)
    rw [← e, SU2CharExp.cN_mul K (1000 ^ d) (1000 ^ n)]
    generalize cN K (1000 ^ n) = x
    generalize cN K (1000 ^ d) = y
    generalize pwR K t n = z
    lib_ring
  have m1 := m 1 15 (by decide +kernel)
  have m4 := m 4 12 (by decide +kernel)
  have m9 := m 9 7 (by decide +kernel)
  have m16 := m 16 0 (by decide +kernel)
  have e1 : i ^ 1 * 1000 ^ 15 = i * 1000 ^ 15 := by
    show (1 * i) * 1000 ^ 15 = i * 1000 ^ 15
    rw [Nat.one_mul]
  have e16 : i ^ 16 * 1000 ^ 0 = i ^ 16 := Nat.mul_one _
  rw [e1] at m1
  rw [e16] at m16
  unfold Si S4
  rw [SU2Char.cN_add, SU2Char.cN_add, SU2Char.cN_add]
  refine O.le_trans _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ m1 m4) m9) m16) (R2aAbs.leq K O _ _ ?_)
  show K.add (K.add (K.add (K.mul _ (K.mul K.one t)) _) _) _ = _
  generalize cN K (1000 ^ 16) = g
  generalize pwR K t 4 = t4
  generalize pwR K t 9 = t9
  generalize pwR K t 16 = t16
  lib_ring

def n1 (G S M j : Nat) : Nat := 3 * (G * G * (M * M)) + (G + 2 * S) * (G + 2 * S) * (j * j)
def m1 (G S M : Nat) : Nat := (G + 2 * S) * (G + 2 * S) * (M * M)
def n2 (G S M j : Nat) : Nat := 75 * (G * G * M) + 4 * 49 * (S * S * j)
def m2 (S M : Nat) : Nat := 4 * 49 * (S * S * M)
def ok1 (i : Nat) : Bool := Nat.ble (n1 (1000 ^ 16) (Si i) 1000 (i + 1)) (m1 (1000 ^ 16) (Si i) 1000)
def ok2 (i : Nat) : Bool := Nat.ble (n2 (1000 ^ 16) (Si i) 1000 (i + 1)) (m2 (Si i) 1000)

set_option maxRecDepth 100000 in
theorem chk1 : allOK ok1 656 (303 + 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem chk2 : allOK ok2 840 (88 + 1) = true := by decide +kernel

theorem sq_mono (a b : R) (ha : O.le K.zero a) (hab : O.le a b) : O.le (K.mul a a) (K.mul b b) := by
  have p := O.mul_le_mul_right _ _ _ hab ha
  have q := O.mul_le_mul_right _ _ _ hab (O.le_trans _ _ _ ha hab)
  rw [K.mul_comm b a] at p
  exact O.le_trans _ _ _ p q

theorem sq2 (n : Nat) : cN K (n ^ 2) = K.mul (cN K n) (cN K n) := by
  rw [cN_pow]
  show K.mul (K.mul K.one _) _ = _
  rw [K.one_mul]

/-- k = 1, with the numbers as variables -/
theorem small_core (h1 : O.le K.zero K.one) (y A : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (G S M j : Nat)
    (gp : YMChain.Pos K O (cN K G)) (g0 : YMChain.Pos K O (cN K M))
    (hA : O.le (K.add K.one (K.mul (cN K 2) (S4 K y))) A) (s : O.le (cN K S) (K.mul (cN K G) (S4 K y))) (u : O.le (K.mul (cN K M) y) (cN K j))
    (hn : n1 G S M j ≤ m1 G S M) : O.le (cN K 3) (K.mul (K.mul A A) (K.add K.one (K.neg (K.mul y y)))) := by
  have T : O.le (cN K (G + 2 * S)) (K.mul (cN K G) A) := by
    have a := O.mul_le_mul_right _ _ _ hA gp.1
    have b := O.mul_le_mul_right _ _ _ s (B2Box.cN_nn K O h1 2)
    rw [SU2Char.cN_add, SU2CharExp.cN_mul]
    rw [K.mul_comm A] at a
    refine O.le_trans _ _ _ ?_ a
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ b) (R2aAbs.leq K O _ _ ?_)
    generalize cN K G = g
    generalize cN K S = m
    generalize S4 K y = x
    generalize cN K 2 = t
    lib_ring
  have T2 := sq_mono K O _ _ (B2Box.cN_nn K O h1 _) T
  have U2 := sq_mono K O _ _ (O.mul_nonneg _ _ g0.1 hy0) u
  have z0 : O.le K.zero (K.add K.one (K.neg (K.mul y y))) := by
    have t := sq_mono K O _ _ hy0 hy1
    rw [K.one_mul] at t
    exact VHPart.le_sub K O _ _ t
  have T3 := O.mul_le_mul_right _ _ _ T2 (O.mul_nonneg _ _ (O.mul_nonneg _ _ g0.1 g0.1) z0)
  have U3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (G + 2 * S)) (B2Box.cN_nn K O h1 (G + 2 * S))) (VHPart.le_sub K O _ _ U2)
  have c := GaussMom.cN_mono K O h1 _ _ hn
  unfold n1 m1 at c
  rw [SU2Char.cN_add K (3 * (G * G * (M * M))), SU2CharExp.cN_mul K 3, SU2CharExp.cN_mul K (G * G), SU2CharExp.cN_mul K G G, SU2CharExp.cN_mul K ((G + 2 * S) * (G + 2 * S)),
    SU2CharExp.cN_mul K ((G + 2 * S) * (G + 2 * S)), SU2CharExp.cN_mul K (G + 2 * S) (G + 2 * S), SU2CharExp.cN_mul K M M, SU2CharExp.cN_mul K j j] at c
  have pp := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ gp gp) (B2Box.pos_mul K O _ _ g0 g0)
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ pp
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ T3) U3) (VHPart.le_sub K O _ _ c)) (R2aAbs.leq K O _ _ ?_)
  generalize cN K (G + 2 * S) = t
  generalize cN K G = g
  generalize cN K M = m
  generalize cN K j = j'
  generalize cN K 3 = c3
  ring_z

theorem gpos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) : YMChain.Pos K O (cN K (1000 ^ 16)) := by
  rw [cN_pow]
  exact B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 999) 16

/-- k = 1 -/
theorem small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (y : R) (hy1 : O.le y K.one) (A : R)
    (hA : O.le (K.add K.one (K.mul (cN K 2) (S4 K y))) A) (hl : O.le (cN K 656) (K.mul (cN K 1000) y)) (hu : O.le (K.mul (cN K 1000) y) (cN K 960)) :
    O.le (cN K 3) (K.mul (K.mul A A) (K.add K.one (K.neg (K.mul y y)))) := by
  have g0 := B2Box.pos_succ K O h1 h10 999
  have hy0 : O.le K.zero y := B2Box.nn_cancel K O _ _ g0 (O.le_trans _ _ _ (B2Box.cN_nn K O h1 656) hl)
  exact find K O ok1 _ (K.mul (cN K 1000) y) (fun i hi l u =>
    small_core K O h1 y A hy0 hy1 (1000 ^ 16) (Si i) 1000 (i + 1) (gpos K O h1 h10) g0 hA (si_le K O h1 y i l) u (Nat.le_of_ble_eq_true hi)) 303 656 chk1 hl hu

/-- k ≥ 2, with the numbers as variables -/
theorem large_core (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (y kk A : R) (hy1 : O.le y K.one) (hk : O.le K.zero kk)
    (hD : O.le (K.mul (cN K 25) (K.add K.one (K.neg y))) K.one)
    (hA : O.le (K.mul (K.mul (cN K 2) kk) (S4 K (K.add K.one (K.neg (K.mul (K.mul kk kk) (K.add K.one (K.neg y))))))) A)
    (u0 : O.le K.zero (K.add K.one (K.neg (K.mul (K.mul kk kk) (K.add K.one (K.neg y)))))) (G S M j : Nat)
    (gp : YMChain.Pos K O (cN K G)) (g0 : YMChain.Pos K O (cN K M))
    (s : O.le (cN K S) (K.mul (cN K G) (S4 K (K.add K.one (K.neg (K.mul (K.mul kk kk) (K.add K.one (K.neg y))))))))
    (u : O.le (K.mul (cN K M) (K.add K.one (K.neg (K.mul (K.mul kk kk) (K.add K.one (K.neg y)))))) (cN K j))
    (hn : n2 G S M j ≤ m2 S M) : O.le (cN K 3) (K.mul (K.mul A A) (K.add K.one (K.neg (K.mul y y)))) := by
  have d0 := VHPart.le_sub K O _ _ hy1
  have s0 := s4_nn K O h1 _ u0
  have A2 := sq_mono K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) hk) s0) hA
  have s2 := sq_mono K O _ _ (B2Box.cN_nn K O h1 _) s
  have c := GaussMom.cN_mono K O h1 _ _ hn
  unfold n2 m2 at c
  rw [SU2Char.cN_add K (75 * (G * G * M)), SU2CharExp.cN_mul K 75, SU2CharExp.cN_mul K (G * G) M, SU2CharExp.cN_mul K G G, SU2CharExp.cN_mul K (4 * 49) (S * S * j),
    SU2CharExp.cN_mul K (4 * 49) (S * S * M), SU2CharExp.cN_mul K (S * S) j, SU2CharExp.cN_mul K (S * S) M, SU2CharExp.cN_mul K S S] at c
  have e49 : O.le (cN K 49) (K.mul (cN K 25) (K.add K.one y)) := by
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ hD) (R2aAbs.leq K O _ _ ?_)
    have a : cN K 49 = K.add (cN K 24) (cN K 25) := SU2Char.cN_add K 24 25
    have b : cN K 25 = K.add K.one (cN K 24) := rfl
    rw [a, b]
    generalize cN K 24 = x
    lib_ring
  have yy0 : O.le K.zero (K.mul (cN K 25) (K.add K.one y)) := O.le_trans _ _ _ (B2Box.cN_nn K O h1 49) e49
  -- the chain of products
  have p1 := O.mul_nonneg _ _ (VHPart.le_sub K O _ _ A2) (O.mul_nonneg _ _ d0 yy0)
  have ss := O.mul_nonneg _ _ s0 s0
  have p2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hk hk) d0)) ss) (VHPart.le_sub K O _ _ e49)
  have b0 : O.le K.zero (K.mul (K.mul kk kk) (K.add K.one (K.neg y))) := O.mul_nonneg _ _ (O.mul_nonneg _ _ hk hk) d0
  have p3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (4 * 49)) b0) g0.1) (VHPart.le_sub K O _ _ s2)
  have p4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (4 * 49)) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 S) (B2Box.cN_nn K O h1 S))) (VHPart.le_sub K O _ _ u)
  have G2 := O.mul_nonneg _ _ gp.1 gp.1
  have q1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ G2 g0.1) p1
  have q2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ G2 g0.1) p2
  have pp := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ gp gp) g0) (B2Box.pos_succ K O h1 h10 24)
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ pp
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ q1 q2) p3) (HeatGoodL.add_nn K O _ _ p4 (VHPart.le_sub K O _ _ c)))
    (R2aAbs.leq K O _ _ ?_)
  have e4 : cN K 4 = K.mul (cN K 2) (cN K 2) := SU2CharExp.cN_mul K 2 2
  have e75 : cN K 75 = K.mul (cN K 3) (cN K 25) := SU2CharExp.cN_mul K 3 25
  have e196 : cN K (4 * 49) = K.mul (K.mul (cN K 2) (cN K 2)) (cN K 49) := by rw [SU2CharExp.cN_mul K 4 49, e4]
  rw [e196, e75, e4]
  generalize S4 K (K.add K.one (K.neg (K.mul (K.mul kk kk) (K.add K.one (K.neg y))))) = s
  generalize cN K S = t
  generalize cN K G = g
  generalize cN K M = m
  generalize cN K j = j'
  generalize cN K 3 = c3
  generalize cN K 2 = c2
  generalize cN K 25 = c25
  generalize cN K 49 = c49
  ring_z

/-- k ≥ 2 -/
theorem large (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (y kk A : R) (hy1 : O.le y K.one) (hk : O.le K.zero kk)
    (hD : O.le (K.mul (cN K 25) (K.add K.one (K.neg y))) K.one)
    (hA : O.le (K.mul (K.mul (cN K 2) kk) (S4 K (K.add K.one (K.neg (K.mul (K.mul kk kk) (K.add K.one (K.neg y))))))) A)
    (hl : O.le (cN K 840) (K.mul (cN K 1000) (K.add K.one (K.neg (K.mul (K.mul kk kk) (K.add K.one (K.neg y)))))))
    (hu : O.le (K.mul (cN K 1000) (K.add K.one (K.neg (K.mul (K.mul kk kk) (K.add K.one (K.neg y)))))) (cN K 929)) :
    O.le (cN K 3) (K.mul (K.mul A A) (K.add K.one (K.neg (K.mul y y)))) := by
  have g0 := B2Box.pos_succ K O h1 h10 999
  have u0 : O.le K.zero (K.add K.one (K.neg (K.mul (K.mul kk kk) (K.add K.one (K.neg y))))) :=
    B2Box.nn_cancel K O _ _ g0 (O.le_trans _ _ _ (B2Box.cN_nn K O h1 840) hl)
  exact find K O ok2 _ _ (fun i hi l u =>
    large_core K O h1 h10 y kk A hy1 hk hD hA u0 (1000 ^ 16) (Si i) 1000 (i + 1) (gpos K O h1 h10) g0 (si_le K O h1 _ i l) u (Nat.le_of_ble_eq_true hi)) 88 840 chk2 hl hu

/-- the scale k: 4·k² ≤ … -/
theorem scale (h1 : O.le K.zero K.one) (D : R) (hD0 : O.le K.zero D) : ∀ n k, 2 ≤ k → O.le (K.mul (cN K (k * k)) (K.mul (cN K 25) D)) (cN K 4) →
    O.le (cN K 4) (K.mul (cN K ((k + n + 1) * (k + n + 1))) (K.mul (cN K 25) D)) →
    ∃ m, 2 ≤ m ∧ O.le (K.mul (cN K (m * m)) (K.mul (cN K 25) D)) (cN K 4) ∧ O.le (cN K 4) (K.mul (cN K ((m + 1) * (m + 1))) (K.mul (cN K 25) D))
  | 0, k, h2, a, b => ⟨k, h2, a, b⟩
  | n + 1, k, h2, a, b => by
    cases O.le_total (cN K 4) (K.mul (cN K ((k + 1) * (k + 1))) (K.mul (cN K 25) D)) with
    | inl c => exact ⟨k, h2, a, c⟩
    | inr c => exact scale h1 D hD0 n (k + 1) (Nat.le_trans h2 (Nat.le_succ k)) c (by rw [show k + 1 + n + 1 = k + (n + 1) + 1 by lib_nat]; exact b)

/-- **3 ≤ ϑ₃(y)²(1 − y²)** for 0.656 ≤ y < 1, on all large boxes -/
theorem th3_lo (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (y : R) (hy : O.le (cN K 656) (K.mul (cN K 1000) y)) (hd : YMChain.Pos K O (K.add K.one (K.neg y))) :
    ∃ M, ∀ N, M ≤ N → O.le (cN K 3) (K.mul (K.mul (ThetaBound3.th3 K y N) (ThetaBound3.th3 K y N)) (K.add K.one (K.neg (K.mul y y)))) := by
  have g0 := B2Box.pos_succ K O h1 h10 999
  have hy0 : O.le K.zero y := B2Box.nn_cancel K O _ _ g0 (O.le_trans _ _ _ (B2Box.cN_nn K O h1 656) hy)
  have hy1 : O.le y K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have e1000 : cN K 1000 = K.mul (cN K 40) (cN K 25) := SU2CharExp.cN_mul K 40 25
  cases O.le_total (K.mul (cN K 1000) y) (cN K 960) with
  | inl hu =>
    refine ⟨4, fun N hN => small K O h1 h10 y hy1 _ ?_ hy hu⟩
    have b := blocks K O h1 y hy0 hy1 1 N hN
    refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) b
    have e : pwR K y (1 * 1) = y := K.one_mul y
    rw [e]
    show _ = K.add K.one (K.mul (K.mul (cN K 2) (K.add K.one K.zero)) (S4 K y))
    generalize cN K 2 = c
    generalize S4 K y = s
    lib_ring
  | inr hu =>
    -- 25 (1 − y) ≤ 1
    have hD : O.le (K.mul (cN K 25) (K.add K.one (K.neg y))) K.one := by
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 39)
      refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ hu) (R2aAbs.leq K O _ _ ?_)
      have e960 : cN K 960 = K.mul (cN K 40) (cN K 24) := SU2CharExp.cN_mul K 40 24
      have b : cN K 25 = K.add K.one (cN K 24) := rfl
      rw [e1000, e960, b]
      generalize cN K 24 = x
      generalize cN K 40 = z
      lib_ring
    have p25 := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 24) hd
    have ⟨n, hn⟩ := harch _ (cN K 4) p25.1 p25.2
    have hn' : O.le (cN K 4) (K.mul (cN K n) (K.mul (cN K 25) (K.add K.one (K.neg y)))) := by
      cases O.le_total (cN K 4) (K.mul (cN K n) (K.mul (cN K 25) (K.add K.one (K.neg y)))) with
      | inl h => exact h
      | inr h => exact absurd h hn
    have top : O.le (cN K 4) (K.mul (cN K ((2 + n + 1) * (2 + n + 1))) (K.mul (cN K 25) (K.add K.one (K.neg y)))) := by
      refine O.le_trans _ _ _ hn' (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ ?_) p25.1)
      rw [show (2 + n + 1) * (2 + n + 1) = n + (n * n + 5 * n + 9) by lib_nat]
      exact Nat.le_add_right _ _
    have st : O.le (K.mul (cN K (2 * 2)) (K.mul (cN K 25) (K.add K.one (K.neg y)))) (cN K 4) := by
      have t := O.mul_le_mul_right _ _ _ hD (B2Box.cN_nn K O h1 4)
      rw [K.one_mul] at t
      refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) t
      exact K.mul_comm _ _
    have ⟨k, hk2, ka, kb⟩ := scale K O h1 _ hd.1 n 2 (Nat.le_refl 2) st top
    refine ⟨4 * k, fun N hN => large K O h1 h10 y (cN K k) _ hy1 (B2Box.cN_nn K O h1 k) hD ?_ ?_ ?_⟩
    · have b := blocks K O h1 y hy0 hy1 k N hN
      have be := ThetaLow.bern K O h1 y hy0 hy1 (k * k)
      rw [SU2CharExp.cN_mul K k k] at be
      refine O.le_trans _ _ _ ?_ b
      have u0 : O.le K.zero (K.add K.one (K.neg (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) := by
        apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 24)
        rw [SU2CharExp.cN_mul] at ka
        refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ ka) (B2Box.cN_nn K O h1 21)) (R2aAbs.leq K O _ _ ?_)
        have b : cN K 25 = K.add (cN K 4) (cN K 21) := SU2Char.cN_add K 4 21
        rw [b]
        generalize cN K 4 = c4
        generalize cN K 21 = c21
        generalize cN K k = m
        lib_ring
      have sm := s4_mono K O h1 _ _ u0 be
      have t := O.mul_le_mul_right _ _ _ sm (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (B2Box.cN_nn K O h1 k))
      apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ t) h1) (R2aAbs.leq K O _ _ ?_)
      generalize S4 K (pwR K y (k * k)) = a
      generalize S4 K (K.add K.one (K.neg (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) = b
      generalize K.mul (cN K 2) (cN K k) = c
      lib_ring
    · rw [SU2CharExp.cN_mul] at ka
      have t := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 40) (VHPart.le_sub K O _ _ ka)
      apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
      have e : cN K 1000 = K.add (cN K 840) (K.mul (cN K 40) (cN K 4)) := by
        rw [← SU2CharExp.cN_mul K 40 4]; exact SU2Char.cN_add K 840 160
      have e' : K.mul (cN K 1000) (K.add K.one (K.neg (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y)))))
          = K.add (cN K 1000) (K.neg (K.mul (cN K 1000) (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) := by
        generalize cN K 1000 = a
        generalize cN K k = b
        lib_ring
      rw [e']
      rw [show K.add (cN K 1000) (K.neg (K.mul (cN K 1000) (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y)))))
        = K.add (K.add (cN K 840) (K.mul (cN K 40) (cN K 4))) (K.neg (K.mul (K.mul (cN K 40) (cN K 25)) (K.mul (K.mul (cN K k) (cN K k)) (K.add K.one (K.neg y))))) by rw [← e, ← e1000]]
      generalize cN K 840 = a
      generalize cN K 40 = b
      generalize cN K 4 = c
      generalize cN K 25 = d
      generalize cN K k = m
      lib_ring
    · -- 9 k² ≥ 4 (k+1)²
      have ⟨r, hr⟩ := VQChunk.le_ex hk2
      have nk : 4 * ((k + 1) * (k + 1)) ≤ 9 * (k * k) := by
        rw [hr, show 9 * ((2 + r) * (2 + r)) = 4 * ((2 + r + 1) * (2 + r + 1)) + (12 * r + 5 * (r * r)) by lib_nat]
        exact Nat.le_add_right _ _
      have c := GaussMom.cN_mono K O h1 _ _ nk
      rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul K 9, SU2CharExp.cN_mul K k k] at c
      have c' := O.mul_nonneg _ _ p25.1 (VHPart.le_sub K O _ _ c)
      have kb' := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (VHPart.le_sub K O _ _ kb)
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 8)
      have t := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 40) (HeatGoodL.add_nn K O _ _ c' kb')
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ t h1) (R2aAbs.leq K O _ _ ?_)
      have e : K.add (K.mul (cN K 9) (cN K 929)) (K.mul (cN K 40) (K.mul (cN K 4) (cN K 4))) = K.add (K.mul (cN K 9) (cN K 1000)) K.one := by
        rw [← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul, ← SU2Char.cN_add]
        show cN K (9000 + 1) = _
        rw [SU2Char.cN_add]
        show K.add _ (K.add K.one K.zero) = K.add (cN K (9 * 1000)) K.one
        rw [show 9 * 1000 = 9000 by rfl]
        generalize cN K 9000 = x
        lib_ring
      have e2 : K.mul (cN K 9) (cN K 929) = K.add (K.add (K.mul (cN K 9) (K.mul (cN K 40) (cN K 25))) K.one) (K.neg (K.mul (cN K 40) (K.mul (cN K 4) (cN K 4)))) := by
        rw [← e1000, ← e]
        generalize K.mul (cN K 9) (cN K 929) = x
        generalize K.mul (cN K 40) (K.mul (cN K 4) (cN K 4)) = y
        lib_ring
      have e3 : ∀ X, K.mul (cN K 9) (K.add (cN K 929) (K.neg (K.mul (cN K 1000) X)))
          = K.add (K.mul (cN K 9) (cN K 929)) (K.neg (K.mul (cN K 9) (K.mul (cN K 1000) X))) := fun X => by
        generalize cN K 9 = a
        generalize cN K 929 = b
        generalize cN K 1000 = c
        lib_ring
      rw [e3, e2, e1000]
      generalize cN K ((k + 1) * (k + 1)) = v
      generalize cN K 40 = b
      generalize cN K 4 = c
      generalize cN K 25 = d
      generalize cN K 9 = f
      generalize cN K k = m
      ring_z

end VTh3Lo

#print axioms VTh3Lo.blocks
#print axioms VTh3Lo.small
#print axioms VTh3Lo.large
#print axioms VTh3Lo.th3_lo
