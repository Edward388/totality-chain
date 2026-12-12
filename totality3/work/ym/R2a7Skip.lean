/-
  ym/R2a7Skip — T45, G56e-4b5 [T1] (R2a-7h, cover): the boxes dropped by the branch and bound (xexact) are empty.
  Each lemma takes the lower-corner atoms of a box and one domain constraint and returns False when a Nat inequality
  (stated as  big = small + 1 + k) holds.  Case A atoms: A1·x − B1·u, A3·u − B3·(L·x) (ε = x/u ≥ B1/A1, ι = u/(Lx) ≥ B3/A3);
  case B atoms: A1 − B1·L, A3·u − B3·x (λ = 1/L ≥ B1/A1, ν = u/x ≥ B3/A3).  σ = 10⁴·L²·x ≥ Tl.
      contra, prod_le, cancel, skA1 (ε·ι² large), skA2 (ε²ι² large), skA3 (ε·ι > 1/4), skB1 (λ²ν large), skB2 (λ² large),
      skB3 (λ·ν > Bi/Ai)
  Lean 4 core only, no axioms.
-/
import ym.R2a7Fold
import ym.B2Box

namespace R2a7Skip

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem contra (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (b k : Nat) (h : O.le (cN K (b + 1 + k)) (cN K b)) : False := by
  have e : cN K (b + 1 + k) = K.add (K.add (cN K b) (cN K 1)) (cN K k) := by
    rw [SU2Char.cN_add K (b + 1) k, SU2Char.cN_add K b 1]
  rw [e] at h
  have h2 := O.add_le_add _ _ _ _ h (O.le_refl (K.neg (cN K b)))
  have a := O.add_le_add _ _ _ _ (O.le_refl K.one) (BDom.cnn K O h1 k)
  have t : O.le K.one K.zero := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
      (O.le_trans _ _ _ h2 (N0Close.le_eq K O _ _ ?_))))
    · lib_ring
    · generalize cN K k = ck; generalize cN K b = cb; unfold SU2Char.cN; lib_ring
    · generalize cN K k = ck; generalize cN K b = cb; lib_ring
  exact h10 (O.le_antisymm _ _ t h1)

theorem prod_le (a b c d : R) (ha : O.le K.zero a) (hc : O.le K.zero c) (hab : O.le a b) (hcd : O.le c d) :
    O.le (K.mul a c) (K.mul b d) :=
  O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ hab hc) (PolyMono.mul_le_left K O _ _ _ (O.le_trans _ _ _ ha hab) hcd)

theorem cancel (P a b : R) (hP : YMChain.Pos K O P) (h : O.le (K.mul P a) (K.mul P b)) : O.le a b := by
  refine O.pos_cancel a b P hP.1 hP.2 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h (N0Close.le_eq K O _ _ ?_)))
  · lib_ring
  · lib_ring

theorem cnn4 (h1 : O.le K.zero K.one) (a b c d : Nat) : O.le K.zero (K.mul (K.mul (K.mul (cN K a) (cN K b)) (cN K c)) (cN K d)) :=
  O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 a) (BDom.cnn K O h1 b)) (BDom.cnn K O h1 c)) (BDom.cnn K O h1 d)

theorem cnn3 (h1 : O.le K.zero K.one) (a b c : Nat) : O.le K.zero (K.mul (K.mul (cN K a) (cN K b)) (cN K c)) :=
  O.mul_nonneg _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 a) (BDom.cnn K O h1 b)) (BDom.cnn K O h1 c)

/-- the common tail: from  c·Y ≤ d·Z,  Tl ≤ 10⁴·Y,  Cd·Z ≤ Cn  to  Cd·c·Tl ≤ Cn·10⁴·d  -/
theorem tail (h1 : O.le K.zero K.one) (c d Y Z : R) (Tl Cd Cn : Nat) (hc0 : O.le K.zero c) (hd0 : O.le K.zero d)
    (h : O.le (K.mul c Y) (K.mul d Z)) (hσ : O.le (cN K Tl) (K.mul (cN K 10000) Y)) (hC : O.le (K.mul (cN K Cd) Z) (cN K Cn)) :
    O.le (K.mul (K.mul (cN K Cd) c) (cN K Tl)) (K.mul (K.mul (cN K Cn) (cN K 10000)) d) := by
  have s1 := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 Cd) hc0) hσ
  have s2 := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 Cd) (BDom.cnn K O h1 10000)) h
  have s3 := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 10000) hd0) hC
  refine O.le_trans _ _ _ s1 (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s3 (N0Close.le_eq K O _ _ ?_)))))
  · generalize cN K 10000 = t; generalize cN K Cd = a; lib_ring
  · generalize cN K 10000 = t; generalize cN K Cd = a; lib_ring
  · generalize cN K 10000 = t; generalize cN K Cn = a; lib_ring

/-- ε·ι² = u/(L²x) ≥ B1B3²/(A1A3²): contradiction with Cd·u ≤ Cn when Cd·B1B3²·Tl > Cn·10⁴·A1A3² -/
theorem skA1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x L : R) (hu : YMChain.Pos K O u) (hx : YMChain.Pos K O x)
    (hL : O.le K.zero L) (A1 B1 A3 B3 Tl Cd Cn k : Nat)
    (hX1 : O.le K.zero (K.add (K.mul (cN K A1) x) (K.neg (K.mul (cN K B1) u))))
    (hX2 : O.le K.zero (K.add (K.mul (cN K A3) u) (K.neg (K.mul (cN K B3) (K.mul L x)))))
    (hσ : O.le (cN K Tl) (K.mul (cN K 10000) (K.mul (K.mul L L) x))) (hC : O.le (K.mul (cN K Cd) u) (cN K Cn))
    (hk : Cd * B1 * B3 * B3 * Tl = Cn * 10000 * A1 * A3 * A3 + 1 + k) : False := by
  have a := R2a7Fold.le_of_sub K O _ _ hX1
  have c := R2a7Fold.le_of_sub K O _ _ hX2
  have c0 : O.le K.zero (K.mul (cN K B3) (K.mul L x)) := O.mul_nonneg _ _ (BDom.cnn K O h1 B3) (O.mul_nonneg _ _ hL hx.1)
  have sq := prod_le K O _ _ _ _ c0 c0 c c
  have pr := prod_le K O _ _ _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 B1) hu.1) (O.mul_nonneg _ _ c0 c0) a sq
  have p2 : O.le (K.mul (K.mul x u) (K.mul (K.mul (K.mul (cN K B1) (cN K B3)) (cN K B3)) (K.mul (K.mul L L) x)))
      (K.mul (K.mul x u) (K.mul (K.mul (K.mul (cN K A1) (cN K A3)) (cN K A3)) u)) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ pr (N0Close.le_eq K O _ _ ?_))
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring
  have cc := cancel K O _ _ _ (B2Box.pos_mul K O _ _ hx hu) p2
  have t := tail K O h1 _ _ _ _ Tl Cd Cn (cnn3 K O h1 B1 B3 B3) (cnn3 K O h1 A1 A3 A3) cc hσ hC
  have fin : O.le (cN K (Cd * B1 * B3 * B3 * Tl)) (cN K (Cn * 10000 * A1 * A3 * A3)) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
    · repeat rw [SU2CharExp.cN_mul K]
      all_goals (generalize cN K Cd = cCd; generalize cN K Cn = cCn; generalize cN K Tl = cTl; generalize cN K 10000 = c10000; generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring)
    · repeat rw [SU2CharExp.cN_mul K]
      all_goals (generalize cN K Cd = cCd; generalize cN K Cn = cCn; generalize cN K Tl = cTl; generalize cN K 10000 = c10000; generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring)
  rw [hk] at fin
  exact contra K O h1 h10 _ k fin

/-- ε²·ι² = 1/L² ≥ (B1B3/(A1A3))²: contradiction with Cd·x ≤ Cn when Cd·B1²B3²·Tl > Cn·10⁴·A1²A3² -/
theorem skA2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x L : R) (hu : YMChain.Pos K O u) (hx : YMChain.Pos K O x)
    (hL : O.le K.zero L) (A1 B1 A3 B3 Tl Cd Cn k : Nat)
    (hX1 : O.le K.zero (K.add (K.mul (cN K A1) x) (K.neg (K.mul (cN K B1) u))))
    (hX2 : O.le K.zero (K.add (K.mul (cN K A3) u) (K.neg (K.mul (cN K B3) (K.mul L x)))))
    (hσ : O.le (cN K Tl) (K.mul (cN K 10000) (K.mul (K.mul L L) x))) (hC : O.le (K.mul (cN K Cd) x) (cN K Cn))
    (hk : Cd * (B1 * B1 * B3 * B3) * Tl = Cn * 10000 * (A1 * A1 * A3 * A3) + 1 + k) : False := by
  have a := R2a7Fold.le_of_sub K O _ _ hX1
  have c := R2a7Fold.le_of_sub K O _ _ hX2
  have a0 : O.le K.zero (K.mul (cN K B1) u) := O.mul_nonneg _ _ (BDom.cnn K O h1 B1) hu.1
  have c0 : O.le K.zero (K.mul (cN K B3) (K.mul L x)) := O.mul_nonneg _ _ (BDom.cnn K O h1 B3) (O.mul_nonneg _ _ hL hx.1)
  have pr := prod_le K O _ _ _ _ a0 c0 a c
  have p0 := O.mul_nonneg _ _ a0 c0
  have sq := prod_le K O _ _ _ _ p0 p0 pr pr
  have P := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hx hu) (B2Box.pos_mul K O _ _ hx hu)
  have p2 : O.le (K.mul (K.mul (K.mul x u) (K.mul x u)) (K.mul (K.mul (K.mul (K.mul (cN K B1) (cN K B1)) (cN K B3)) (cN K B3)) (K.mul L L)))
      (K.mul (K.mul (K.mul x u) (K.mul x u)) (K.mul (K.mul (K.mul (K.mul (cN K A1) (cN K A1)) (cN K A3)) (cN K A3)) K.one)) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ sq (N0Close.le_eq K O _ _ ?_))
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring
  have cc := O.mul_le_mul_right _ _ _ (cancel K O _ _ _ P p2) hx.1
  have cc2 : O.le (K.mul (K.mul (K.mul (K.mul (cN K B1) (cN K B1)) (cN K B3)) (cN K B3)) (K.mul (K.mul L L) x))
      (K.mul (K.mul (K.mul (K.mul (cN K A1) (cN K A1)) (cN K A3)) (cN K A3)) x) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ cc (N0Close.le_eq K O _ _ ?_))
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring
  have t := tail K O h1 _ _ _ _ Tl Cd Cn (cnn4 K O h1 B1 B1 B3 B3) (cnn4 K O h1 A1 A1 A3 A3) cc2 hσ hC
  have fin : O.le (cN K (Cd * (B1 * B1 * B3 * B3) * Tl)) (cN K (Cn * 10000 * (A1 * A1 * A3 * A3))) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
    · repeat rw [SU2CharExp.cN_mul K]
      all_goals (generalize cN K Cd = cCd; generalize cN K Cn = cCn; generalize cN K Tl = cTl; generalize cN K 10000 = c10000; generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring)
    · repeat rw [SU2CharExp.cN_mul K]
      all_goals (generalize cN K Cd = cCd; generalize cN K Cn = cCn; generalize cN K Tl = cTl; generalize cN K 10000 = c10000; generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring)
  rw [hk] at fin
  exact contra K O h1 h10 _ k fin

/-- ε·ι = 1/L ≥ B1B3/(A1A3): contradiction with 4 ≤ L when 4·B1B3 > A1A3 -/
theorem skA3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x L : R) (hu : YMChain.Pos K O u) (hx : YMChain.Pos K O x)
    (hL4 : O.le (cN K 4) L) (A1 B1 A3 B3 k : Nat)
    (hX1 : O.le K.zero (K.add (K.mul (cN K A1) x) (K.neg (K.mul (cN K B1) u))))
    (hX2 : O.le K.zero (K.add (K.mul (cN K A3) u) (K.neg (K.mul (cN K B3) (K.mul L x)))))
    (hk : B1 * B3 * 4 = A1 * A3 + 1 + k) : False := by
  have hL : O.le K.zero L := O.le_trans _ _ _ (BDom.cnn K O h1 4) hL4
  have a := R2a7Fold.le_of_sub K O _ _ hX1
  have c := R2a7Fold.le_of_sub K O _ _ hX2
  have a0 : O.le K.zero (K.mul (cN K B1) u) := O.mul_nonneg _ _ (BDom.cnn K O h1 B1) hu.1
  have c0 : O.le K.zero (K.mul (cN K B3) (K.mul L x)) := O.mul_nonneg _ _ (BDom.cnn K O h1 B3) (O.mul_nonneg _ _ hL hx.1)
  have pr := prod_le K O _ _ _ _ a0 c0 a c
  have p2 : O.le (K.mul (K.mul x u) (K.mul (K.mul (cN K B1) (cN K B3)) L)) (K.mul (K.mul x u) (K.mul (cN K A1) (cN K A3))) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ pr (N0Close.le_eq K O _ _ ?_))
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring
  have cc := cancel K O _ _ _ (B2Box.pos_mul K O _ _ hx hu) p2
  have s := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 B1) (BDom.cnn K O h1 B3)) hL4
  have fin : O.le (cN K (B1 * B3 * 4)) (cN K (A1 * A3)) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (O.le_trans _ _ _ s cc) (N0Close.le_eq K O _ _ ?_))
    · repeat rw [SU2CharExp.cN_mul K]
    · repeat rw [SU2CharExp.cN_mul K]
  rw [hk] at fin
  exact contra K O h1 h10 _ k fin

/-- λ²·ν = u/(L²x) ≥ B1²B3/(A1²A3): contradiction with Cd·u ≤ Cn when Cd·B1²B3·Tl > Cn·10⁴·A1²A3 -/
theorem skB1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x L : R) (hu : YMChain.Pos K O u) (hx : YMChain.Pos K O x)
    (hL : O.le K.zero L) (A1 B1 A3 B3 Tl Cd Cn k : Nat)
    (hX1 : O.le K.zero (K.add (cN K A1) (K.neg (K.mul (cN K B1) L))))
    (hX2 : O.le K.zero (K.add (K.mul (cN K A3) u) (K.neg (K.mul (cN K B3) x))))
    (hσ : O.le (cN K Tl) (K.mul (cN K 10000) (K.mul (K.mul L L) x))) (hC : O.le (K.mul (cN K Cd) u) (cN K Cn))
    (hk : Cd * B1 * B1 * B3 * Tl = Cn * 10000 * A1 * A1 * A3 + 1 + k) : False := by
  have a := R2a7Fold.le_of_sub K O _ _ hX1
  have c := R2a7Fold.le_of_sub K O _ _ hX2
  have a0 : O.le K.zero (K.mul (cN K B1) L) := O.mul_nonneg _ _ (BDom.cnn K O h1 B1) hL
  have c0 : O.le K.zero (K.mul (cN K B3) x) := O.mul_nonneg _ _ (BDom.cnn K O h1 B3) hx.1
  have sq := prod_le K O _ _ _ _ a0 a0 a a
  have pr := prod_le K O _ _ _ _ (O.mul_nonneg _ _ a0 a0) c0 sq c
  have cc : O.le (K.mul (K.mul (K.mul (cN K B1) (cN K B1)) (cN K B3)) (K.mul (K.mul L L) x))
      (K.mul (K.mul (K.mul (cN K A1) (cN K A1)) (cN K A3)) u) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ pr (N0Close.le_eq K O _ _ ?_))
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring
  have t := tail K O h1 _ _ _ _ Tl Cd Cn (cnn3 K O h1 B1 B1 B3) (cnn3 K O h1 A1 A1 A3) cc hσ hC
  have fin : O.le (cN K (Cd * B1 * B1 * B3 * Tl)) (cN K (Cn * 10000 * A1 * A1 * A3)) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
    · repeat rw [SU2CharExp.cN_mul K]
      all_goals (generalize cN K Cd = cCd; generalize cN K Cn = cCn; generalize cN K Tl = cTl; generalize cN K 10000 = c10000; generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring)
    · repeat rw [SU2CharExp.cN_mul K]
      all_goals (generalize cN K Cd = cCd; generalize cN K Cn = cCn; generalize cN K Tl = cTl; generalize cN K 10000 = c10000; generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; lib_ring)
  rw [hk] at fin
  exact contra K O h1 h10 _ k fin

/-- λ² = 1/L² ≥ (B1/A1)²: contradiction with Cd·x ≤ Cn when Cd·B1²·Tl > Cn·10⁴·A1² -/
theorem skB2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x L : R) (hx : YMChain.Pos K O x)
    (hL : O.le K.zero L) (A1 B1 Tl Cd Cn k : Nat)
    (hX1 : O.le K.zero (K.add (cN K A1) (K.neg (K.mul (cN K B1) L))))
    (hσ : O.le (cN K Tl) (K.mul (cN K 10000) (K.mul (K.mul L L) x))) (hC : O.le (K.mul (cN K Cd) x) (cN K Cn))
    (hk : Cd * (B1 * B1) * Tl = Cn * 10000 * (A1 * A1) + 1 + k) : False := by
  have a := R2a7Fold.le_of_sub K O _ _ hX1
  have a0 : O.le K.zero (K.mul (cN K B1) L) := O.mul_nonneg _ _ (BDom.cnn K O h1 B1) hL
  have sq := O.mul_le_mul_right _ _ _ (prod_le K O _ _ _ _ a0 a0 a a) hx.1
  have cc : O.le (K.mul (K.mul (cN K B1) (cN K B1)) (K.mul (K.mul L L) x)) (K.mul (K.mul (cN K A1) (cN K A1)) x) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ sq (N0Close.le_eq K O _ _ ?_))
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; lib_ring
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; lib_ring
  have t := tail K O h1 _ _ _ _ Tl Cd Cn (O.mul_nonneg _ _ (BDom.cnn K O h1 B1) (BDom.cnn K O h1 B1))
    (O.mul_nonneg _ _ (BDom.cnn K O h1 A1) (BDom.cnn K O h1 A1)) cc hσ hC
  have fin : O.le (cN K (Cd * (B1 * B1) * Tl)) (cN K (Cn * 10000 * (A1 * A1))) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
    · repeat rw [SU2CharExp.cN_mul K]
    · repeat rw [SU2CharExp.cN_mul K]
  rw [hk] at fin
  exact contra K O h1 h10 _ k fin

/-- λ·ν = u/(Lx) ≥ B1B3/(A1A3): contradiction with Ai·u ≤ Bi·(L·x) when Ai·B1B3 > A1A3·Bi -/
theorem skB3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x L : R) (hu : YMChain.Pos K O u) (hx : YMChain.Pos K O x)
    (hLp : YMChain.Pos K O L) (A1 B1 A3 B3 Ai Bi k : Nat)
    (hX1 : O.le K.zero (K.add (cN K A1) (K.neg (K.mul (cN K B1) L))))
    (hX2 : O.le K.zero (K.add (K.mul (cN K A3) u) (K.neg (K.mul (cN K B3) x))))
    (hI : O.le (K.mul (cN K Ai) u) (K.mul (cN K Bi) (K.mul L x)))
    (hk : Ai * (B1 * B3) = A1 * A3 * Bi + 1 + k) : False := by
  have a := R2a7Fold.le_of_sub K O _ _ hX1
  have c := R2a7Fold.le_of_sub K O _ _ hX2
  have a0 : O.le K.zero (K.mul (cN K B1) L) := O.mul_nonneg _ _ (BDom.cnn K O h1 B1) hLp.1
  have c0 : O.le K.zero (K.mul (cN K B3) x) := O.mul_nonneg _ _ (BDom.cnn K O h1 B3) hx.1
  have pr := PolyMono.mul_le_left K O _ _ _ (BDom.cnn K O h1 Ai) (prod_le K O _ _ _ _ a0 c0 a c)
  have s := PolyMono.mul_le_left K O _ _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 A1) (BDom.cnn K O h1 A3)) hI
  have p2 : O.le (K.mul (K.mul L x) (K.mul (cN K Ai) (K.mul (cN K B1) (cN K B3)))) (K.mul (K.mul L x) (K.mul (K.mul (cN K A1) (cN K A3)) (cN K Bi))) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ pr (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
      (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))))
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; generalize cN K Ai = cAi; generalize cN K Bi = cBi; lib_ring
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; generalize cN K Ai = cAi; generalize cN K Bi = cBi; lib_ring
    · generalize cN K A1 = cA1; generalize cN K B1 = cB1; generalize cN K A3 = cA3; generalize cN K B3 = cB3; generalize cN K Ai = cAi; generalize cN K Bi = cBi; lib_ring
  have cc := cancel K O _ _ _ (B2Box.pos_mul K O _ _ hLp hx) p2
  have fin : O.le (cN K (Ai * (B1 * B3))) (cN K (A1 * A3 * Bi)) := by
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ cc (N0Close.le_eq K O _ _ ?_))
    · repeat rw [SU2CharExp.cN_mul K]
    · repeat rw [SU2CharExp.cN_mul K]
  rw [hk] at fin
  exact contra K O h1 h10 _ k fin

end R2a7Skip
#print axioms R2a7Skip.contra
#print axioms R2a7Skip.prod_le
#print axioms R2a7Skip.cancel
#print axioms R2a7Skip.cnn4
#print axioms R2a7Skip.cnn3
#print axioms R2a7Skip.tail
#print axioms R2a7Skip.skA1
#print axioms R2a7Skip.skA2
#print axioms R2a7Skip.skA3
#print axioms R2a7Skip.skB1
#print axioms R2a7Skip.skB2
#print axioms R2a7Skip.skB3
