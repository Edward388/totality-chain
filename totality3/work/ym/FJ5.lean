/-
  ym/FJ5 — T45, G56e-4b4d: assembly of comparison (B) of UMid for j ≥ 1 (written j + 1) on every window n with
  8jx ≤ 3, 0 < x = 1 − Q² ≤ 1/100, from
    good e  :=  z_e ≤ 8  ∨  (8 ≤ z_e ∧ S_e ≤ 1)       (z_e = e(e+j)x, S_e = 2e(e+j)²x²)
      — the telescoping step holds (FJ2.step on z ≤ 8, with (e+j)x ≤ 1 derived here; FJ4.step4 on the B4 region),
    the first bad index e₁ (found by le_total, by induction on n — no choice), and the tail hypothesis
    HT: Σ_{e₁ ≤ e < n} T1 ≥ −G1(0) for bad e₁ (G56e-4b4c).
  With BDom (8jx ≥ 3) this gives comparison (B) for every j ≥ 1 and every window, modulo HT.
  Lean 4 core only, no axioms.
-/
import ym.FJ4
import ym.FJ0
import ym.BDom

namespace FJ5

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def X (Q : R) : R := K.add K.one (K.neg (pwR K Q 2))

def Z (Q : R) (j e : Nat) : R := K.mul (K.mul (cN K e) (K.add (cN K e) (cN K (j + 1)))) (X K Q)

def S (Q : R) (j e : Nat) : R :=
  K.mul (cN K 2) (K.mul (K.mul (cN K e) (K.mul (K.add (cN K e) (cN K (j + 1))) (K.add (cN K e) (cN K (j + 1)))))
    (K.mul (X K Q) (X K Q)))

def good (Q : R) (j e : Nat) : Prop :=
  O.le (Z K Q j e) (cN K 8) ∨ (O.le (cN K 8) (Z K Q j e) ∧ O.le (S K Q j e) K.one)

def bad (Q : R) (j e : Nat) : Prop := O.le (cN K 8) (Z K Q j e) ∧ O.le K.one (S K Q j e)

theorem le_of_eq' (a b : R) (h : a = b) : O.le a b := by rw [h]; exact O.le_refl _

/-- (e + j)x ≤ 1 from e(e+j)x ≤ 8, 8jx ≤ 3, x ≤ 1/100: with u = ex, u² ≤ 8x ≤ 8/100, so 8u ≤ 5. -/
theorem hn_of (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (E J x : R) (hE : O.le K.zero E) (hJ : O.le K.zero J)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 100) x))))
    (hj : O.le (K.mul (cN K 8) (K.mul J x)) (cN K 3)) (he : O.le (K.mul (K.mul E (K.add E J)) x) (cN K 8)) :
    O.le (K.mul (K.add E J) x) K.one := by
  have c := fun (n : Nat) => SU2CharExp.cN_nn K O h1 n
  -- 6400 u² ≤ 512, u = E x
  have q1 := O.mul_le_mul_right _ _ _ he hx
  have q2 : O.le K.zero (K.add (K.mul (cN K 512) (K.add K.one (K.neg (K.mul (cN K 100) x))))
      (K.mul (cN K 6400) (K.add (K.mul (cN K 8) x) (K.neg (K.mul (K.mul (K.mul E (K.add E J)) x) x))))) :=
    HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (c 512) hx1) (O.mul_nonneg _ _ (c 6400) (BDom.subNN K O _ _ q1))
  have q3 : O.le K.zero (K.mul (cN K 6400) (K.mul (K.mul E J) (K.mul x x))) :=
    O.mul_nonneg _ _ (c 6400) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hE hJ) (O.mul_nonneg _ _ hx hx))
  -- (5 − 8u)(5 + 8u)·100 = 2500 − 6400u² ≥ 1988
  have q4 : O.le K.zero (K.mul (K.add (cN K 5) (K.mul (cN K 8) (K.mul E x))) (K.add (cN K 5) (K.neg (K.mul (cN K 8) (K.mul E x))))) := by
    have t := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ q2 q3) (c 1988)
    have P100 : YMChain.Pos K O (cN K 100) := B2Box.pos_succ K O h1 h10 99
    apply B2Box.nn_cancel K O _ _ P100
    refine BDom.nn_of_eq K O _ _ ?_ t
    unfold SU2Char.cN; ring_z
  have hp : YMChain.Pos K O (K.add (cN K 5) (K.mul (cN K 8) (K.mul E x))) := by
    have s := O.add_le_add _ _ _ _ (O.le_refl (cN K 5)) (O.mul_nonneg _ _ (c 8) (O.mul_nonneg _ _ hE hx))
    rw [DetChain.add_zero' K] at s
    have p5 := B2Box.pos_succ K O h1 h10 4
    refine ⟨O.le_trans _ _ _ p5.1 s, fun e => p5.2 (O.le_antisymm _ _ ?_ p5.1)⟩
    rw [e] at s; exact s
  have q5 := B2Box.nn_cancel K O _ _ hp q4
  -- 8(E + J)x = 8u + 8Jx ≤ 5 + 3
  have q6 := HeatGoodL.add_nn K O _ _ q5 (BDom.subNN K O _ _ hj)
  apply DiagCIg.le_of_sub K O
  have P8 : YMChain.Pos K O (cN K 8) := B2Box.pos_succ K O h1 h10 7
  apply B2Box.nn_cancel K O _ _ P8
  refine BDom.nn_of_eq K O _ _ ?_ q6
  unfold SU2Char.cN; ring_z

theorem step_good (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hxp : YMChain.Pos K O (X K Q)) (hx1 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 100) (X K Q)))))
    (j : Nat) (hj : O.le (K.mul (cN K 8) (K.mul (cN K (j + 1)) (X K Q))) (cN K 3)) (e : Nat) (hg : good K O Q j e) :
    O.le (K.add (FJ2.G1 K Q j e) (K.neg (FJ2.G1 K Q j (e + 1)))) (FJ2.T1 K Q j e) := by
  cases hg with
  | inl hz =>
    exact FJ2.step K O h1 h10 Q hQ0 hQ1 hxp hx1 j e hj hz
      (hn_of K O h1 h10 _ _ _ (SU2CharExp.cN_nn K O h1 e) (SU2CharExp.cN_nn K O h1 (j + 1)) hxp.1 hx1 hj hz)
  | inr h => exact FJ4.step4 K O h1 h10 Q hQ0 hQ1 hxp hx1 j e h.1 h.2

theorem good_or_bad (Q : R) (j e : Nat) : good K O Q j e ∨ bad K O Q j e := by
  cases O.le_total (Z K Q j e) (cN K 8) with
  | inl h => exact Or.inl (Or.inl h)
  | inr h =>
    cases O.le_total (S K Q j e) K.one with
    | inl h' => exact Or.inl (Or.inr ⟨h, h'⟩)
    | inr h' => exact Or.inr ⟨h, h'⟩

/-- the first bad index, by induction on the window (no choice) -/
theorem split (Q : R) (j : Nat) : ∀ n, (∀ e, e + 1 ≤ n → good K O Q j e) ∨
    ∃ e1, e1 + 1 ≤ n ∧ (∀ e, e + 1 ≤ e1 → good K O Q j e) ∧ bad K O Q j e1
  | 0 => Or.inl (fun e h => absurd h (Nat.not_succ_le_zero e))
  | n + 1 => by
    cases split Q j n with
    | inl hall =>
      cases good_or_bad K O Q j n with
      | inl hg =>
        refine Or.inl (fun e he => ?_)
        cases Nat.lt_or_ge e n with
        | inl hl => exact hall e hl
        | inr hge =>
          have hen : e = n := Nat.le_antisymm (Nat.le_of_succ_le_succ he) hge
          rw [hen]; exact hg
      | inr hb => exact Or.inr ⟨n, Nat.le_refl _, hall, hb⟩
    | inr h =>
      cases h with
      | intro e1 h' => exact Or.inr ⟨e1, Nat.le_succ_of_le h'.1, h'.2.1, h'.2.2⟩

theorem not_bad0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (j : Nat) : ¬ bad K O Q j 0 := by
  intro hb
  have e0 : Z K Q j 0 = K.zero := by
    show K.mul (K.mul K.zero (K.add K.zero (cN K (j + 1)))) (X K Q) = K.zero
    generalize cN K (j + 1) = a; generalize X K Q = b; lib_ring
  have h := hb.1
  rw [e0] at h
  have p := B2Box.pos_succ K O h1 h10 7
  exact p.2 (O.le_antisymm _ _ h p.1)

/-- **comparison (B) for j ≥ 1 on every window with 8jx ≤ 3**, given the tail bound HT (G56e-4b4c). -/
theorem b_any (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hxp : YMChain.Pos K O (X K Q)) (hx1 : O.le K.zero (K.add K.one (K.neg (K.mul (cN K 100) (X K Q)))))
    (j : Nat) (hj : O.le (K.mul (cN K 8) (K.mul (cN K (j + 1)) (X K Q))) (cN K 3))
    (HT : ∀ e1 n, e1 + 1 ≤ n → bad K O Q j e1 →
      O.le (K.neg (FJ2.G1 K Q j 0)) (K.add (QBinom.sumN K (FJ2.T1 K Q j) n) (K.neg (QBinom.sumN K (FJ2.T1 K Q j) e1))))
    (n : Nat) :
    O.le (K.mul (pwR K Q (4 * (j + 1) + 2)) (DiagWin.Ew K Q (j + 1) n)) (DiagWin.Ew K Q (j + 1 + 1) n) := by
  have st := fun e (hg : good K O Q j e) => step_good K O h1 h10 Q hQ0 hQ1 hxp hx1 j hj e hg
  have hT : O.le K.zero (QBinom.sumN K (FJ2.T1 K Q j) n) := by
    cases n with
    | zero => exact O.le_refl _
    | succ m =>
      cases split K O Q j (m + 1) with
      | inl hall =>
        have tb := FJ0.tele_b K O (FJ2.T1 K Q j) (FJ2.G1 K Q j) (m + 1) (fun e he => st e (hall e he))
        have s := O.add_le_add _ _ _ _ (FJ2.G0_nn K O h1 Q hQ0 hxp.1 j) (B2Box.sub_nn K O _ _ (FJ2.G_np K O h1 Q hQ0 hxp.1 j m))
        refine O.le_trans _ _ _ (le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (O.le_trans _ _ _ (le_of_eq' K O _ _ ?_) tb))
        · lib_ring
        · generalize FJ2.G1 K Q j 0 = u; generalize FJ2.G1 K Q j (m + 1) = v; lib_ring
      | inr h =>
        cases h with
        | intro e1 h' =>
          cases e1 with
          | zero => exact absurd h'.2.2 (not_bad0 K O h1 h10 Q j)
          | succ f =>
            have tb := FJ0.tele_b K O (FJ2.T1 K Q j) (FJ2.G1 K Q j) (f + 1) (fun e he => st e (h'.2.1 e he))
            have tl := HT (f + 1) (m + 1) h'.1 h'.2.2
            have s := O.add_le_add _ _ _ _ tb tl
            have g := B2Box.sub_nn K O _ _ (FJ2.G_np K O h1 Q hQ0 hxp.1 j f)
            refine O.le_trans _ _ _ g (O.le_trans _ _ _ (le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (le_of_eq' K O _ _ ?_)))
            · generalize FJ2.G1 K Q j 0 = u; generalize FJ2.G1 K Q j (f + 1) = v; lib_ring
            · generalize QBinom.sumN K (FJ2.T1 K Q j) (m + 1) = a; generalize QBinom.sumN K (FJ2.T1 K Q j) (f + 1) = b
              lib_ring
  have hF : O.le K.zero (K.mul (cN K 54867456000) (QBinom.sumN K (BRed7.bT K Q (j + 1)) n)) := by
    rw [← FJ2.sum_T]; exact hT
  exact BRed7.b_red K O h1 Q hQ0 hQ1 (j + 1) n (B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 54867455999) hF)

end FJ5

#print axioms FJ5.le_of_eq'
#print axioms FJ5.hn_of
#print axioms FJ5.step_good
#print axioms FJ5.good_or_bad
#print axioms FJ5.split
#print axioms FJ5.not_bad0
#print axioms FJ5.b_any
