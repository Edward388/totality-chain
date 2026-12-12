/-
  ym/R2a7Sum — T45, G56e-4b5 [T1] (R2a-7b): the eighth difference factor of R2aDiff (P(e) = e, e²) is the exact
  polynomial R2a7Coef.M_d at I = i, Y = 1 − w·q^{2i} (q = 1 − x), and is bounded by the exact-coefficient bound
      eM_d   D8_d(i) = M_d(i, 1 − w·q^{2i}, x)
      bi_d   0 ≤ w ≤ 1, 0 ≤ x, 100x ≤ 1  ⇒  |D8_d(i)| ≤ Bd_d(i, (1 − w) + 2i·x, x)
  (no truncation of q^{r²}).  Lean 4 core only, no axioms.
-/
import ym.R2a7Coef
import ym.R2aBound

namespace R2a7Sum

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

set_option maxHeartbeats 0 in
theorem eM1 (w x : R) (i : Nat) : R2aDiff.D8 K (fun e => cN K e) w (K.add K.one (K.neg x)) i =
    R2a7Coef.M1 K (cN K i) (K.add K.one (K.neg (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i))))) x := by
  rw [R2aBound.eD1 K w x i, cN_add K i 0, cN_add K i 1, cN_add K i 2, cN_add K i 3, cN_add K i 4, cN_add K i 5,
    cN_add K i 6, cN_add K i 7, cN_add K i 8]
  have eY : K.add K.one (K.neg (K.add K.one (K.neg (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i))))))
      = K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i)) := by lib_ring
  unfold R2a7Coef.M1
  rw [eY]
  rw [show (0 * 0 : Nat) = 0 from rfl, show (1 * 1 : Nat) = 1 from rfl, show (2 * 2 : Nat) = 4 from rfl, show (3 * 3 : Nat) = 9 from rfl, show (4 * 4 : Nat) = 16 from rfl, show (5 * 5 : Nat) = 25 from rfl, show (6 * 6 : Nat) = 36 from rfl, show (7 * 7 : Nat) = 49 from rfl, show (8 * 8 : Nat) = 64 from rfl]
  lib_ring

set_option maxHeartbeats 0 in
theorem eM2 (w x : R) (i : Nat) : R2aDiff.D8 K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x)) i =
    R2a7Coef.M2 K (cN K i) (K.add K.one (K.neg (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i))))) x := by
  rw [R2aBound.eD2 K w x i, cN_add K i 0, cN_add K i 1, cN_add K i 2, cN_add K i 3, cN_add K i 4, cN_add K i 5,
    cN_add K i 6, cN_add K i 7, cN_add K i 8]
  have eY : K.add K.one (K.neg (K.add K.one (K.neg (K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i))))))
      = K.mul w (pwR K (K.add K.one (K.neg x)) (2 * i)) := by lib_ring
  unfold R2a7Coef.M2
  rw [eY]
  rw [show (0 * 0 : Nat) = 0 from rfl, show (1 * 1 : Nat) = 1 from rfl, show (2 * 2 : Nat) = 4 from rfl, show (3 * 3 : Nat) = 9 from rfl, show (4 * 4 : Nat) = 16 from rfl, show (5 * 5 : Nat) = 25 from rfl, show (6 * 6 : Nat) = 36 from rfl, show (7 * 7 : Nat) = 49 from rfl, show (8 * 8 : Nat) = 64 from rfl]
  lib_ring

/-- 0 ≤ x, 100x ≤ 1 ⇒ x ≤ 1 -/
theorem x_le1 (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le (K.mul (cN K 100) x) K.one) :
    O.le x K.one := by
  have c : O.le K.zero (K.mul (cN K 99) x) := O.mul_nonneg _ _ (BDom.cnn K O h1 99) hx0
  have t := O.add_le_add _ _ _ _ (O.le_refl x) c
  have e : K.add x (K.mul (cN K 99) x) = K.mul (cN K 100) x := by
    have e100 : cN K 100 = K.add (cN K 99) (cN K 1) := cN_add K 99 1
    rw [e100]
    have c1 : cN K 1 = K.one := by unfold cN; lib_ring
    rw [c1]
    generalize cN K 99 = a
    lib_ring
  rw [e] at t
  exact O.le_trans _ _ _ (R2a7Coef.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ t hx1)

theorem bi1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one)
    (hx0 : O.le K.zero x) (hx1 : O.le (K.mul (cN K 100) x) K.one) (i : Nat) :
    O.le (K.neg (R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x))
      (R2aDiff.D8 K (fun e => cN K e) w (K.add K.one (K.neg x)) i) ∧
    O.le (R2aDiff.D8 K (fun e => cN K e) w (K.add K.one (K.neg x)) i)
      (R2a7Coef.Bd1 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x) := by
  rw [eM1 K w x i]
  have hy := R2aHelp.y_le K O h1 w x hw0 hw1 hx0 (x_le1 K O h1 x hx0 hx1) i
  have hI := BDom.cnn K O h1 i
  have ab := R2a7Coef.abs1 K O h1 h10 (cN K i) _ x hI hy.2 hx0 hx1
  have mo := R2a7Coef.mono1 K O h1 (cN K i) _ _ x hI hy.2 hy.1 hx0
  exact ⟨O.le_trans _ _ _ (R2aAbs.negle K O _ _ mo) ab.1, O.le_trans _ _ _ ab.2 mo⟩

theorem bi2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (w x : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one)
    (hx0 : O.le K.zero x) (hx1 : O.le (K.mul (cN K 100) x) K.one) (i : Nat) :
    O.le (K.neg (R2a7Coef.Bd2 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x))
      (R2aDiff.D8 K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x)) i) ∧
    O.le (R2aDiff.D8 K (fun e => K.mul (cN K e) (cN K e)) w (K.add K.one (K.neg x)) i)
      (R2a7Coef.Bd2 K (cN K i) (K.add (K.add K.one (K.neg w)) (K.mul (cN K (2 * i)) x)) x) := by
  rw [eM2 K w x i]
  have hy := R2aHelp.y_le K O h1 w x hw0 hw1 hx0 (x_le1 K O h1 x hx0 hx1) i
  have hI := BDom.cnn K O h1 i
  have ab := R2a7Coef.abs2 K O h1 h10 (cN K i) _ x hI hy.2 hx0 hx1
  have mo := R2a7Coef.mono2 K O h1 (cN K i) _ _ x hI hy.2 hy.1 hx0
  exact ⟨O.le_trans _ _ _ (R2aAbs.negle K O _ _ mo) ab.1, O.le_trans _ _ _ ab.2 mo⟩

end R2a7Sum

#print axioms R2a7Sum.eM1
#print axioms R2a7Sum.eM2
#print axioms R2a7Sum.x_le1
#print axioms R2a7Sum.bi1
#print axioms R2a7Sum.bi2
