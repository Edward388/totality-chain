/-
  ym/VGap — T45, G56e-4b5f: the v side of the window ratio reduced to the u side.
  For any f and W_p(j) = Σ_{e<p} f(2e+j):
      vg(p,j) = W_p(j+1)W_{p+1}(j+1) − W_p(j+2)W_{p+1}(j)
              = ug(p,j) + E          (peel the last term of W_{p+1})
              = −ug(p,j+1) + C        (peel the first term of W_{p+1}),
  with ug(p,j) = W_p(j+1)² − W_p(j)W_p(j+2).  Hence 2·vg = (ug(p,j) − ug(p,j+1)) + (C + E), and for
  f = g = 2k·y^{k²} (VSum.ce_nn: C + E ≥ 0) the v gap is ≥ 0 as soon as ug(p,j+1) ≤ ug(p,j).
  Lean 4 core only, no axioms.
-/
import ym.VSum
import ym.DiagStep

namespace VGap

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def W (f : Nat → R) (p j : Nat) : R := QBinom.sumN K (fun e => f (2 * e + j)) p

def ug (f : Nat → R) (p j : Nat) : R :=
  K.add (K.mul (W K f p (j + 1)) (W K f p (j + 1))) (K.neg (K.mul (W K f p j) (W K f p (j + 2))))

def vg (f : Nat → R) (p j : Nat) : R :=
  K.add (K.mul (W K f p (j + 1)) (W K f (p + 1) (j + 1))) (K.neg (K.mul (W K f p (j + 2)) (W K f (p + 1) j)))

def Csum (f : Nat → R) (p j : Nat) : R :=
  QBinom.sumN K (fun e => K.add (K.mul (f (j + (2 * e + 1))) (f (j + 1))) (K.neg (K.mul (f (j + (2 * e + 1) + 1)) (f j)))) p

def Esum (f : Nat → R) (p j : Nat) : R :=
  QBinom.sumN K (fun e => K.add (K.mul (f (j + 1 + 2 * e)) (f (j + 1 + 2 * p))) (K.neg (K.mul (f (j + 2 + 2 * e)) (f (j + 2 * p))))) p

theorem sum_mul_r (h : Nat → R) (c : R) : ∀ n, K.mul (QBinom.sumN K h n) c = QBinom.sumN K (fun e => K.mul (h e) c) n
  | 0 => by show K.mul K.zero c = K.zero; lib_ring
  | n + 1 => by
    show K.mul (K.add (QBinom.sumN K h n) (h n)) c = K.add (QBinom.sumN K (fun e => K.mul (h e) c) n) (K.mul (h n) c)
    rw [← sum_mul_r h c n]; lib_ring

theorem sum_sub (a b : Nat → R) : ∀ n,
    K.add (QBinom.sumN K a n) (K.neg (QBinom.sumN K b n)) = QBinom.sumN K (fun e => K.add (a e) (K.neg (b e))) n
  | 0 => by show K.add K.zero (K.neg K.zero) = K.zero; lib_ring
  | n + 1 => by
    show K.add (K.add (QBinom.sumN K a n) (a n)) (K.neg (K.add (QBinom.sumN K b n) (b n)))
      = K.add (QBinom.sumN K (fun e => K.add (a e) (K.neg (b e))) n) (K.add (a n) (K.neg (b n)))
    rw [← sum_sub a b n]; lib_ring

theorem W_last (f : Nat → R) (p j : Nat) : W K f (p + 1) j = K.add (W K f p j) (f (j + 2 * p)) := by
  show K.add (W K f p j) (f (2 * p + j)) = K.add (W K f p j) (f (j + 2 * p))
  rw [show 2 * p + j = j + 2 * p by lib_nat]

theorem W_first (f : Nat → R) (p j : Nat) : W K f (p + 1) j = K.add (f j) (W K f p (j + 2)) := by
  unfold W
  rw [VSum.shift K _ p, QBinom.sumN_ext K (fun e => f (2 * (e + 1) + j)) (fun e => f (2 * e + (j + 2)))
    (fun e => by show f (2 * (e + 1) + j) = f (2 * e + (j + 2)); rw [show 2 * (e + 1) + j = 2 * e + (j + 2) by lib_nat]) p,
    show 2 * 0 + j = j by lib_nat]

theorem vg_E (f : Nat → R) (p j : Nat) : vg K f p j = K.add (ug K f p j) (Esum K f p j) := by
  have hE : K.add (K.mul (W K f p (j + 1)) (f (j + 1 + 2 * p))) (K.neg (K.mul (W K f p (j + 2)) (f (j + 2 * p))))
      = Esum K f p j := by
    unfold W Esum
    rw [sum_mul_r, sum_mul_r, sum_sub]
    exact QBinom.sumN_ext K _ _ (fun e => by
      show K.add (K.mul (f (2 * e + (j + 1))) (f (j + 1 + 2 * p))) (K.neg (K.mul (f (2 * e + (j + 2))) (f (j + 2 * p))))
        = K.add (K.mul (f (j + 1 + 2 * e)) (f (j + 1 + 2 * p))) (K.neg (K.mul (f (j + 2 + 2 * e)) (f (j + 2 * p))))
      rw [show 2 * e + (j + 1) = j + 1 + 2 * e by lib_nat, show 2 * e + (j + 2) = j + 2 + 2 * e by lib_nat]) p
  unfold vg ug
  rw [W_last K f p (j + 1), W_last K f p j, ← hE]
  lib_ring

theorem vg_C (f : Nat → R) (p j : Nat) : vg K f p j = K.add (K.neg (ug K f p (j + 1))) (Csum K f p j) := by
  have hC : K.add (K.mul (W K f p (j + 1)) (f (j + 1))) (K.neg (K.mul (W K f p (j + 2)) (f j))) = Csum K f p j := by
    unfold W Csum
    rw [sum_mul_r, sum_mul_r, sum_sub]
    exact QBinom.sumN_ext K _ _ (fun e => by
      show K.add (K.mul (f (2 * e + (j + 1))) (f (j + 1))) (K.neg (K.mul (f (2 * e + (j + 2))) (f j)))
        = K.add (K.mul (f (j + (2 * e + 1))) (f (j + 1))) (K.neg (K.mul (f (j + (2 * e + 1) + 1)) (f j)))
      rw [show 2 * e + (j + 1) = j + (2 * e + 1) by lib_nat, show 2 * e + (j + 2) = j + (2 * e + 1) + 1 by lib_nat]) p
  unfold vg ug
  rw [W_first K f p (j + 1), W_first K f p j, ← hC, show j + 1 + 1 = j + 2 by lib_nat, show j + 1 + 2 = j + 3 by lib_nat]
  lib_ring

theorem half (a : R) (h : O.le K.zero (K.add a a)) : O.le K.zero a := by
  cases O.le_total K.zero a with
  | inl h' => exact h'
  | inr h' =>
    have s := O.add_le_add _ _ _ _ (O.le_refl a) h'
    exact O.le_trans _ _ _ h (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ (by lib_ring)))

theorem v_of_u (f : Nat → R) (p j : Nat) (hCE : O.le K.zero (K.add (Csum K f p j) (Esum K f p j)))
    (hu : O.le (ug K f p (j + 1)) (ug K f p j)) : O.le K.zero (vg K f p j) := by
  have s := O.add_le_add _ _ _ _ (AltSum.le_sub K O _ _ hu) hCE
  refine half K O _ (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_)))
  have e2 : K.add (vg K f p j) (vg K f p j)
      = K.add (K.add (ug K f p j) (Esum K f p j)) (K.add (K.neg (ug K f p (j + 1))) (Csum K f p j)) := by
    rw [← vg_E K f p j, ← vg_C K f p j]
  rw [e2]
  lib_ring

/-- **v step**: for g(k) = 2k·y^{k²}, 0 ≤ y ≤ 1, the v gap is ≥ 0 whenever the u gap does not increase. -/
theorem v_step (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (p j : Nat)
    (hu : O.le (ug K (VFourG.g K y) p (j + 1)) (ug K (VFourG.g K y) p j)) : O.le K.zero (vg K (VFourG.g K y) p j) :=
  v_of_u K O _ p j (VSum.ce_nn K O h1 y hy0 hy1 j p) hu

/-- FF (DiagStep) is g at y = Q². -/
theorem ff_g (Q : R) (k : Nat) : DiagStep.FF K Q k = VFourG.g K (pwR K Q 2) k := by
  show K.mul (cN K (2 * k)) (pwR K Q (2 * k * k)) = K.mul (cN K (2 * k)) (pwR K (pwR K Q 2) (k * k))
  rw [show 2 * k * k = 2 * (k * k) by lib_nat, GaussMom.pw_pow]

end VGap

#print axioms VGap.sum_mul_r
#print axioms VGap.sum_sub
#print axioms VGap.W_last
#print axioms VGap.W_first
#print axioms VGap.vg_E
#print axioms VGap.vg_C
#print axioms VGap.half
#print axioms VGap.v_of_u
#print axioms VGap.v_step
#print axioms VGap.ff_g
