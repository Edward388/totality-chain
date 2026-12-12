/-
  ym/Lambert — T45, G44 route 8 (Lambert series by telescoping, no analysis): with x_{n+1} = Q² x_n ≥ 0, 0 ≤ Q² ≤ 1,
    Σ_{n<N} (1 − Q²) x_n / (1 + x_n)²  ≤  1/(1 + x_N) − 1/(1 + x_0)  ≤  1 − 1/(1 + x_0),
  so for x_0 = Q:  (1 − Q²)·S₊/2 ≤ Q/(1+Q), the uniform margin in the heat bond-moving inequality. Lean 4 core only, no axioms.
-/
import ym.AltSum

namespace Lambert

open YMChain

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem pos_ne (h10 : K.one ≠ K.zero) (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) : K.add K.one x ≠ K.zero := by
  intro e
  have h := O.add_le_add _ _ _ _ (O.le_refl K.one) hx
  rw [DetChain.add_zero', e] at h
  exact h10 (O.le_antisymm _ _ h h1)

theorem one_pos (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x) : O.le K.zero (K.add K.one x) := by
  have h := O.add_le_add _ _ _ _ h1 hx; rw [K.zero_add] at h; exact h

/-- inverse is antitone on positives -/
theorem inv_anti (a b : R) (ha : O.le K.zero a) (hane : a ≠ K.zero) (hb : b ≠ K.zero) (hab : O.le a b) :
    O.le (F.inv b) (F.inv a) := by
  have hb0 : O.le K.zero b := O.le_trans _ _ _ ha hab
  have nn : O.le K.zero (K.mul (F.inv a) (F.inv b)) := O.mul_nonneg _ _ (F.inv_pos a ha hane) (F.inv_pos b hb0 hb)
  have s := O.mul_le_mul_right _ _ _ hab nn
  have e1 : K.mul a (K.mul (F.inv a) (F.inv b)) = F.inv b := by
    rw [show K.mul a (K.mul (F.inv a) (F.inv b)) = K.mul (K.mul a (F.inv a)) (F.inv b) by lib_ring, F.mul_inv a hane, K.one_mul]
  have e2 : K.mul b (K.mul (F.inv a) (F.inv b)) = F.inv a := by
    rw [show K.mul b (K.mul (F.inv a) (F.inv b)) = K.mul (K.mul b (F.inv b)) (F.inv a) by lib_ring, F.mul_inv b hb, K.one_mul]
  rw [e1, e2] at s; exact s

/-- one Lambert term below one telescoping step -/
theorem term (h10 : K.one ≠ K.zero) (h1 : O.le K.zero K.one) (q2 x : R) (hx : O.le K.zero x) (hq0 : O.le K.zero q2)
    (hq1 : O.le q2 K.one) :
    O.le (K.mul (K.mul (K.add K.one (K.neg q2)) x) (K.mul (F.inv (K.add K.one x)) (F.inv (K.add K.one x))))
      (K.add (F.inv (K.add K.one (K.mul q2 x))) (K.neg (F.inv (K.add K.one x)))) := by
  have hA0 : O.le K.zero (K.mul q2 x) := O.mul_nonneg _ _ hq0 hx
  have hAx : O.le (K.mul q2 x) x := by have := O.mul_le_mul_right _ _ _ hq1 hx; rw [K.one_mul] at this; exact this
  have hAB : O.le (K.add K.one (K.mul q2 x)) (K.add K.one x) := O.add_le_add _ _ _ _ (O.le_refl _) hAx
  have nA := pos_ne K O h10 h1 _ hA0
  have nB := pos_ne K O h10 h1 _ hx
  have hb := inv_anti K O F _ _ (one_pos K O h1 _ hA0) nA nB hAB
  have hd : O.le K.zero (K.add (K.add K.one x) (K.neg (K.add K.one (K.mul q2 x)))) := AltSum.le_sub K O _ _ hAB
  have nnb := F.inv_pos _ (one_pos K O h1 _ hx) nB
  have s := O.mul_le_mul_right _ _ _ hb (O.mul_nonneg _ _ hd nnb)
  have iA := F.mul_inv _ nA
  have iB := F.mul_inv _ nB
  generalize F.inv (K.add K.one (K.mul q2 x)) = a at s iA ⊢
  generalize F.inv (K.add K.one x) = b at s iB nnb ⊢
  have eL : K.mul (K.mul (K.add K.one (K.neg q2)) x) (K.mul b b)
      = K.mul b (K.mul (K.add (K.add K.one x) (K.neg (K.add K.one (K.mul q2 x)))) b) := by lib_ring
  have eR : K.add a (K.neg b) = K.mul a (K.mul (K.add (K.add K.one x) (K.neg (K.add K.one (K.mul q2 x)))) b) := by
    have : K.mul a (K.mul (K.add (K.add K.one x) (K.neg (K.add K.one (K.mul q2 x)))) b)
        = K.add (K.mul a (K.mul (K.add K.one x) b)) (K.neg (K.mul b (K.mul (K.add K.one (K.mul q2 x)) a))) := by lib_ring
    rw [this, iB, show K.mul (K.add K.one (K.mul q2 x)) a = K.one from iA]; lib_ring
  rw [eL, eR]; exact s

/-- Lambert partial sum Σ_{n<N} (1−Q²) x_n/(1+x_n)², x_n = q2ⁿ x₀ -/
def lam (q2 : R) : R → Nat → R
  | _, 0 => K.zero
  | x, N + 1 => K.add (K.mul (K.mul (K.add K.one (K.neg q2)) x) (K.mul (F.inv (K.add K.one x)) (F.inv (K.add K.one x))))
      (lam q2 (K.mul q2 x) N)

/-- **telescoping bound** -/
theorem lam_le (h10 : K.one ≠ K.zero) (h1 : O.le K.zero K.one) (q2 : R) (hq0 : O.le K.zero q2) (hq1 : O.le q2 K.one) :
    ∀ N x, O.le K.zero x → O.le (lam K O F q2 x N) (K.add K.one (K.neg (F.inv (K.add K.one x))))
  | 0, x, hx => by
    show O.le K.zero _
    apply AltSum.le_sub K O
    have := inv_anti K O F K.one (K.add K.one x) h1 h10 (pos_ne K O h10 h1 x hx)
      (by have := O.add_le_add _ _ _ _ (O.le_refl K.one) hx; rw [DetChain.add_zero'] at this; exact this)
    have e : F.inv K.one = K.one := by
      have := F.mul_inv K.one h10; rw [K.one_mul] at this; exact this
    rw [e] at this; exact this
  | N + 1, x, hx => by
    have hqx : O.le K.zero (K.mul q2 x) := O.mul_nonneg _ _ hq0 hx
    have ih := lam_le h10 h1 q2 hq0 hq1 N (K.mul q2 x) hqx
    have t := term K O F h10 h1 q2 x hx hq0 hq1
    have s := O.add_le_add _ _ _ _ t ih
    show O.le (K.add _ (lam K O F q2 (K.mul q2 x) N)) _
    have e : K.add (K.add (F.inv (K.add K.one (K.mul q2 x))) (K.neg (F.inv (K.add K.one x))))
        (K.add K.one (K.neg (F.inv (K.add K.one (K.mul q2 x))))) = K.add K.one (K.neg (F.inv (K.add K.one x))) := by lib_ring
    rw [e] at s; exact s

end Lambert

#print axioms Lambert.inv_anti
#print axioms Lambert.term
#print axioms Lambert.lam_le
