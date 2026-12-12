/-
  ym/WilsonTailN — T45, G76b4: the tail condition of WilsonTailV.vv_poly from two Nat inequalities.
  With S = K' + 2, 0 ≤ y ≤ Y, 8Y ≤ S² and 2·2^{2S}·Y^S ≤ ((S−1)!)²:
      Σ_{i<n} 2^{2s} y^s / ((s−1)!)² ≤ 1   (s = i + S),
  because consecutive terms of the majorant u_i = 2^{2s}Y^s/((s−1)!)² halve (2u_{i+1} ≤ u_i ⇔ 8Y ≤ s²),
  so Σ_{i<n} u_i + 2u_n ≤ 2u_0 ≤ 1. Lean 4 core only, no axioms.
-/
import ym.WilsonTailV
import ym.SU2Strong4D
import ym.CertSound

namespace WilsonTailN

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the majorant term -/
def u (Y K' i : Nat) : R :=
  K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2)) * Y ^ (i + K' + 2)))
    (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1))))

theorem u_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Y K' i : Nat) : O.le K.zero (u K O F Y K' i) := by
  have p := WilsonTuranF.fpos K O h1 h10 (i + K' + 1) (i + K' + 1)
  exact O.mul_nonneg _ _ (cN_nn K O h1 _) (F.inv_pos _ p.1 p.2)

/-- consecutive majorant terms halve -/
theorem u_half (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Y K' i : Nat) (hS : 8 * Y ≤ (K' + 2) * (K' + 2)) :
    O.le (K.add (u K O F Y K' (i + 1)) (u K O F Y K' (i + 1))) (u K O F Y K' i) := by
  unfold u
  have e : K.add (K.mul (cN K (2 ^ ((i + 1 + K' + 2) + (i + 1 + K' + 2)) * Y ^ (i + 1 + K' + 2)))
        (F.inv (cN K (fact (i + 1 + K' + 1) * fact (i + 1 + K' + 1)))))
      (K.mul (cN K (2 ^ ((i + 1 + K' + 2) + (i + 1 + K' + 2)) * Y ^ (i + 1 + K' + 2)))
        (F.inv (cN K (fact (i + 1 + K' + 1) * fact (i + 1 + K' + 1)))))
      = K.mul (cN K (2 * (2 ^ ((i + 1 + K' + 2) + (i + 1 + K' + 2)) * Y ^ (i + 1 + K' + 2))))
        (F.inv (cN K (fact (i + 1 + K' + 1) * fact (i + 1 + K' + 1)))) := by
    rw [cN_mul K 2, show cN K 2 = K.add K.one K.one by unfold cN; lib_ring]; lib_ring
  rw [e]
  refine WilsonTailV.frac_le K O F h1 h10 _ _ _ _ (Nat.mul_le_mul (fact_pos _) (fact_pos _))
    (Nat.mul_le_mul (fact_pos _) (fact_pos _)) ?_
  rw [show (i + 1 + K' + 2) + (i + 1 + K' + 2) = (i + K' + 2) + (i + K' + 2) + 2 by lib_nat,
    show i + 1 + K' + 2 = (i + K' + 2) + 1 by lib_nat, show i + 1 + K' + 1 = (i + K' + 1) + 1 by lib_nat]
  show 2 * (2 ^ ((i + K' + 2) + (i + K' + 2)) * 2 * 2 * (Y ^ (i + K' + 2) * Y))
      * (fact (i + K' + 1) * fact (i + K' + 1))
    ≤ 2 ^ ((i + K' + 2) + (i + K' + 2)) * Y ^ (i + K' + 2)
      * (fact (i + K' + 1) * (i + K' + 1 + 1) * (fact (i + K' + 1) * (i + K' + 1 + 1)))
  generalize 2 ^ ((i + K' + 2) + (i + K' + 2)) = P
  generalize Y ^ (i + K' + 2) = Z
  generalize fact (i + K' + 1) = G
  have hs : 8 * Y ≤ (i + K' + 1 + 1) * (i + K' + 1 + 1) := by
    refine Nat.le_trans hS (Nat.mul_le_mul ?_ ?_) <;>
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_left K' i))
  have w := Nat.mul_le_mul_left (P * Z * (G * G)) hs
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans w (Nat.le_of_eq ?_))
  · lib_nat
  · lib_nat

/-- Σ_{i<n} u_{i} + 2u_n ≤ 2u_0 (shifted start j) -/
theorem u_sum (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Y K' : Nat) (hS : 8 * Y ≤ (K' + 2) * (K' + 2)) :
    ∀ n, O.le (K.add (sumN K (fun i => u K O F Y K' i) n) (K.add (u K O F Y K' n) (u K O F Y K' n)))
      (K.add (u K O F Y K' 0) (u K O F Y K' 0))
  | 0 => by
    show O.le (K.add K.zero _) _
    rw [K.zero_add]; exact O.le_refl _
  | n + 1 => by
    have ih := u_sum h1 h10 Y K' hS n
    have hh := u_half K O F h1 h10 Y K' n hS
    have a := O.add_le_add _ _ _ _ (O.le_refl (K.add (sumN K (fun i => u K O F Y K' i) n) (u K O F Y K' n))) hh
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) ih))
    · show K.add (K.add (sumN K (fun i => u K O F Y K' i) n) (u K O F Y K' n)) _ = _
      rfl
    · lib_ring

/-- **the tail condition of vv_poly** -/
theorem tail_ok (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Y K' n : Nat) (y : R) (hy : O.le K.zero y)
    (hyY : O.le y (cN K Y)) (hS : 8 * Y ≤ (K' + 2) * (K' + 2))
    (h0 : 2 * (2 ^ ((K' + 2) + (K' + 2)) * Y ^ (K' + 2)) ≤ fact (K' + 1) * fact (K' + 1)) :
    O.le (sumN K (fun i => K.mul (K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2))))
        (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1))))) (pwR K y (i + K' + 2))) n) K.one := by
  have term : ∀ i, O.le (K.mul (K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2))))
        (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1))))) (pwR K y (i + K' + 2))) (u K O F Y K' i) := fun i => by
    unfold u
    have p := WilsonTuranF.fpos K O h1 h10 (i + K' + 1) (i + K' + 1)
    have pm := SU2Strong4D.pw_mono K O h1 y (cN K Y) hy hyY (i + K' + 2)
    rw [← CertSound.cN_pow K Y] at pm
    have w := WilsonTailV.lmul K O _ _ _ (O.mul_nonneg _ _ (cN_nn K O h1 (2 ^ ((i + K' + 2) + (i + K' + 2))))
      (F.inv_pos _ p.1 p.2)) pm
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
    · lib_ring
    · rw [cN_mul K (2 ^ ((i + K' + 2) + (i + K' + 2))) (Y ^ (i + K' + 2))]; lib_ring
  have s1 := Lagrange.sum_le_lt K O _ _ n (fun i _ => term i)
  have s2 := u_sum K O F h1 h10 Y K' hS n
  have un := u_nn K O F h1 h10 Y K' n
  have s3 : O.le (sumN K (fun i => u K O F Y K' i) n) (K.add (u K O F Y K' 0) (u K O F Y K' 0)) := by
    refine O.le_trans _ _ _ ?_ s2
    have := O.add_le_add _ _ _ _ (O.le_refl (sumN K (fun i => u K O F Y K' i) n)) (TopLC.add_nn K O _ _ un un)
    rw [show K.add (sumN K (fun i => u K O F Y K' i) n) K.zero = sumN K (fun i => u K O F Y K' i) n by lib_ring] at this
    exact this
  have s4 : O.le (K.add (u K O F Y K' 0) (u K O F Y K' 0)) K.one := by
    unfold u
    have p := WilsonTuranF.fpos K O h1 h10 (0 + K' + 1) (0 + K' + 1)
    have f := WilsonTailV.frac_le K O F h1 h10 (2 * (2 ^ ((0 + K' + 2) + (0 + K' + 2)) * Y ^ (0 + K' + 2)))
      (fact (0 + K' + 1) * fact (0 + K' + 1)) 1 1 (Nat.mul_le_mul (fact_pos _) (fact_pos _)) (Nat.le_refl 1)
      (by rw [show 0 + K' + 2 = K' + 2 by lib_nat, show 0 + K' + 1 = K' + 1 by lib_nat]
          refine Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans h0 (Nat.le_of_eq (by lib_nat))))
    have i1 : F.inv K.one = K.one := by
      have := F.mul_inv K.one h10
      rw [K.one_mul] at this; exact this
    rw [show cN K 1 = K.one by unfold cN; lib_ring, i1, cN_mul K 2, show cN K 2 = K.add K.one K.one by unfold cN; lib_ring] at f
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ f (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
  exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ s3 s4)

end WilsonTailN

#print axioms WilsonTailN.u_nn
#print axioms WilsonTailN.u_half
#print axioms WilsonTailN.u_sum
#print axioms WilsonTailN.tail_ok
