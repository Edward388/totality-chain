/-
  ym/WilsonLow — T45, MK-start: consecutive Wilson coefficients from below, at every β and for every truncation.
  With A_m = c_m/(m+1) (ym/WilsonTuranF) the Bessel recurrence holds exactly for the truncated sums:
    alpha_rec   α(m, k+1) = (m+2) α(m+1, k+1) + α(m+2, k)
    A_rec       t A_m(N+1) = (m+2) A_{m+1}(N+1) + t A_{m+2}(N)
    A_low       **t A_m ≤ (m + 2 + t) A_{m+1}**  for 2t ≤ N + 2 (with A nonincreasing, ym/WilsonANonT)
    c_low       the same for the coefficients: t c_m ≤ (m + 2 + t) c_{m+1}
  Together with (m+1) c_{m+1} ≤ t c_m (ym/WilsonHalf.wc_ratio) this fixes the ratios from both sides; ym/RowLow.row_half needs the
  lower one for the row coefficients.  Lean 4 core only, no axioms.
-/
import ym.WilsonANonT
import ym.WilsonGood
import ym.B2Box
import ym.UVRec

namespace WilsonLow

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp WilsonTuranF

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- 1/a = b/(a b) -/
theorem inv_shift (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    F.inv (cN K a) = K.mul (F.inv (cN K (a * b))) (cN K b) := by
  have pa := pos_of_ge_one K O h1 h10 a ha
  have pab := pos_of_ge_one K O h1 h10 (a * b) (Nat.mul_le_mul ha hb)
  have i1 := F.mul_inv _ pa.2
  have i2 := F.mul_inv _ pab.2
  rw [cN_mul] at i2 ⊢
  generalize F.inv (K.mul (cN K a) (cN K b)) = j at i2 ⊢
  generalize F.inv (cN K a) = i at i1 ⊢
  generalize cN K a = x at i1 i2
  generalize cN K b = y at i2 ⊢
  have e : i = K.mul i (K.mul (K.mul x y) j) := by rw [i2]; lib_ring
  rw [e, show K.mul i (K.mul (K.mul x y) j) = K.mul (K.mul x i) (K.mul j y) by lib_ring, i1]
  lib_ring

/-- **the recurrence of the coefficients** -/
theorem alpha_rec (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m k : Nat) :
    α K O F m (k + 1) = K.add (K.mul (cN K (m + 2)) (α K O F (m + 1) (k + 1))) (α K O F (m + 2) k) := by
  unfold α
  have e1 : fact (k + 1) * fact (m + (k + 1) + 1) * (m + 2 + (k + 1)) = fact (k + 1) * fact (m + 1 + (k + 1) + 1) := by
    rw [show m + 1 + (k + 1) + 1 = (m + (k + 1) + 1) + 1 by lib_nat]
    show fact (k + 1) * fact (m + (k + 1) + 1) * (m + 2 + (k + 1)) = fact (k + 1) * (fact (m + (k + 1) + 1) * (m + (k + 1) + 1 + 1))
    generalize fact (k + 1) = u
    generalize fact (m + (k + 1) + 1) = v
    lib_nat
  have e2 : fact k * fact (m + 2 + k + 1) * (k + 1) = fact (k + 1) * fact (m + 1 + (k + 1) + 1) := by
    rw [show m + 1 + (k + 1) + 1 = m + 2 + k + 1 by lib_nat]
    show fact k * fact (m + 2 + k + 1) * (k + 1) = fact k * (k + 1) * fact (m + 2 + k + 1)
    generalize fact k = u
    generalize fact (m + 2 + k + 1) = v
    lib_nat
  rw [inv_shift K O F h1 h10 (fact (k + 1) * fact (m + (k + 1) + 1)) (m + 2 + (k + 1)) (Nat.mul_le_mul (fact_pos _) (fact_pos _))
      (Nat.succ_le_succ (Nat.zero_le _)), e1,
    inv_shift K O F h1 h10 (fact k * fact (m + 2 + k + 1)) (k + 1) (Nat.mul_le_mul (fact_pos _) (fact_pos _))
      (Nat.succ_le_succ (Nat.zero_le _)), e2, cN_add K (m + 2) (k + 1)]
  generalize F.inv (cN K (fact (k + 1) * fact (m + 1 + (k + 1) + 1))) = i
  generalize cN K (m + 2) = a
  generalize cN K (k + 1) = b
  lib_ring

theorem S_rec (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (y : R) (m : Nat) : ∀ N,
    sumN K (fun k => K.mul (α K O F m k) (pwR K y k)) (N + 1)
      = K.add (K.mul (cN K (m + 2)) (sumN K (fun k => K.mul (α K O F (m + 1) k) (pwR K y k)) (N + 1)))
          (K.mul y (sumN K (fun k => K.mul (α K O F (m + 2) k) (pwR K y k)) N))
  | 0 => by
    have a := WilsonANon.alpha_step K O F h1 h10 m 0
    show K.add K.zero (K.mul (α K O F m 0) K.one)
      = K.add (K.mul (cN K (m + 2)) (K.add K.zero (K.mul (α K O F (m + 1) 0) K.one))) (K.mul y K.zero)
    rw [← a, show m + 0 + 2 = m + 2 from rfl]
    generalize α K O F (m + 1) 0 = u
    generalize cN K (m + 2) = v
    lib_ring
  | N + 1 => by
    have ih := S_rec h1 h10 y m N
    have a := alpha_rec K O F h1 h10 m N
    show K.add (sumN K (fun k => K.mul (α K O F m k) (pwR K y k)) (N + 1)) (K.mul (α K O F m (N + 1)) (K.mul (pwR K y N) y))
      = K.add (K.mul (cN K (m + 2)) (K.add (sumN K (fun k => K.mul (α K O F (m + 1) k) (pwR K y k)) (N + 1))
          (K.mul (α K O F (m + 1) (N + 1)) (K.mul (pwR K y N) y))))
        (K.mul y (K.add (sumN K (fun k => K.mul (α K O F (m + 2) k) (pwR K y k)) N) (K.mul (α K O F (m + 2) N) (pwR K y N))))
    rw [ih, a]
    generalize sumN K (fun k => K.mul (α K O F (m + 1) k) (pwR K y k)) (N + 1) = s1
    generalize sumN K (fun k => K.mul (α K O F (m + 2) k) (pwR K y k)) N = s2
    generalize α K O F (m + 1) (N + 1) = a1
    generalize α K O F (m + 2) N = a2
    generalize pwR K y N = p
    generalize cN K (m + 2) = c
    lib_ring

/-- **the Bessel recurrence for the truncated sums, exact** -/
theorem A_rec (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (m N : Nat) :
    K.mul t (A K O F t m (N + 1)) = K.add (K.mul (cN K (m + 2)) (A K O F t (m + 1) (N + 1))) (K.mul t (A K O F t (m + 2) N)) := by
  unfold A
  rw [ev_pL, ev_pL, ev_pL, S_rec K O F h1 h10 (K.mul t t) m N]
  show K.mul t (K.mul (pwR K t m) _) = K.add (K.mul (cN K (m + 2)) (K.mul (K.mul (pwR K t m) t) _))
    (K.mul t (K.mul (K.mul (K.mul (pwR K t m) t) t) _))
  generalize sumN K (fun k => K.mul (α K O F (m + 1) k) (pwR K (K.mul t t) k)) (N + 1) = s1
  generalize sumN K (fun k => K.mul (α K O F (m + 2) k) (pwR K (K.mul t t) k)) N = s2
  generalize pwR K t m = p
  generalize cN K (m + 2) = c
  lib_ring

theorem alpha_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m k : Nat) : O.le K.zero (α K O F m k) := by
  have hD := fpos K O h1 h10 k (m + k + 1)
  exact F.inv_pos _ hD.1 hD.2

theorem A_up (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m N : Nat) :
    O.le (A K O F t m N) (A K O F t m (N + 1)) := by
  unfold A
  rw [ev_pL, ev_pL]
  have a := O.mul_nonneg _ _ (AreaLower.pw_nn K O t ht0 h1 m) (O.mul_nonneg _ _ (alpha_nn K O F h1 h10 m N)
    (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ ht0 ht0) h1 N))
  refine UVRec.of_cert K O _ _ _ a ?_
  show K.add (K.mul (pwR K t m) (K.add (sumN K (fun k => K.mul (α K O F m k) (pwR K (K.mul t t) k)) N)
    (K.mul (α K O F m N) (pwR K (K.mul t t) N)))) (K.neg _) = _
  generalize sumN K (fun k => K.mul (α K O F m k) (pwR K (K.mul t t) k)) N = s
  lib_ring

/-- **t A_m ≤ (m + 2 + t) A_{m+1}** -/
theorem A_low (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m N : Nat)
    (ht : O.le (K.add t t) (cN K (N + 2))) :
    O.le (K.mul t (A K O F t m (N + 1))) (K.mul (K.add (cN K (m + 2)) t) (A K O F t (m + 1) (N + 1))) := by
  have u := O.mul_nonneg _ _ ht0 (UVRec.to_sub K O _ _ (A_up K O F h1 h10 t ht0 (m + 2) N))
  have a := O.mul_nonneg _ _ ht0 (UVRec.to_sub K O _ _ (WilsonANonT.A_anti_big K O F h1 h10 t ht0 (m + 1) N ht))
  rw [A_rec K O F h1 h10 t m N]
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ u a) ?_
  show K.add (K.mul (K.add (cN K (m + 2)) t) (A K O F t (m + 1) (N + 1))) (K.neg (K.add (K.mul (cN K (m + 2)) (A K O F t (m + 1) (N + 1)))
      (K.mul t (A K O F t (m + 2) N))))
    = K.add (K.mul t (K.add (A K O F t (m + 2) (N + 1)) (K.neg (A K O F t (m + 2) N))))
      (K.mul t (K.add (A K O F t (m + 1) (N + 1)) (K.neg (A K O F t (m + 2) (N + 1)))))
  generalize A K O F t (m + 1) (N + 1) = a1
  generalize A K O F t (m + 2) (N + 1) = a2
  generalize A K O F t (m + 2) N = a3
  generalize cN K (m + 2) = c
  lib_ring

/-- **t c_m ≤ (m + 2 + t) c_{m+1}** -/
theorem c_low (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m N : Nat)
    (ht : O.le (K.add t t) (cN K (N + 2))) :
    O.le (K.mul t (cS K O F t m (N + 1))) (K.mul (K.add (cN K (m + 2)) t) (cS K O F t (m + 1) (N + 1))) := by
  have c := fun k => B2Box.cN_nn K O h1 k
  have a := O.mul_nonneg _ _ (c (m + 1)) (UVRec.to_sub K O _ _ (A_low K O F h1 h10 t ht0 m N ht))
  have n := WilsonGood.cS_nn K O F h1 h10 t ht0 (m + 1) (N + 1)
  rw [cS_eq K O F h1 h10 t (m + 1) (N + 1)] at n ⊢
  rw [cS_eq K O F h1 h10 t m (N + 1)]
  have an : O.le K.zero (A K O F t (m + 1) (N + 1)) := by
    unfold A
    rw [ev_pL]
    exact O.mul_nonneg _ _ (AreaLower.pw_nn K O t ht0 h1 _) (OneFactor.sum_nn K O _ (fun k =>
      O.mul_nonneg _ _ (alpha_nn K O F h1 h10 _ k) (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ ht0 ht0) h1 k)) _)
  have b := O.mul_nonneg _ _ (UVRec.nn_add K O _ _ (c (m + 2)) ht0) an
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ a b) ?_
  show K.add (K.mul (K.add (cN K (m + 2)) t) (K.mul (K.add K.one (cN K (m + 1))) (A K O F t (m + 1) (N + 1))))
    (K.neg (K.mul t (K.mul (cN K (m + 1)) (A K O F t m (N + 1))))) = _
  generalize A K O F t (m + 1) (N + 1) = a1
  generalize A K O F t m (N + 1) = a0
  generalize cN K (m + 2) = c2
  generalize cN K (m + 1) = c1
  lib_ring

end WilsonLow

#print axioms WilsonLow.alpha_rec
#print axioms WilsonLow.A_rec
#print axioms WilsonLow.A_low
#print axioms WilsonLow.c_low
