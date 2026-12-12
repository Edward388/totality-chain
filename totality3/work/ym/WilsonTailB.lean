/-
  ym/WilsonTailB — T45, G76b1: upper bounds on the Cauchy-product coefficients of the truncated Wilson series,
  uniform in the truncation Kk:
      [A_m A_{m+2}]_s ≤ C(2s, s) / ((s!)² (m+2) (m+1)! (m+3)!)   (s ≥ 1),
      [A_{m+2}²]_s   ≤ C(2s, s) / ((s!)² (m+3)!²),
  from α(a, j) = 1/(j!(a+j+1)!), a!·j! ≤ (a+j)!, a!·(j+1)!·(a+1) ≤ (a+j+1)! and Σ_j C(s,j)² = C(2s,s);
  and C(n, k) ≤ 2ⁿ. Lean 4 core only, no axioms.
-/
import ym.WilsonVV

namespace WilsonTailB

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp LibBinom TuranCoef TuranWin WilsonTuran

/-- a!·j! ≤ (a+j)! -/
theorem fact_mul_le (a : Nat) : ∀ j, fact a * fact j ≤ fact (a + j)
  | 0 => Nat.le_of_eq (by show fact a * 1 = fact a; lib_nat)
  | j + 1 => by
    show fact a * (fact j * (j + 1)) ≤ fact (a + j) * (a + j + 1)
    rw [show fact a * (fact j * (j + 1)) = fact a * fact j * (j + 1) by lib_nat]
    exact Nat.mul_le_mul (fact_mul_le a j) (Nat.succ_le_succ (Nat.le_add_left j a))

/-- a!·(j+1)!·(a+1) ≤ (a+j+1)! -/
theorem fact_mul_le1 (a : Nat) : ∀ j, fact a * fact (j + 1) * (a + 1) ≤ fact (a + (j + 1))
  | 0 => Nat.le_of_eq (by show fact a * (1 * (0 + 1)) * (a + 1) = fact a * (a + 0 + 1); lib_nat)
  | j + 1 => by
    show fact a * (fact (j + 1) * (j + 1 + 1)) * (a + 1) ≤ fact (a + (j + 1)) * (a + (j + 1) + 1)
    rw [show fact a * (fact (j + 1) * (j + 1 + 1)) * (a + 1) = fact a * fact (j + 1) * (a + 1) * (j + 1 + 1) by lib_nat]
    exact Nat.mul_le_mul (fact_mul_le1 a j)
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_left j a)))

/-- C(n, k) ≤ 2ⁿ -/
theorem C_le_pow : ∀ n k, C n k ≤ 2 ^ n
  | 0, 0 => Nat.le_refl 1
  | 0, _ + 1 => Nat.zero_le _
  | n + 1, 0 => by
    rw [C_zero_right]
    have h := C_le_pow n 0
    rw [C_zero_right] at h
    show 1 ≤ 2 ^ n * 2
    rw [show 2 ^ n * 2 = 2 ^ n + 2 ^ n by lib_nat]
    exact Nat.le_trans h (Nat.le_add_right _ _)
  | n + 1, k + 1 => by
    rw [pascal]
    show C n k + C n (k + 1) ≤ 2 ^ n * 2
    rw [show 2 ^ n * 2 = 2 ^ n + 2 ^ n by lib_nat]
    exact Nat.add_le_add (C_le_pow n k) (C_le_pow n (k + 1))

/-- C(s,j)·j!·k! = s! (j + k = s) -/
theorem C_fact (j k : Nat) : C (j + k) j * fact j * fact k = fact (j + k) := by
  have e := ch_fact (k + j) k j rfl
  rw [WilsonTuranF.ch_C] at e
  rw [show j + k = k + j by lib_nat, ← e]
  lib_nat

/-- Σ_{j+k=s} C(s,j)² = C(2s, s) -/
theorem anti_sq (s : Nat) : antiN (fun j k => C (j + k) j * C (j + k) j) s = C (s + s) s := by
  rw [antiN_aw]
  rw [aw_ws (fun j k => C (j + k) j * C (j + k) j) (fun j => C s j * C s (0 + j)) s (s + 1) 0 0
    (fun j k hjk _ _ => by rw [hjk, Nat.zero_add]) (by lib_nat)]
  have v := vand s s 0
  rw [Nat.add_zero] at v
  exact v

/-- the Nat comparison for the (m, m+2) kernel, j + k ≥ 1 -/
theorem nat02 (m j k : Nat) (hs : 1 ≤ j + k) :
    fact (j + k) * fact (j + k) * ((m + 2) * (fact (m + 1) * fact (m + 3)))
      ≤ (C (j + k) j * C (j + k) j) * ((fact j * fact (m + j + 1)) * (fact k * fact (m + 2 + k + 1))) := by
  have key : fact j * fact k * ((m + 2) * (fact (m + 1) * fact (m + 3))) ≤ fact (m + j + 1) * fact (m + 2 + k + 1) := by
    cases j with
    | succ j' =>
      have a := fact_mul_le1 (m + 1) j'
      have b := fact_mul_le (m + 3) k
      rw [show m + 1 + (j' + 1) = m + (j' + 1) + 1 by lib_nat] at a
      rw [show m + 3 + k = m + 2 + k + 1 by lib_nat] at b
      have c := Nat.mul_le_mul a b
      refine Nat.le_trans (Nat.le_of_eq ?_) c
      lib_nat
    | zero =>
      cases k with
      | zero => exact absurd hs (by intro h; exact Nat.not_succ_le_zero 0 h)
      | succ k' =>
        have b := fact_mul_le1 (m + 3) k'
        rw [show m + 3 + (k' + 1) = m + 2 + (k' + 1) + 1 by lib_nat] at b
        have w := Nat.mul_le_mul_left (fact (m + 1)) b
        show 1 * fact (k' + 1) * ((m + 2) * (fact (m + 1) * fact (m + 3))) ≤ fact (m + 1) * fact (m + 2 + (k' + 1) + 1)
        exact Nat.le_trans (by lib_nat_le) w
  have e := C_fact j k
  have w := Nat.mul_le_mul_left (C (j + k) j * C (j + k) j * fact j * fact k) key
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans w (Nat.le_of_eq ?_))
  · rw [← e]; lib_nat
  · lib_nat

/-- the Nat comparison for the (m+2, m+2) kernel -/
theorem nat22 (m j k : Nat) :
    fact (j + k) * fact (j + k) * (fact (m + 3) * fact (m + 3))
      ≤ (C (j + k) j * C (j + k) j) * ((fact j * fact (m + 2 + j + 1)) * (fact k * fact (m + 2 + k + 1))) := by
  have a := fact_mul_le (m + 3) j
  have b := fact_mul_le (m + 3) k
  rw [show m + 3 + j = m + 2 + j + 1 by lib_nat] at a
  rw [show m + 3 + k = m + 2 + k + 1 by lib_nat] at b
  have key := Nat.mul_le_mul a b
  have e := C_fact j k
  have w := Nat.mul_le_mul_left (C (j + k) j * C (j + k) j * fact j * fact k) key
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans w (Nat.le_of_eq ?_))
  · rw [← e]; lib_nat
  · lib_nat

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem anti_mono : ∀ n (f g : Nat → Nat → R), (∀ j k, j + k = n → O.le (f j k) (g j k)) →
    O.le (anti K f n) (anti K g n)
  | 0, f, g, h => h 0 0 rfl
  | n + 1, f, g, h => by
    show O.le (K.add (f 0 (n + 1)) (anti K (fun j k => f (j + 1) k) n)) (K.add (g 0 (n + 1)) (anti K (fun j k => g (j + 1) k) n))
    exact O.add_le_add _ _ _ _ (h 0 (n + 1) (Nat.zero_add _))
      (anti_mono n _ _ (fun j k hjk => h (j + 1) k (by rw [← hjk]; lib_nat)))

/-- 1/A · 1/B ≤ c/X when X ≤ c·(A·B) (all ≥ 1) -/
theorem inv_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (A B c X : Nat) (hA : 1 ≤ A) (hB : 1 ≤ B) (hX : 1 ≤ X)
    (h : X ≤ c * (A * B)) : O.le (K.mul (F.inv (cN K A)) (F.inv (cN K B))) (K.mul (cN K c) (F.inv (cN K X))) := by
  have pA := pos_of_ge_one K O h1 h10 A hA
  have pB := pos_of_ge_one K O h1 h10 B hB
  have pX := pos_of_ge_one K O h1 h10 X hX
  have pAB := O.mul_nonneg _ _ pA.1 pB.1
  have nAB : K.mul (cN K A) (cN K B) ≠ K.zero := by
    rw [← cN_mul K]; exact (pos_of_ge_one K O h1 h10 (A * B) (Nat.mul_le_mul hA hB)).2
  have P0 := O.mul_nonneg _ _ pX.1 pAB
  have Pne : K.mul (cN K X) (K.mul (cN K A) (cN K B)) ≠ K.zero := by
    rw [← cN_mul K, ← cN_mul K]
    exact (pos_of_ge_one K O h1 h10 _ (Nat.mul_le_mul hX (Nat.mul_le_mul hA hB))).2
  refine GridQ.cancel K O F _ _ _ P0 Pne ?_
  have iA := F.mul_inv _ pA.2
  have iB := F.mul_inv _ pB.2
  have iX := F.mul_inv _ pX.2
  have le := cN_mono K O h1 _ _ h
  rw [cN_mul K, cN_mul K] at le
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ le (TripleE.le_of_eq' K O _ _ ?_))
  · rw [show K.mul (K.mul (cN K X) (K.mul (cN K A) (cN K B))) (K.mul (F.inv (cN K A)) (F.inv (cN K B)))
        = K.mul (cN K X) (K.mul (K.mul (cN K A) (F.inv (cN K A))) (K.mul (cN K B) (F.inv (cN K B)))) by lib_ring, iA, iB]
    lib_ring
  · rw [show K.mul (K.mul (cN K X) (K.mul (cN K A) (cN K B))) (K.mul (cN K c) (F.inv (cN K X)))
        = K.mul (K.mul (cN K X) (F.inv (cN K X))) (K.mul (cN K c) (K.mul (cN K A) (cN K B))) by lib_ring, iX]
    lib_ring

/-- **[A_m A_{m+2}]_s ≤ C(2s,s) / ((s!)²(m+2)(m+1)!(m+3)!)** for s ≥ 1, every truncation -/
theorem co02_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m Kk s : Nat) (hs : 1 ≤ s) :
    O.le (co K (mulL K (WilsonTuranF.pL K O F m Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) s)
      (K.mul (cN K (C (s + s) s)) (F.inv (cN K (fact s * fact s * ((m + 2) * (fact (m + 1) * fact (m + 3))))))) := by
  have hX : 1 ≤ fact s * fact s * ((m + 2) * (fact (m + 1) * fact (m + 3))) :=
    Nat.mul_le_mul (Nat.mul_le_mul (fact_pos s) (fact_pos s))
      (Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.mul_le_mul (fact_pos _) (fact_pos _)))
  have pX := pos_of_ge_one K O h1 h10 _ hX
  have iX := F.inv_pos _ pX.1 pX.2
  rw [co_mulL]
  refine O.le_trans _ _ _ (anti_mono K O s _
    (fun j k => K.mul (F.inv (cN K (fact s * fact s * ((m + 2) * (fact (m + 1) * fact (m + 3))))))
      (cN K (C (j + k) j * C (j + k) j))) (fun j k hjk => ?_)) (TripleE.le_of_eq' K O _ _ ?_)
  · cases Nat.lt_or_ge j Kk with
    | inr hj =>
      rw [WilsonTuranF.co_pL_out K O F m Kk j hj, show K.mul K.zero (co K (WilsonTuranF.pL K O F (m + 2) Kk) k) = K.zero by lib_ring]
      exact O.mul_nonneg _ _ iX (cN_nn K O h1 _)
    | inl hj =>
      cases Nat.lt_or_ge k Kk with
      | inr hk =>
        rw [WilsonTuranF.co_pL_out K O F (m + 2) Kk k hk, show K.mul (co K (WilsonTuranF.pL K O F m Kk) j) K.zero = K.zero by lib_ring]
        exact O.mul_nonneg _ _ iX (cN_nn K O h1 _)
      | inl hk =>
        rw [WilsonTuranF.co_pL_in K O F m Kk j hj, WilsonTuranF.co_pL_in K O F (m + 2) Kk k hk]
        unfold WilsonTuranF.α
        have b := inv_le K O F h1 h10 _ _ (C (j + k) j * C (j + k) j) _
          (Nat.mul_le_mul (fact_pos j) (fact_pos _)) (Nat.mul_le_mul (fact_pos k) (fact_pos _)) hX
          (by rw [← hjk]; exact nat02 m j k (by rw [hjk]; exact hs))
        refine O.le_trans _ _ _ b (TripleE.le_of_eq' K O _ _ ?_)
        rw [hjk]; lib_ring
  · have hs' : K.mul (F.inv (cN K (fact s * fact s * ((m + 2) * (fact (m + 1) * fact (m + 3)))))) (anti K (fun j k => cN K (C (j + k) j * C (j + k) j)) s)
        = anti K (fun j k => K.mul (F.inv (cN K (fact s * fact s * ((m + 2) * (fact (m + 1) * fact (m + 3)))))) (cN K (C (j + k) j * C (j + k) j))) s := WilsonTuranF.anti_smul K _ _ _
    have hc : cN K (antiN (fun j k => C (j + k) j * C (j + k) j) s) = anti K (fun j k => cN K (C (j + k) j * C (j + k) j)) s :=
      WilsonTuranF.cast_anti K _ _
    rw [← hs', ← hc, anti_sq]; lib_ring

/-- **[A_{m+2}²]_s ≤ C(2s,s) / ((s!)²(m+3)!²)**, every s and truncation -/
theorem co22_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m Kk s : Nat) :
    O.le (co K (mulL K (WilsonTuranF.pL K O F (m + 2) Kk) (WilsonTuranF.pL K O F (m + 2) Kk)) s)
      (K.mul (cN K (C (s + s) s)) (F.inv (cN K (fact s * fact s * (fact (m + 3) * fact (m + 3)))))) := by
  have hX : 1 ≤ fact s * fact s * (fact (m + 3) * fact (m + 3)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (fact_pos s) (fact_pos s)) (Nat.mul_le_mul (fact_pos _) (fact_pos _))
  have pX := pos_of_ge_one K O h1 h10 _ hX
  have iX := F.inv_pos _ pX.1 pX.2
  rw [co_mulL]
  refine O.le_trans _ _ _ (anti_mono K O s _
    (fun j k => K.mul (F.inv (cN K (fact s * fact s * (fact (m + 3) * fact (m + 3)))))
      (cN K (C (j + k) j * C (j + k) j))) (fun j k hjk => ?_)) (TripleE.le_of_eq' K O _ _ ?_)
  · cases Nat.lt_or_ge j Kk with
    | inr hj =>
      rw [WilsonTuranF.co_pL_out K O F (m + 2) Kk j hj, show K.mul K.zero (co K (WilsonTuranF.pL K O F (m + 2) Kk) k) = K.zero by lib_ring]
      exact O.mul_nonneg _ _ iX (cN_nn K O h1 _)
    | inl hj =>
      cases Nat.lt_or_ge k Kk with
      | inr hk =>
        rw [WilsonTuranF.co_pL_out K O F (m + 2) Kk k hk, show K.mul (co K (WilsonTuranF.pL K O F (m + 2) Kk) j) K.zero = K.zero by lib_ring]
        exact O.mul_nonneg _ _ iX (cN_nn K O h1 _)
      | inl hk =>
        rw [WilsonTuranF.co_pL_in K O F (m + 2) Kk j hj, WilsonTuranF.co_pL_in K O F (m + 2) Kk k hk]
        unfold WilsonTuranF.α
        have b := inv_le K O F h1 h10 _ _ (C (j + k) j * C (j + k) j) _
          (Nat.mul_le_mul (fact_pos j) (fact_pos _)) (Nat.mul_le_mul (fact_pos k) (fact_pos _)) hX
          (by rw [← hjk]; exact nat22 m j k)
        refine O.le_trans _ _ _ b (TripleE.le_of_eq' K O _ _ ?_)
        rw [hjk]; lib_ring
  · have hs' : K.mul (F.inv (cN K (fact s * fact s * (fact (m + 3) * fact (m + 3))))) (anti K (fun j k => cN K (C (j + k) j * C (j + k) j)) s)
        = anti K (fun j k => K.mul (F.inv (cN K (fact s * fact s * (fact (m + 3) * fact (m + 3))))) (cN K (C (j + k) j * C (j + k) j))) s := WilsonTuranF.anti_smul K _ _ _
    have hc : cN K (antiN (fun j k => C (j + k) j * C (j + k) j) s) = anti K (fun j k => cN K (C (j + k) j * C (j + k) j)) s :=
      WilsonTuranF.cast_anti K _ _
    rw [← hs', ← hc, anti_sq]; lib_ring

end WilsonTailB

#print axioms WilsonTailB.fact_mul_le
#print axioms WilsonTailB.fact_mul_le1
#print axioms WilsonTailB.C_le_pow
#print axioms WilsonTailB.C_fact
#print axioms WilsonTailB.anti_sq
#print axioms WilsonTailB.nat02
#print axioms WilsonTailB.nat22
#print axioms WilsonTailB.anti_mono
#print axioms WilsonTailB.inv_le
#print axioms WilsonTailB.co02_le
#print axioms WilsonTailB.co22_le
