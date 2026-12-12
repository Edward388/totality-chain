/-
  ym/WilsonBaseT — T45, G76d: the Wilson base-condition polynomial inequality at every truncation Kk = K' + 2,
      4·y·Q₁₁ ≤ Q₀₀ + 3·y·Q₀₂        (Q_ab = ev(pL_a·pL_b)(y)),
  given the same explicit tail condition as WilsonTailV.vv_poly (discharged by WilsonTailN.tail_ok).
  Head: [Q₀₀]₀ = 1 = δ; middle: WilsonBase.base_co; tail: 4[Q₁₁]_{s−1} ≤ C(2s−2, s−1)/((s−1)!)² ≤ 2^{2s}/((s−1)!)².
  Lean 4 core only, no axioms.
-/
import ym.WilsonTailV
import ym.WilsonBase

namespace WilsonBaseT

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp LibBinom

/-- the Nat comparison for the (1, 1) kernel -/
theorem nat11 (j k : Nat) :
    fact (j + k) * fact (j + k) * (fact 2 * fact 2)
      ≤ (C (j + k) j * C (j + k) j) * ((fact j * fact (1 + j + 1)) * (fact k * fact (1 + k + 1))) := by
  have a := WilsonTailB.fact_mul_le 2 j
  have b := WilsonTailB.fact_mul_le 2 k
  rw [show 2 + j = 1 + j + 1 by lib_nat] at a
  rw [show 2 + k = 1 + k + 1 by lib_nat] at b
  have key := Nat.mul_le_mul a b
  have e := WilsonTailB.C_fact j k
  have w := Nat.mul_le_mul_left (C (j + k) j * C (j + k) j * fact j * fact k) key
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans w (Nat.le_of_eq ?_))
  · rw [← e]; lib_nat
  · lib_nat

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- [A₁²]_s ≤ C(2s, s)/((s!)²·(2!)²) -/
theorem co11_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Kk s : Nat) :
    O.le (co K (mulL K (WilsonTuranF.pL K O F 1 Kk) (WilsonTuranF.pL K O F 1 Kk)) s)
      (K.mul (cN K (C (s + s) s)) (F.inv (cN K (fact s * fact s * (fact 2 * fact 2))))) := by
  have hX : 1 ≤ fact s * fact s * (fact 2 * fact 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul (fact_pos s) (fact_pos s)) (Nat.mul_le_mul (fact_pos _) (fact_pos _))
  have pX := pos_of_ge_one K O h1 h10 _ hX
  have iX := F.inv_pos _ pX.1 pX.2
  rw [co_mulL]
  refine O.le_trans _ _ _ (WilsonTailB.anti_mono K O s _
    (fun j k => K.mul (F.inv (cN K (fact s * fact s * (fact 2 * fact 2)))) (cN K (C (j + k) j * C (j + k) j)))
    (fun j k hjk => ?_)) (TripleE.le_of_eq' K O _ _ ?_)
  · cases Nat.lt_or_ge j Kk with
    | inr hj =>
      rw [WilsonTuranF.co_pL_out K O F 1 Kk j hj, show K.mul K.zero (co K (WilsonTuranF.pL K O F 1 Kk) k) = K.zero by lib_ring]
      exact O.mul_nonneg _ _ iX (cN_nn K O h1 _)
    | inl hj =>
      cases Nat.lt_or_ge k Kk with
      | inr hk =>
        rw [WilsonTuranF.co_pL_out K O F 1 Kk k hk, show K.mul (co K (WilsonTuranF.pL K O F 1 Kk) j) K.zero = K.zero by lib_ring]
        exact O.mul_nonneg _ _ iX (cN_nn K O h1 _)
      | inl hk =>
        rw [WilsonTuranF.co_pL_in K O F 1 Kk j hj, WilsonTuranF.co_pL_in K O F 1 Kk k hk]
        unfold WilsonTuranF.α
        have b := WilsonTailB.inv_le K O F h1 h10 _ _ (C (j + k) j * C (j + k) j) _
          (Nat.mul_le_mul (fact_pos j) (fact_pos _)) (Nat.mul_le_mul (fact_pos k) (fact_pos _)) hX
          (by rw [← hjk]; exact nat11 j k)
        refine O.le_trans _ _ _ b (TripleE.le_of_eq' K O _ _ ?_)
        rw [hjk]; lib_ring
  · have hs' : K.mul (F.inv (cN K (fact s * fact s * (fact 2 * fact 2)))) (anti K (fun j k => cN K (C (j + k) j * C (j + k) j)) s)
        = anti K (fun j k => K.mul (F.inv (cN K (fact s * fact s * (fact 2 * fact 2)))) (cN K (C (j + k) j * C (j + k) j))) s :=
      WilsonTuranF.anti_smul K _ _ _
    have hc : cN K (WilsonTuran.antiN (fun j k => C (j + k) j * C (j + k) j) s)
        = anti K (fun j k => cN K (C (j + k) j * C (j + k) j)) s := WilsonTuranF.cast_anti K _ _
    rw [← hs', ← hc, WilsonTailB.anti_sq]; lib_ring

/-- one tail coefficient (s = r + 2): 4·[Q₁₁]_{r+1}·y^s ≤ 2^{2s}/((r+1)!)²·y^s -/
theorem tail11 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Kk r : Nat) (y : R) (hy : O.le K.zero y) :
    O.le (K.mul (cN K 4) (K.mul (co K (mulL K (WilsonTuranF.pL K O F 1 Kk) (WilsonTuranF.pL K O F 1 Kk)) (r + 1))
        (pwR K y (r + 2))))
      (K.mul K.one (K.mul (K.mul (cN K (2 ^ ((r + 2) + (r + 2)))) (F.inv (cN K (fact (r + 1) * fact (r + 1)))))
        (pwR K y (r + 2)))) := by
  have b := co11_le K O F h1 h10 Kk (r + 1)
  have py := AreaLower.pw_nn K O y hy h1 (r + 2)
  have X1 : 1 ≤ fact (r + 1) * fact (r + 1) * (fact 2 * fact 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul (fact_pos _) (fact_pos _)) (Nat.mul_le_mul (fact_pos _) (fact_pos _))
  have f := WilsonTailV.frac_le K O F h1 h10 (4 * C ((r + 1) + (r + 1)) (r + 1)) (fact (r + 1) * fact (r + 1) * (fact 2 * fact 2))
    (2 ^ ((r + 2) + (r + 2))) (fact (r + 1) * fact (r + 1)) X1 (Nat.mul_le_mul (fact_pos _) (fact_pos _)) (by
      have c := WilsonTailB.C_le_pow ((r + 1) + (r + 1)) (r + 1)
      rw [show (r + 2) + (r + 2) = (r + 1) + (r + 1) + 2 by lib_nat, show fact 2 = 2 from rfl]
      show 4 * C ((r + 1) + (r + 1)) (r + 1) * (fact (r + 1) * fact (r + 1))
        ≤ 2 ^ ((r + 1) + (r + 1)) * 2 * 2 * (fact (r + 1) * fact (r + 1) * (2 * 2))
      generalize fact (r + 1) = G at *
      generalize 2 ^ ((r + 1) + (r + 1)) = P at *
      have w := Nat.mul_le_mul_left (4 * (G * G)) c
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans w ?_)
      · lib_nat
      · lib_nat_le)
  have s1 := O.mul_le_mul_right _ _ _ b py
  have s2 := WilsonTailV.lmul K O _ _ _ (cN_nn K O h1 4) s1
  have s3 := O.mul_le_mul_right _ _ _ f py
  refine O.le_trans _ _ _ s2 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s3 (TripleE.le_of_eq' K O _ _ ?_)))
  · rw [cN_mul K 4]; lib_ring
  · lib_ring

/-- **Wilson base-condition polynomial inequality at truncation Kk = K' + 2, given the tail condition** -/
theorem base_poly (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (K' : Nat) (y : R) (hy : O.le K.zero y)
    (htail : O.le (sumN K (fun i => K.mul (K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2))))
        (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1))))) (pwR K y (i + K' + 2))) (K' + 3)) K.one) :
    O.le (K.mul (cN K 4) (K.mul y (ev K (mulL K (WilsonTuranF.pL K O F 1 (K' + 2)) (WilsonTuranF.pL K O F 1 (K' + 2))) y)))
      (K.add (ev K (mulL K (WilsonTuranF.pL K O F 0 (K' + 2)) (WilsonTuranF.pL K O F 0 (K' + 2))) y)
        (K.mul (cN K 3) (K.mul y (ev K (mulL K (WilsonTuranF.pL K O F 0 (K' + 2)) (WilsonTuranF.pL K O F 2 (K' + 2))) y)))) := by
  have ev00 : ev K (mulL K (WilsonTuranF.pL K O F 0 (K' + 2)) (WilsonTuranF.pL K O F 0 (K' + 2))) y
      = sumN K (fun T => K.mul (co K (mulL K (WilsonTuranF.pL K O F 0 (K' + 2)) (WilsonTuranF.pL K O F 0 (K' + 2))) T)
          (pwR K y T)) (2 * (K' + 2) + 1) :=
    WilsonTuranF.ev_co K y _ _ (fun T hT => WilsonTuranF.co_hi K O F _ _ _ T (Nat.le_of_succ_le hT))
  have ev11 : K.mul y (ev K (mulL K (WilsonTuranF.pL K O F 1 (K' + 2)) (WilsonTuranF.pL K O F 1 (K' + 2))) y)
      = sumN K (fun s => K.mul (WilsonTailV.sh K (co K (mulL K (WilsonTuranF.pL K O F 1 (K' + 2))
          (WilsonTuranF.pL K O F 1 (K' + 2)))) s) (pwR K y s)) (2 * (K' + 2) + 1) := by
    rw [WilsonTuranF.ev_co K y _ (2 * (K' + 2)) (WilsonTuranF.co_hi K O F _ _ _)]
    exact WilsonTailV.shift_sum K _ y _
  have ev02 : K.mul y (ev K (mulL K (WilsonTuranF.pL K O F 0 (K' + 2)) (WilsonTuranF.pL K O F 2 (K' + 2))) y)
      = sumN K (fun s => K.mul (WilsonTailV.sh K (co K (mulL K (WilsonTuranF.pL K O F 0 (K' + 2))
          (WilsonTuranF.pL K O F 2 (K' + 2)))) s) (pwR K y s)) (2 * (K' + 2) + 1) := by
    rw [WilsonTuranF.ev_co K y _ (2 * (K' + 2)) (WilsonTuranF.co_hi K O F _ _ _)]
    exact WilsonTailV.shift_sum K _ y _
  rw [ev11, ev00, ev02, ← sumN_mul K, ← sumN_mul K, ← sumN_add K, show 2 * (K' + 2) + 1 = (K' + 3) + (K' + 2) by lib_nat]
  have hK : 1 ≤ K' + 2 := Nat.succ_le_succ (Nat.zero_le _)
  have cnn := fun a b T => WilsonTailV.co_nn K O F h1 h10 a b (K' + 2) T
  have py := fun s => AreaLower.pw_nn K O y hy h1 s
  refine WilsonTailS.sum_cmp K O _ _ K.one (K' + 2) (K' + 3) hK ?_ ?_ ?_ ?_
  · -- head: 0 + 1 ≤ [Q₀₀]₀ = 1
    show O.le (K.add (K.mul (cN K 4) (K.mul K.zero K.one)) K.one)
      (K.add (K.mul (co K (mulL K (WilsonTuranF.pL K O F 0 (K' + 2)) (WilsonTuranF.pL K O F 0 (K' + 2))) 0) K.one)
        (K.mul (cN K 3) (K.mul K.zero K.one)))
    rw [WilsonTailV.co_zero K O F _ _ _ hK]
    unfold WilsonTuranF.α
    have i1 : F.inv K.one = K.one := by
      have := F.mul_inv K.one h10
      rw [K.one_mul] at this; exact this
    rw [show cN K (fact 0 * fact (0 + 0 + 1)) = K.one by show cN K 1 = K.one; unfold cN; lib_ring, i1]
    exact TripleE.le_of_eq' K O _ _ (by lib_ring)
  · -- middle
    intro s hs1 hs
    cases s with
    | zero => exact absurd hs1 (Nat.not_succ_le_zero 0)
    | succ T =>
      have v := WilsonBase.base_co K O F h1 h10 (K' + 2) T hs
      have w := O.mul_le_mul_right _ _ _ v (py (T + 1))
      refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
      · show K.mul (cN K 4) (K.mul (co K (mulL K (WilsonTuranF.pL K O F 1 (K' + 2)) (WilsonTuranF.pL K O F 1 (K' + 2))) T)
            (pwR K y (T + 1))) = _
        lib_ring
      · show _ = K.add (K.mul (co K (mulL K (WilsonTuranF.pL K O F 0 (K' + 2)) (WilsonTuranF.pL K O F 0 (K' + 2))) (T + 1))
              (pwR K y (T + 1)))
            (K.mul (cN K 3) (K.mul (co K (mulL K (WilsonTuranF.pL K O F 0 (K' + 2)) (WilsonTuranF.pL K O F 2 (K' + 2))) T)
              (pwR K y (T + 1))))
        lib_ring
  · -- R ≥ 0
    intro s
    have sh02 : O.le K.zero (WilsonTailV.sh K (co K (mulL K (WilsonTuranF.pL K O F 0 (K' + 2))
        (WilsonTuranF.pL K O F 2 (K' + 2)))) s) := by
      cases s with
      | zero => exact O.le_refl _
      | succ T => exact cnn _ _ T
    exact TopLC.add_nn K O _ _ (O.mul_nonneg _ _ (cnn _ _ s) (py s))
      (O.mul_nonneg _ _ (cN_nn K O h1 _) (O.mul_nonneg _ _ sh02 (py s)))
  · -- tail
    refine O.le_trans _ _ _ (Lagrange.sum_le_lt K O _ (fun i => K.mul K.one
        (K.mul (K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2)))) (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1)))))
          (pwR K y (i + K' + 2)))) (K' + 3) (fun i _ => ?_)) ?_
    · exact tail11 K O F h1 h10 (K' + 2) (i + K') y hy
    · rw [sumN_mul K]
      rw [show K.mul K.one (sumN K (fun i => K.mul (K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2))))
          (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1))))) (pwR K y (i + K' + 2))) (K' + 3))
        = sumN K (fun i => K.mul (K.mul (cN K (2 ^ ((i + K' + 2) + (i + K' + 2))))
          (F.inv (cN K (fact (i + K' + 1) * fact (i + K' + 1))))) (pwR K y (i + K' + 2))) (K' + 3) by lib_ring]
      exact htail

end WilsonBaseT

#print axioms WilsonBaseT.nat11
#print axioms WilsonBaseT.co11_le
#print axioms WilsonBaseT.tail11
#print axioms WilsonBaseT.base_poly
