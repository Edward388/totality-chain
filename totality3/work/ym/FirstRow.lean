/-
  ym/FirstRow — T45, MK-start: the rows of the first bond-moving product of the Wilson list, up to one inequality between numbers.
  The list is compared with a reference B only below the level S = 64 T², β = 2t, t ≤ T.  Everything that involves Wilson
  coefficients is now proved; what remains is a relation between T, the slope of B and the gain μ.
    lin_bd      x_0 ≤ 1 and x_n/(n+1) nonincreasing give x_m ≤ m + 1
    wl_mass     the whole Wilson list has sum at most 4T² + 4T + 2, for every truncation and every length
    wl_far      32^h x_{2h} ≤ (2h+1) 17^h x_a x_b for a, b ≤ h, in the normalised list (h = 32 U, t ≤ U)
    first_row   **B in ratio order above the Wilson list below S, B gaining 1 + μ on the row n = a + b, and
                (1+μ) α 4C (2h+1) 17^h ≤ μ q 32^h: the row n of the product X X of the full Wilson list satisfies α A_{n+1} ≤ q A_n**
  Lean 4 core only, no axioms.
-/
import ym.RowLow
import ym.WilsonFar
import ym.WilsonGoodAll

namespace FirstRow

open YMChain LinkIntegral SU2Char HeatPair MigdalCone SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem split (f : Nat → R) (a : Nat) : ∀ b,
    QBinom.sumN K f (a + b) = K.add (QBinom.sumN K f a) (QBinom.sumN K (fun i => f (a + i)) b)
  | 0 => by
    show QBinom.sumN K f a = K.add (QBinom.sumN K f a) K.zero
    lib_ring
  | b + 1 => by
    show K.add (QBinom.sumN K f (a + b)) (f (a + b)) = K.add (QBinom.sumN K f a) (K.add (QBinom.sumN K (fun i => f (a + i)) b) (f (a + b)))
    rw [split f a b]
    lib_ring

theorem lin_bd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (h0 : O.le (co K X 0) K.one)
    (ha : FlowStep.ANoninc K O X) : ∀ m, O.le (co K X m) (cN K (m + 1))
  | 0 => by rw [show (0 : Nat) + 1 = 1 from rfl, cN_one]; exact h0
  | m + 1 => by
    have ih := lin_bd h1 h10 X h0 ha m
    have p : YMChain.Pos K O (cN K (m + 1)) := pos_of_ge_one K O h1 h10 _ (Nat.succ_le_succ (Nat.zero_le _))
    have s := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (m + 2)) (UVRec.to_sub K O _ _ ih)
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ (ha m)) s) (TripleE.le_of_eq' K O _ _ ?_)
    show _ = K.mul (cN K (m + 1)) (K.add (cN K (m + 2)) (K.neg (co K X (m + 1))))
    generalize co K X (m + 1) = x1
    generalize co K X m = x0
    generalize cN K (m + 1) = c1
    generalize cN K (m + 2) = c2
    lib_ring

theorem sum_const (h1 : O.le K.zero K.one) (f : Nat → R) (S : Nat) (hf : ∀ m, m < S → O.le (f m) (cN K S)) : ∀ M, M ≤ S →
    O.le (QBinom.sumN K f M) (cN K (M * S))
  | 0, _ => by rw [Nat.zero_mul]; exact O.le_refl _
  | M + 1, h => by
    have ih := sum_const h1 f S hf M (Nat.le_of_lt h)
    rw [show (M + 1) * S = M * S + S by lib_nat, cN_add]
    exact O.add_le_add _ _ _ _ ih (hf M h)

variable (F : OField.OF K O)

theorem wl_zero (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (Kk L : Nat) :
    O.le (co K (WilsonCone.wl K O F t Kk L) 0) K.one := by
  unfold WilsonCone.wl
  cases Nat.lt_or_ge 0 L with
  | inl h =>
    rw [RatioStep.co_lmap K _ L 0 0 h]
    show O.le (K.mul (cS K O F t 0 (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))) K.one
    rw [F.mul_inv _ (WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 Kk)]
    exact O.le_refl _
  | inr h =>
    rw [RatioStep.co_lmap_ge K _ L 0 0 h]
    exact h1

/-- **the sum of the Wilson list** -/
theorem wl_mass (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (T : Nat)
    (hT : 1 ≤ T) (ht : O.le t (cN K T)) (Kk L : Nat) (hK : O.le (K.add t t) (cN K (Kk + 2))) (M : Nat) :
    O.le (QBinom.sumN K (co K (WilsonCone.wl K O F t Kk L)) M) (cN K (2 * T * (2 * T) + 2 * (2 * T + 1))) := by
  have nn := fun j => WilsonHalf.wl_nn K O F h1 h10 t ht0 htne Kk L j
  have an := WilsonFlowBig.wl_anoninc_big K O F h1 h10 t ht0 htne Kk L hK
  have lb := lin_bd K O h1 h10 _ (wl_zero K O F h1 h10 t ht0 htne Kk L) an
  have s1 := sum_const K O h1 (co K (WilsonCone.wl K O F t Kk L)) (2 * T)
    (fun m hm => O.le_trans _ _ _ (lb m) (cN_mono K O h1 _ _ hm)) (2 * T) (Nat.le_refl _)
  have s2 := WilsonHalf.wl_tail K O F h1 h10 t ht0 htne T hT ht Kk L (2 * T) M (Nat.le_refl _)
  have s3 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (UVRec.to_sub K O _ _ (lb (2 * T)))
  have up : O.le (QBinom.sumN K (co K (WilsonCone.wl K O F t Kk L)) M) (QBinom.sumN K (co K (WilsonCone.wl K O F t Kk L)) (2 * T + M)) := by
    rw [Nat.add_comm (2 * T) M, split K _ M (2 * T)]
    have r := SecondRingC1.sumN_nn K O (fun i => co K (WilsonCone.wl K O F t Kk L) (M + i)) (fun j => nn (M + j)) (2 * T)
    refine UVRec.of_cert K O _ _ _ r ?_
    generalize QBinom.sumN K (fun i => co K (WilsonCone.wl K O F t Kk L) (M + i)) (2 * T) = u
    generalize QBinom.sumN K (co K (WilsonCone.wl K O F t Kk L)) M = v
    lib_ring
  refine O.le_trans _ _ _ up ?_
  rw [split K _ (2 * T) M, cN_add, SU2CharExp.cN_mul K 2 (2 * T + 1)]
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ s1) (UVRec.to_sub K O _ _ s2)) s3) ?_
  generalize QBinom.sumN K (co K (WilsonCone.wl K O F t Kk L)) (2 * T) = p1
  generalize QBinom.sumN K (fun i => co K (WilsonCone.wl K O F t Kk L) (2 * T + i)) M = p2
  generalize co K (WilsonCone.wl K O F t Kk L) (2 * T) = p3
  generalize cN K (2 * T * (2 * T)) = p4
  generalize cN K (2 * T + 1) = p5
  generalize cN K 2 = p6
  lib_ring

/-- **the far coefficient in the normalised list** -/
theorem wl_far (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (U : Nat)
    (hU : 1 ≤ U) (ht : O.le t (cN K U)) (Kk L : Nat) (hK : O.le (K.add t t) (cN K (Kk + 2))) (a b : Nat) (ha : a ≤ 32 * U)
    (hb : b ≤ 32 * U) :
    O.le (K.mul (pwR K (cN K 32) (32 * U)) (co K (WilsonCone.wl K O F t Kk L) (32 * U + 32 * U)))
      (K.mul (K.mul (cN K (32 * U + 32 * U + 1)) (pwR K (cN K 17) (32 * U)))
        (K.mul (co K (WilsonCone.wl K O F t Kk L) a) (co K (WilsonCone.wl K O F t Kk L) b))) := by
  have c := fun j => B2Box.cN_nn K O h1 j
  cases Nat.lt_or_ge (32 * U + 32 * U) L with
  | inl h =>
    have la := Nat.lt_of_le_of_lt (Nat.le_trans ha (Nat.le_add_right (32 * U) (32 * U))) h
    have lb := Nat.lt_of_le_of_lt (Nat.le_trans hb (Nat.le_add_right (32 * U) (32 * U))) h
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ L 0 _ h, RatioStep.co_lmap K _ L 0 a la, RatioStep.co_lmap K _ L 0 b lb, Nat.zero_add, Nat.zero_add,
      Nat.zero_add]
    have i0 := F.inv_pos _ (WilsonGood.cS_nn K O F h1 h10 t ht0 0 (Kk + 1)) (WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 Kk)
    have e0 := F.mul_inv _ (WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 Kk)
    have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ i0 i0) (UVRec.to_sub K O _ _ (WilsonFar.far_small K O F h1 h10 t ht0 U Kk hU ht hK a b ha hb))
    refine UVRec.of_cert K O _ _ _ w ?_
    generalize F.inv (cS K O F t 0 (Kk + 1)) = i at e0 ⊢
    generalize cS K O F t 0 (Kk + 1) = z at e0 ⊢
    generalize cS K O F t (32 * U + 32 * U) (Kk + 1) = u
    generalize cS K O F t a (Kk + 1) = x
    generalize cS K O F t b (Kk + 1) = y
    generalize pwR K (cN K 17) (32 * U) = g1
    generalize pwR K (cN K 32) (32 * U) = g2
    generalize cN K (32 * U + 32 * U + 1) = q
    have e : K.mul g2 (K.mul u i) = K.mul (K.mul g2 (K.mul u i)) (K.mul z i) := by rw [e0]; lib_ring
    rw [e]
    lib_ring
  | inr h =>
    have z : co K (WilsonCone.wl K O F t Kk L) (32 * U + 32 * U) = K.zero := by
      unfold WilsonCone.wl
      exact RatioStep.co_lmap_ge K _ L 0 _ h
    rw [z, DetChain.mul_zero]
    exact O.mul_nonneg _ _ (O.mul_nonneg _ _ (c _) (AreaLower.pw_nn K O _ (c 17) h1 _))
      (O.mul_nonneg _ _ (WilsonHalf.wl_nn K O F h1 h10 t ht0 htne Kk L a) (WilsonHalf.wl_nn K O F h1 h10 t ht0 htne Kk L b))

/-- **one row of the first product of the full Wilson list** -/
theorem first_row (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (T : Nat)
    (hT : 1 ≤ T) (ht : O.le t (cN K T)) (K' N d : Nat) (hK : 8 * (T * T) + 1 ≤ K') (hN : N + 2 = 32 * (T * T) + 32 * (T * T))
    (B : List R) (lB : B.length = N + 2) (gB : L1Full.Good K O B)
    (hb : FlowCmp.Below K O (WilsonCone.wl K O F t (K' + 1) (N + 2)) B) (a b : Nat) (ha : a ≤ 32 * (T * T)) (hb' : b ≤ 32 * (T * T))
    (μ α q : R) (hμ : O.le K.zero μ) (hα : O.le K.zero α) (hq : O.le K.zero q) (hB : YMChain.Pos K O (cgc K B B (a + b)))
    (gain : O.le (K.mul (K.mul (K.add K.one μ) α) (cgc K B B (a + b + 1))) (K.mul q (cgc K B B (a + b))))
    (scal : O.le (K.mul (K.mul (K.mul (K.add K.one μ) α) (K.mul (K.mul (cN K 2) (cN K (2 * T * (2 * T) + 2 * (2 * T + 1)))) (cN K 2)))
        (K.mul (cN K (32 * (T * T) + 32 * (T * T) + 1)) (pwR K (cN K 17) (32 * (T * T)))))
      (K.mul (K.mul μ q) (pwR K (cN K 32) (32 * (T * T))))) :
    O.le (K.mul α (cgc K (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) (a + b + 1)))
      (K.mul q (cgc K (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) (a + b))) := by
  have bd := WilsonFlowBig.tN_bounds K O h1 T t ht0 ht
  have TT : 1 ≤ T * T := Nat.mul_le_mul hT hT
  have a1 : T ≤ T * T := by
    have a := Nat.mul_le_mul (Nat.le_refl T) hT
    rw [Nat.mul_one] at a
    exact a
  have a2 : T + T ≤ K' + 1 + 2 := by
    refine Nat.le_trans (Nat.add_le_add a1 a1) (Nat.le_trans ?_ (Nat.le_trans hK (Nat.le_add_right K' 3)))
    rw [show 8 * (T * T) + 1 = T * T + T * T + (6 * (T * T) + 1) by lib_nat]
    exact Nat.le_add_right _ _
  have h2 := O.le_trans _ _ _ bd.2 (cN_mono K O h1 _ _ a2)
  have htU := O.le_trans _ _ _ ht (cN_mono K O h1 _ _ a1)
  have h32 : 1 ≤ 32 * (T * T) := Nat.mul_le_mul (show 1 ≤ 32 by decide) TT
  have hl : 32 * (T * T) < N + 2 := by
    rw [hN]
    exact Nat.add_le_add_left h32 (32 * (T * T))
  have hS : 2 * T ≤ N + 2 := by
    rw [hN, show 2 * T = T + T by lib_nat]
    have u : T ≤ 32 * (T * T) := Nat.le_trans a1 (by
      have v := Nat.mul_le_mul (show 1 ≤ 32 by decide) (Nat.le_refl (T * T))
      rw [Nat.one_mul] at v
      exact v)
    exact Nat.add_le_add u u
  have hL : 4 * (T * T) + 1 ≤ N + 2 := by
    rw [hN, show 32 * (T * T) + 32 * (T * T) = 4 * (T * T) + (60 * (T * T)) by lib_nat]
    exact Nat.add_le_add_left (Nat.mul_le_mul (show 1 ≤ 60 by decide) TT) _
  have far := wl_far K O F h1 h10 t ht0 htne (T * T) TT htU (K' + 1) (N + 1 + d + 1) h2 a b ha hb'
  have p : YMChain.Pos K O (pwR K (cN K 32) (32 * (T * T))) :=
    VLrSeq.pos_pwR K O h1 h10 _ (pos_of_ge_one K O h1 h10 32 (by decide)) _
  have c2 := B2Box.cN_nn K O h1 2
  have xa := WilsonHalf.wl_nn K O F h1 h10 t ht0 htne (K' + 1) (N + 1 + d + 1) a
  have xb := WilsonHalf.wl_nn K O F h1 h10 t ht0 htne (K' + 1) (N + 1 + d + 1) b
  refine RowLow.row_half K O F h1 h10 _ (WilsonCone.wl K O F t (K' + 1) (N + 2)) B N d a b
    (fun j => WilsonHalf.wl_nn K O F h1 h10 t ht0 htne (K' + 1) (N + 1 + d + 1) j)
    (by unfold WilsonCone.wl; exact MigdalCone.len_lmap _ 0 _) (by unfold WilsonCone.wl; exact MigdalCone.len_lmap _ 0 _) lB
    (WilsonGoodAll.wl_good_all K O F h1 h10 t ht0 htne (T * T) TT bd.1 K' (N + 2) hK hL) gB ?_ hb
    (fun j hj => WilsonHalf.wl_half K O F h1 h10 t ht0 htne T hT ht (K' + 1) (N + 1 + d + 1) j (Nat.le_succ_of_le (Nat.le_trans hS hj)))
    (cN K (2 * T * (2 * T) + 2 * (2 * T + 1)))
    (fun M => wl_mass K O F h1 h10 t ht0 htne T hT ht (K' + 1) (N + 1 + d + 1) h2 M) μ α q hμ hα hq hB gain
    (Nat.lt_of_le_of_lt ha hl) (Nat.lt_of_le_of_lt hb' hl) ?_
  · intro j hj
    have hj2 : j < N + 1 + d + 1 := Nat.lt_of_lt_of_le hj (by
      rw [show N + 1 + d + 1 = N + 2 + d by lib_nat]
      exact Nat.le_add_right _ _)
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ (N + 2) 0 j hj, RatioStep.co_lmap K _ (N + 1 + d + 1) 0 j hj2]
  · rw [hN]
    have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ (UVRec.nn_add K O _ _ h1 hμ) hα)
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ c2 (B2Box.cN_nn K O h1 (2 * T * (2 * T) + 2 * (2 * T + 1)))) c2)
    have s1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ xa xb) (UVRec.to_sub K O _ _ scal)
    have s2 := O.mul_nonneg _ _ w (UVRec.to_sub K O _ _ far)
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ s1 s2) (TripleE.le_of_eq' K O _ _ ?_)
    generalize co K (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) (32 * (T * T) + 32 * (T * T)) = u
    generalize co K (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) a = x
    generalize co K (WilsonCone.wl K O F t (K' + 1) (N + 1 + d + 1)) b = y
    generalize pwR K (cN K 17) (32 * (T * T)) = g1
    generalize pwR K (cN K 32) (32 * (T * T)) = g2
    generalize cN K (32 * (T * T) + 32 * (T * T) + 1) = m1
    generalize cN K (2 * T * (2 * T) + 2 * (2 * T + 1)) = m2
    generalize cN K 2 = m3
    lib_ring

end FirstRow

#print axioms FirstRow.lin_bd
#print axioms FirstRow.wl_mass
#print axioms FirstRow.wl_far
#print axioms FirstRow.first_row
