/-
  ym/HeatCut — T45, MK-start: a cut heat list as the reference of the Wilson list below a level.
  The length condition of ym/MonoRef.mono_good asks (N+1)(1−P²)² ≥ 1, too much for a slope that is small against the length.  A cut
  heat list is also v-good when its last ratio is small, 2 r² ≤ 1 − P², which is compatible with lying above the Wilson list:
    core_end    the one-step inequality at the cut from 2 r² ≤ 1 − ρ
    cut_good    the heat list of base P with N + 3 terms is v-good when 2 (P^(2N+5))² ≤ 1 − P²
    ratio_le    A_{m+1} ≤ P^(2m+3) A_m from 1 ≤ G P^(2m+3) and 2 T (4T+1) G ≤ D, D (1 − P) = 1
    wl_below    **then the cut Wilson list lies below the cut heat list in ratio order**
  Lean 4 core only, no axioms.
-/
import ym.MonoRef
import ym.WilsonStrict
import ym.WilsonHalf
import ym.FlowCmp
import ym.Bern

namespace HeatCut

open YMChain LinkIntegral SU2Char HeatPair MonoRef

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem core_end (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (j : Nat) (r2 ρ : R) (hρ1 : O.le ρ K.one)
    (hr : O.le (K.add r2 r2) (K.add K.one (K.neg ρ))) : TuranAll.Core K O (cN K (j + 2)) r2 K.zero ρ := by
  have two : YMChain.Pos K O (cN K 2) := SU2CharExp.pos_of_ge_one K O h1 h10 2 (by decide)
  have cj := B2Box.cN_nn K O h1 j
  have hy := UVRec.to_sub K O _ _ hρ1
  have w1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (j + 4)) (B2Box.cN_nn K O h1 (j + 4))) (UVRec.to_sub K O _ _ hr)
  have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (j + 4)) hy) cj
  unfold TuranAll.Core
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ two
  refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ w1 w2) two.1) (TripleE.le_of_eq' K O _ _ ?_)
  have e2 : cN K 2 = K.add K.one K.one := by
    show K.add K.one (K.add K.one K.zero) = K.add K.one K.one
    lib_ring
  have e4 : cN K (j + 4) = K.add K.one (K.add K.one (K.add K.one (K.add K.one (cN K j)))) := rfl
  have e3 : cN K (j + 2) = K.add K.one (K.add K.one (cN K j)) := rfl
  rw [e2, e4, e3]
  generalize cN K j = c
  lib_ring

/-- the first ratio of the heat list -/
def r0 (P : R) : R := K.mul (K.mul P P) P

theorem rs_pw (P : R) : ∀ k, rs K (r0 K P) (fun _ => K.mul P P) k = pwR K P (k + k + 3)
  | 0 => by
    show K.mul (K.mul P P) P = K.mul (K.mul (K.mul K.one P) P) P
    lib_ring
  | k + 1 => by
    have ih := rs_pw P k
    rw [show k + 1 + (k + 1) + 3 = k + k + 3 + 1 + 1 by lib_nat]
    show K.mul (K.mul P P) (rs K (r0 K P) (fun _ => K.mul P P) k) = K.mul (K.mul (pwR K P (k + k + 3)) P) P
    rw [ih]
    generalize pwR K P (k + k + 3) = x
    lib_ring

/-- **a cut heat list with a small last ratio is v-good** -/
theorem cut_good (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P : R) (hP : YMChain.Pos K O P)
    (hP1 : O.le P K.one) (j : Nat)
    (hl : O.le (K.add (K.mul (pwR K P (j + 2 + (j + 2) + 3)) (pwR K P (j + 2 + (j + 2) + 3))) (K.mul (pwR K P (j + 2 + (j + 2) + 3)) (pwR K P (j + 2 + (j + 2) + 3))))
      (K.add K.one (K.neg (K.mul P P)))) :
    L1Full.Good K O (refL K (r0 K P) (fun _ => K.mul P P) (j + 1)) := by
  have p2 := B2Box.pos_mul K O _ _ hP hP
  have p3 := B2Box.pos_mul K O _ _ p2 hP
  have pp1 : O.le (K.mul P P) K.one := by
    have a := O.mul_nonneg _ _ hP.1 (UVRec.to_sub K O _ _ hP1)
    exact UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ a (UVRec.to_sub K O _ _ hP1)) (by lib_ring)
  have h0 : O.le (K.mul (r0 K P) (r0 K P)) (pwR K (K.mul P P) 3) := TripleE.le_of_eq' K O _ _ (by
    show K.mul (K.mul (K.mul P P) P) (K.mul (K.mul P P) P) = K.mul (K.mul (K.mul K.one (K.mul P P)) (K.mul P P)) (K.mul P P)
    lib_ring)
  have sz := size_all K O h1 (r0 K P) (fun _ => K.mul P P) (fun _ => p2.1) (fun _ => O.le_refl _) h0
  refine TuranAll.good_core K O (refL K (r0 K P) (fun _ => K.mul P P) (j + 1)) (cut K (j + 1 + 3) (us K (rs K (r0 K P) (fun _ => K.mul P P))))
    (cut K (j + 1 + 2) (rs K (r0 K P) (fun _ => K.mul P P))) (cut K (j + 1 + 1) (fun _ => K.mul P P))
    (co_refL K _ _ (j + 1)) (cut_u K (rs K (r0 K P) (fun _ => K.mul P P)) (j + 1)) (cut_r K _ _ (j + 1)) h1
    (cut_nn K O _ _ (us_nn K O h1 _ (rs_nn K O _ _ p3.1 (fun _ => p2.1)))) ?_ (K.mul P P) ?_ ?_
  · intro k hk
    rw [len_refL] at hk
    rw [co_refL, cut_lt K _ _ _ hk]
    exact FlowStep.mul_ne K O F h10 _ _ (cN_ne K O h1 h10 k) (us_ne K O F h10 _ (rs_ne K O F h10 _ _ p3.2 (fun _ => p2.2)) k)
  · rw [cut_lt K _ _ _ (Nat.zero_lt_succ _), cut_lt K _ _ _ (Nat.zero_lt_succ _)]
    exact TuranAll.core_base K O h1 h10 (r0 K P) (K.mul P P) (K.add K.one (K.neg (K.mul P P))) (UVRec.to_sub K O _ _ pp1) p2.1 (by lib_ring) h0
  · intro m
    cases Nat.lt_or_ge (m + 1) (j + 1 + 1) with
    | inl h =>
      rw [cut_lt K _ _ _ h, cut_lt K _ _ _ (Nat.lt_succ_of_lt h), cut_lt K _ _ _ (Nat.lt_of_succ_lt h)]
      exact core_flat K O h1 h10 (m + 1) _ _ _ p2.1 pp1 (O.le_refl _) (sz (m + 1))
    | inr h =>
      rw [cut_ge K (j + 1 + 1) (fun _ => K.mul P P) (m + 1) h]
      cases Nat.lt_or_ge (m + 1) (j + 1 + 2) with
      | inl h2 =>
        have e : m = j + 1 := eq_of_le _ _ (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ h2)) (Nat.le_of_succ_le_succ h)
        subst e
        rw [cut_lt K _ _ _ h2, cut_lt K _ _ _ (Nat.lt_succ_self (j + 1)), rs_pw]
        exact core_end K O h1 h10 j _ (K.mul P P) pp1 hl
      | inr h2 =>
        rw [cut_ge K _ _ _ h2, cut_ge K _ _ _ (Nat.le_of_succ_le_succ h2)]
        exact core_out K O h1 _ _ (SU2CharExp.cN_nn K O h1 _)

variable (F : OField.OF K O)

/-- **the ratio of consecutive Wilson coefficients against the heat ratio** -/
theorem ratio_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (T Y i : Nat)
    (htT : O.le t (cN K T)) (hY : 1 ≤ Y) (hy : O.le (K.mul t t) (cN K Y)) (ht : O.le (K.add t t) (cN K (8 * Y + i + 2)))
    (P : R) (hP : O.le K.zero P) (hP1 : O.le P K.one) (D G : Nat) (hD : K.mul (cN K D) (K.add K.one (K.neg P)) = K.one) (hG1 : 1 ≤ G)
    (hG : 2 * (T * (4 * T + 1) * G) ≤ D) (m : Nat) (hm : O.le K.one (K.mul (cN K G) (pwR K P (m + m + 3)))) :
    O.le (WilsonTuranF.A K O F t (m + 1) (8 * Y + i + 1)) (K.mul (pwR K P (m + m + 3)) (WilsonTuranF.A K O F t m (8 * Y + i + 1))) := by
  have n0 := WilsonFar.A_nn K O F h1 h10 t ht0 m (8 * Y + i + 1)
  have n1 := WilsonFar.A_nn K O F h1 h10 t ht0 (m + 1) (8 * Y + i + 1)
  have pn := AreaLower.pw_nn K O P hP h1 (m + m + 3)
  cases Nat.lt_or_ge D ((m + m + 3) * (4 * T + 1)) with
  | inr h =>
    -- small index: the uniform factor
    have s := WilsonStrict.strict_T K O F h1 h10 t ht0 htne T Y i m htT hY hy ht
    have b := Bern.bern_lo K O h1 P hP hP1 (m + m + 3)
    have c := SU2CharExp.cN_mono K O h1 _ _ h
    rw [SU2CharExp.cN_mul] at c
    have d0 := UVRec.to_sub K O _ _ hP1
    have q : cN K (4 * T + 1) = K.add (K.mul (cN K 4) (cN K T)) K.one := by rw [cN_add, SU2CharExp.cN_mul, SU2CharExp.cN_one]
    have p : YMChain.Pos K O (cN K (4 * T + 1)) := SU2CharExp.pos_of_ge_one K O h1 h10 _ (Nat.succ_le_succ (Nat.zero_le _))
    have w1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ p.1 n0) (UVRec.to_sub K O _ _ b)
    have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ d0 n0) (UVRec.to_sub K O _ _ c)
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ s) w1) w2) (TripleE.le_of_eq' K O _ _ ?_)
    rw [q]
    generalize WilsonTuranF.A K O F t (m + 1) (8 * Y + i + 1) = a1
    generalize WilsonTuranF.A K O F t m (8 * Y + i + 1) = a0
    generalize pwR K P (m + m + 3) = x
    generalize cN K (m + m + 3) = n
    generalize K.mul (cN K 4) (cN K T) = u
    generalize K.add K.one (K.neg P) = δ at hD ⊢
    generalize cN K D = dd at hD ⊢
    have e : K.mul (K.mul δ a0) (K.add dd (K.neg (K.mul n (K.add u K.one))))
        = K.add (K.mul a0 (K.mul dd δ)) (K.neg (K.mul (K.mul δ a0) (K.mul n (K.add u K.one)))) := by lib_ring
    rw [e, hD]
    lib_ring
  | inl h =>
    -- large index: t/(m+2)
    have r := WilsonGood.A_ratio K O F h1 h10 t ht0 m (8 * Y + i + 1)
    have nat : T * G ≤ m + 2 := by
      have a : 2 * (T * (4 * T + 1) * G) ≤ (m + 2 + (m + 2)) * (4 * T + 1) :=
        Nat.le_trans hG (Nat.le_trans (Nat.le_of_lt h) (Nat.mul_le_mul (Nat.le_succ (m + m + 3) |> fun z => by
          rw [show m + 2 + (m + 2) = m + m + 3 + 1 by lib_nat]; exact z) (Nat.le_refl _)))
      rw [show 2 * (T * (4 * T + 1) * G) = (T * G) * (2 * (4 * T + 1)) by lib_nat,
        show (m + 2 + (m + 2)) * (4 * T + 1) = (m + 2) * (2 * (4 * T + 1)) by lib_nat] at a
      cases Nat.lt_or_ge (m + 2) (T * G) with
      | inr g => exact g
      | inl g =>
        have b := Nat.mul_le_mul g (Nat.le_refl (2 * (4 * T + 1)))
        rw [show (m + 2).succ * (2 * (4 * T + 1)) = (m + 2) * (2 * (4 * T + 1)) + (8 * T + 1) + 1 by
          show (m + 2 + 1) * (2 * (4 * T + 1)) = _
          lib_nat] at b
        have c := Nat.le_trans b a
        exact absurd (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right ((m + 2) * (2 * (4 * T + 1))) (8 * T + 1))) c) (Nat.not_succ_le_self _)
    have c := SU2CharExp.cN_mono K O h1 _ _ nat
    rw [SU2CharExp.cN_mul] at c
    have p : YMChain.Pos K O (cN K (m + 2)) := SU2CharExp.pos_of_ge_one K O h1 h10 _ (Nat.succ_le_succ (Nat.zero_le _))
    have w1 := O.mul_nonneg _ _ n0 (UVRec.to_sub K O _ _ htT)
    have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 T) n0) (UVRec.to_sub K O _ _ hm)
    have w3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ pn n0) (UVRec.to_sub K O _ _ c)
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ r) w1) w2) w3)
      (TripleE.le_of_eq' K O _ _ ?_)
    generalize WilsonTuranF.A K O F t (m + 1) (8 * Y + i + 1) = a1
    generalize WilsonTuranF.A K O F t m (8 * Y + i + 1) = a0
    generalize pwR K P (m + m + 3) = x
    generalize cN K (m + 2) = n
    generalize cN K T = u
    generalize cN K G = g
    lib_ring

/-- **the cut Wilson list below the cut heat list** -/
theorem wl_below (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero) (P : R)
    (Kk N : Nat) (gB : L1Full.Good K O (refL K (r0 K P) (fun _ => K.mul P P) N))
    (hr : ∀ m, m < N + 2 → O.le (WilsonTuranF.A K O F t (m + 1) (Kk + 1)) (K.mul (pwR K P (m + m + 3)) (WilsonTuranF.A K O F t m (Kk + 1)))) :
    FlowCmp.Below K O (WilsonCone.wl K O F t Kk (N + 3)) (refL K (r0 K P) (fun _ => K.mul P P) N) := by
  refine FlowCmp.ratio_formB K O F _ _ (N + 3) (by unfold WilsonCone.wl; exact MigdalCone.len_lmap _ 0 _) (len_refL K _ _ N) gB
    (fun j => WilsonHalf.wl_nn K O F h1 h10 t ht0 htne Kk (N + 3) j) ?_
  intro m
  cases Nat.lt_or_ge (m + 1) (N + 3) with
  | inr h =>
    have z : co K (WilsonCone.wl K O F t Kk (N + 3)) (m + 1) = K.zero := by
      unfold WilsonCone.wl
      exact RatioStep.co_lmap_ge K _ _ 0 (m + 1) h
    rw [z, show K.mul K.zero (co K (refL K (r0 K P) (fun _ => K.mul P P) N) m) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (WilsonHalf.wl_nn K O F h1 h10 t ht0 htne Kk (N + 3) m) (gB.1 (m + 1))
  | inl h =>
    have u0 := gB.1 m
    have i0 := F.inv_pos _ (WilsonGood.cS_nn K O F h1 h10 t ht0 0 (Kk + 1)) (WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 Kk)
    have w := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (m + 2)) u0) i0)
      (UVRec.to_sub K O _ _ (hr m (Nat.lt_of_succ_lt_succ h)))
    refine UVRec.of_cert K O _ _ _ w ?_
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ _ 0 (m + 1) h, RatioStep.co_lmap K _ _ 0 m (Nat.lt_of_succ_lt h), Nat.zero_add, Nat.zero_add,
      WilsonTuranF.cS_eq K O F h1 h10 t (m + 1) (Kk + 1), WilsonTuranF.cS_eq K O F h1 h10 t m (Kk + 1), co_refL, co_refL,
      cut_lt K _ _ _ h, cut_lt K _ _ _ (Nat.lt_of_succ_lt h)]
    have us1 : us K (rs K (r0 K P) (fun _ => K.mul P P)) (m + 1)
        = K.mul (pwR K P (m + m + 3)) (us K (rs K (r0 K P) (fun _ => K.mul P P)) m) := by
      rw [← rs_pw K P m]
      rfl
    rw [us1]
    show _ = K.mul (K.mul (K.mul (cN K (m + 1 + 1)) _) _) _
    generalize WilsonTuranF.A K O F t (m + 1) (Kk + 1) = a1
    generalize WilsonTuranF.A K O F t m (Kk + 1) = a0
    generalize us K (rs K (r0 K P) (fun _ => K.mul P P)) m = u
    generalize pwR K P (m + m + 3) = x
    generalize cN K (m + 1 + 1) = c2
    generalize cN K (m + 1) = c1
    generalize F.inv (SU2CharExp.cS K O F t 0 (Kk + 1)) = i
    lib_ring

end HeatCut

#print axioms HeatCut.core_end
#print axioms HeatCut.cut_good
#print axioms HeatCut.ratio_le
#print axioms HeatCut.wl_below
