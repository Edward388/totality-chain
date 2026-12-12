/-
  ns/CutChoice.lean — T37 (goal G859c2-s3k, piece d4c2): the Agmon cut below the truncation radius, over an ordered
  ring. With s(m) = m²·Z (ns/AgmonRadius), if Z ≤ A ≤ 3·s(M+1) and 1 ≤ M (ns/WtBound: Z ≤ A ≤ 3(M+1)²Z), there is a
  cut Kc with
      Kc + 1 ≤ M,   A ≤ 4·s(Kc+2),   s(Kc+2) ≤ 4·A,
  the hypotheses of ForceAgmon.force_agmon (Kc + 1 ≤ M) and of AgmonCut.y_sq (F = G = 4, r = Kc + 2). Three cases on
  the dyadic radius r of AgmonRadius.radius_exists: r = 1 (Kc = 0), 2 ≤ r ≤ M + 1 (Kc = r − 2), r > M + 1 (Kc = M − 1).
    cadd, s_le, four_ge, ble_le', gt_of_ble_false', cut_exists
  Lean 4 core plus ns/AgmonRadius, ns/VarChainS.
-/
import ns.AgmonRadius
import ns.VarChainS

namespace CutChoice
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGlobal AsumCubic AgmonRadius

theorem ble_le' : ∀ a b : Nat, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_le' a b h)

theorem gt_of_ble_false' : ∀ a b : Nat, Nat.ble a b = false → b < a
  | 0, _, h => nomatch h
  | a + 1, 0, _ => Nat.succ_pos a
  | a + 1, b + 1, h => Nat.succ_lt_succ (gt_of_ble_false' a b h)

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem cadd (m : Nat) : ∀ d, castN K (m + d) = K.add (castN K m) (castN K d)
  | 0 => show castN K m = K.add (castN K m) K.zero by lib_ring
  | d + 1 => by
    show K.add K.one (castN K (m + d)) = K.add (castN K m) (K.add K.one (castN K d))
    rw [cadd m d]; lib_ring

theorem s_le (Z : R) (hZ : O.nn Z) (a b : Nat) (h : a ≤ b) : Le K O.toCone (s K Z a) (s K Z b) := by
  have q := AgmonChoice.sq_mono K O _ _ (NS3DScheme.castN_nn K O a) (NS3DScheme.castN_nn K O b) (VarChainS.castN_le K O a b h)
  have m := le_mul_nn K O.toCone Z _ _ hZ q
  exact le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by show K.mul (K.mul (castN K a) (castN K a)) Z = _; lib_ring))
    (le_trans' K O.toCone _ _ _ m (le_of_eq3 K O _ _ (by show _ = K.mul (K.mul (castN K b) (castN K b)) Z; lib_ring)))

/-- 3·x ≤ 4·x for x ≥ 0 -/
theorem four_ge (x : R) (hx : O.nn x) :
    Le K O.toCone (K.mul (K.add (K.add K.one K.one) K.one) x) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) x) :=
  ⟨x, hx, by lib_ring⟩

/-- **A cut Kc + 1 ≤ M with A ≤ 4·s(Kc+2) and s(Kc+2) ≤ 4·A.** -/
theorem cut_exists (Z A : R) (hZ : O.nn Z) (M : Nat) (hM1 : 1 ≤ M) (hZA : Le K O.toCone Z A)
    (hAM : Le K O.toCone A (K.mul (K.add (K.add K.one K.one) K.one) (s K Z (M + 1)))) :
    ∃ Kc : Nat, Kc + 1 ≤ M ∧
      Le K O.toCone A (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (s K Z (Kc + 2))) ∧
      Le K O.toCone (s K Z (Kc + 2)) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) A) := by
  have hA : O.nn A := by
    obtain ⟨e, he, hE⟩ := hZA
    rw [← hE]; exact O.nn_add _ _ hZ he
  have h4 : O.nn (K.add (K.add K.one K.one) (K.add K.one K.one)) :=
    O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
  have hA4 : Le K O.toCone A (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) A) :=
    ⟨K.add (K.add A A) A, O.nn_add _ _ (O.nn_add _ _ hA hA) hA, by lib_ring⟩
  have hsM : O.nn (s K Z (M + 1)) := O.nn_mul _ _ (O.nn_sq _) hZ
  -- A ≤ 4·s(M+1) = s((M+1) + (M+1))
  have hA4M : Le K O.toCone A (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (s K Z (M + 1))) :=
    le_trans' K O.toCone _ _ _ hAM (four_ge K O _ hsM)
  have hbig : Le K O.toCone A (s K Z ((M + 1 + M) + 1)) := by
    refine le_trans' K O.toCone _ _ _ hA4M (le_of_eq3 K O _ _ ?_)
    show _ = K.mul (K.mul (castN K ((M + 1) + (M + 1))) (castN K ((M + 1) + (M + 1)))) Z
    rw [cadd K (M + 1) (M + 1)]
    show K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul (castN K (M + 1)) (castN K (M + 1))) Z) = _
    lib_ring
  obtain ⟨r, hlo, hhi⟩ := radius_exists K O Z A hZ (M + 1 + M) hZA hbig
  cases r with
  | zero =>
    refine ⟨0, hM1, le_trans' K O.toCone _ _ _ hhi (le_mul_nn K O.toCone _ _ _ h4 (s_le K O Z hZ 1 2 (Nat.le_succ 1))), ?_⟩
    have m := le_mul_nn K O.toCone (K.add (K.add K.one K.one) (K.add K.one K.one)) _ _ h4 hZA
    refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_) m
    show K.mul (K.mul (K.add K.one (K.add K.one K.zero)) (K.add K.one (K.add K.one K.zero))) Z = _
    lib_ring
  | succ r' =>
    cases hb : Nat.ble (r' + 1) M with
    | true =>
      exact ⟨r', ble_le' _ _ hb, hhi, le_trans' K O.toCone _ _ _ hlo hA4⟩
    | false =>
      have hlt := gt_of_ble_false' _ _ hb
      cases M with
      | zero => exact absurd hM1 (Nat.not_succ_le_zero 0)
      | succ M' =>
        refine ⟨M', Nat.le_refl _, hA4M, ?_⟩
        exact le_trans' K O.toCone _ _ _ (s_le K O Z hZ (M' + 2) (r' + 1 + 1) (Nat.le_trans hlt (Nat.le_succ _)))
          (le_trans' K O.toCone _ _ _ hlo hA4)

end Ring

end CutChoice

#print axioms CutChoice.ble_le'
#print axioms CutChoice.gt_of_ble_false'
#print axioms CutChoice.cadd
#print axioms CutChoice.s_le
#print axioms CutChoice.four_ge
#print axioms CutChoice.cut_exists
