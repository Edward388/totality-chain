/-
  lang/Orb36 — T47, cycle 592: **the 36a theta coefficients vanish at even n**: c3 (2m) = 0
  (the rotation Rt permutes the pairs (x, y), x ≡ 1 (mod 3), of norm 2m; Σx = Σx' = Σx'' and x + x' + x'' = 0, so 3·c3 = 0).

    pI, rtI, pre_count, bij, img_sum, c3_even
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Rot36

namespace Theta36

open DetChain YMChain FiniteRecChain HeckeMult GaussInt LibGcd Hecke32

def pI (n : Nat) (z : Int × Int) : Int := if P3 n z then Z.one else Z.zero
def rtI (z w : Int × Int) : Int := if Rt z w then Z.one else Z.zero

theorem in_box (n : Nat) (w : Int × Int) (h : P3 n w) : Int.natAbs w.1 ≤ n ∧ Int.natAbs w.2 ≤ n := abs_bound w.1 w.2 n h.1

/-- Σ_z [P3 z]·[Rt z w] = [P3 w] for even norm. -/
theorem pre_count (m : Nat) (w : Int × Int) :
    sumK Z (fun z => Z.mul (pI (2 * m) z) (rtI z w)) (box (2 * m)) = pI (2 * m) w := by
  by_cases hw : P3 (2 * m) w
  · obtain ⟨z0, hz0⟩ := rt_pre m w.1 w.2 hw.1
    have hP0 : P3 (2 * m) z0 := (rt_P _ z0 w hz0).mpr hw
    have hpt : ∀ z, Z.mul (pI (2 * m) z) (rtI z w) = Z.mul (delta Z z z0) Z.one := fun z => by
      unfold pI rtI
      by_cases hz : z = z0
      · rw [hz, ite_pos' _ _ hP0, ite_pos' _ _ hz0]; unfold delta; rw [ite_pos' _ _ rfl]
      · rw [ite_neg' _ _ (fun hr => hz (rt_pre_uniq z z0 w hr hz0))]; unfold delta; rw [ite_neg' _ _ hz]; lib_ring
    rw [sumK_ext Z _ _ hpt, ← sumK_mul, count_box Z z0 _ (in_box _ z0 hP0).1 (in_box _ z0 hP0).2]
    unfold pI; rw [ite_pos' _ _ hw]; lib_ring
  · have hpt : ∀ z, Z.mul (pI (2 * m) z) (rtI z w) = Z.zero := fun z => by
      unfold pI rtI
      by_cases hr : Rt z w
      · rw [ite_neg' _ _ (fun hz => hw ((rt_P _ z w hr).mp hz))]; lib_ring
      · rw [ite_neg' _ _ hr]; lib_ring
    rw [sumK_ext Z _ _ hpt, HeckePrime.zsumR]
    unfold pI; rw [ite_neg' _ _ hw]

/-- Σ_z [P3 z] Σ_w [Rt z w] g(w) = Σ_w [P3 w] g(w). -/
theorem bij (m : Nat) (g : Int × Int → Int) :
    sumK Z (fun z => Z.mul (pI (2 * m) z) (sumK Z (fun w => Z.mul (rtI z w) (g w)) (box (2 * m)))) (box (2 * m)) =
      sumK Z (fun w => Z.mul (pI (2 * m) w) (g w)) (box (2 * m)) := by
  rw [sumK_ext Z _ _ (fun z => mul_sumK Z _ _ _), sumK_swap]
  apply sumK_ext; intro w
  rw [show sumK Z (fun z => Z.mul (pI (2 * m) z) (Z.mul (rtI z w) (g w))) (box (2 * m)) =
      sumK Z (fun z => Z.mul (Z.mul (pI (2 * m) z) (rtI z w)) (g w)) (box (2 * m)) from
    sumK_ext Z _ _ (fun z => by lib_ring) _, ← sumK_mul, pre_count]

/-- For P3 z: Σ_w [Rt z w] g(w) = g(image). -/
theorem img_sum (m : Nat) (z : Int × Int) (hz : P3 (2 * m) z) (g : Int × Int → Int) :
    ∃ w0, Rt z w0 ∧ P3 (2 * m) w0 ∧ sumK Z (fun w => Z.mul (rtI z w) (g w)) (box (2 * m)) = g w0 := by
  obtain ⟨w0, hw0⟩ := rt_img m z.1 z.2 hz.1
  have hP : P3 (2 * m) w0 := (rt_P _ z w0 hw0).mp hz
  refine ⟨w0, hw0, hP, ?_⟩
  have hpt : ∀ w, Z.mul (rtI z w) (g w) = Z.mul (delta Z w w0) (g w) := fun w => by
    unfold rtI
    by_cases hw : w = w0
    · rw [hw, ite_pos' _ _ hw0]; unfold delta; rw [ite_pos' _ _ rfl]
    · rw [ite_neg' _ _ (fun hr => hw (rt_uniq z w w0 hr hw0))]; unfold delta; rw [ite_neg' _ _ hw]
  rw [sumK_ext Z _ _ hpt, pick_box Z g w0 _ (in_box _ w0 hP).1 (in_box _ w0 hP).2]

/-- **c3 (2m) = 0.** -/
theorem c3_even (m : Nat) : c3 (2 * m) = 0 := by
  have h0 : c3 (2 * m) = sumK Z (fun z => Z.mul (pI (2 * m) z) z.1) (box (2 * m)) := by
    unfold c3 box; rw [sumK_pairs]
    exact sumK_ext Z _ _ (fun x => sumK_ext Z _ _ (fun y => by
      unfold F3 pI; by_cases h : P3 (2 * m) (x, y)
      · rw [ite_pos' _ _ h, ite_pos' _ _ h]; exact (Z.one_mul _).symm
      · rw [ite_neg' _ _ h, ite_neg' _ _ h]; exact (DetChain.zero_mul' Z _).symm) _) _
  let g1 : Int × Int → Int := fun w => w.1
  let g2 : Int × Int → Int := fun w => sumK Z (fun v => Z.mul (rtI w v) v.1) (box (2 * m))
  have e1 := bij m g1
  have e2 := bij m g2
  -- S0 + S1 + S2 = 0 pointwise
  have hsum : ∀ z, Z.add (Z.add (Z.mul (pI (2 * m) z) z.1) (Z.mul (pI (2 * m) z) (sumK Z (fun w => Z.mul (rtI z w) (g1 w)) (box (2 * m)))))
      (Z.mul (pI (2 * m) z) (sumK Z (fun w => Z.mul (rtI z w) (g2 w)) (box (2 * m)))) = Z.zero := fun z => by
    by_cases hz : P3 (2 * m) z
    · obtain ⟨w0, hw0, hP0, hs1⟩ := img_sum m z hz g1
      obtain ⟨w0', hw0', _, hs2⟩ := img_sum m z hz g2
      have hww : w0' = w0 := rt_uniq z w0' w0 hw0' hw0
      rw [hww] at hs2
      obtain ⟨v0, hv0, _, hs3⟩ := img_sum m w0 hP0 (fun v => v.1)
      rw [hs1, hs2]
      show Z.add (Z.add (Z.mul (pI (2 * m) z) z.1) (Z.mul (pI (2 * m) z) w0.1)) (Z.mul (pI (2 * m) z) (sumK Z (fun v => Z.mul (rtI w0 v) v.1) (box (2 * m)))) = Z.zero
      rw [hs3]
      have ho := orbit_sum z w0 v0 hw0 hv0
      calc _ = Z.mul (pI (2 * m) z) (z.1 + w0.1 + v0.1) := by show _ = Z.mul _ (Z.add (Z.add _ _) _); lib_ring
        _ = _ := by rw [ho]; exact DetChain.mul_zero Z _
    · unfold pI; rw [ite_neg' _ _ hz]; lib_ring
  have htot := sumK_ext Z _ _ hsum (box (2 * m))
  rw [sumK_add, sumK_add, e1, e2, HeckePrime.zsumR] at htot
  -- the second term: Σ_w [P3 w] g2(w) = S1 = S0
  have e3 : sumK Z (fun w => Z.mul (pI (2 * m) w) (g2 w)) (box (2 * m)) = sumK Z (fun w => Z.mul (pI (2 * m) w) (g1 w)) (box (2 * m)) := bij m g1
  rw [e3] at htot
  rw [h0]
  generalize sumK Z (fun z => Z.mul (pI (2 * m) z) z.1) (box (2 * m)) = S at htot ⊢
  have : (fun w => Z.mul (pI (2 * m) w) (g1 w)) = (fun w => Z.mul (pI (2 * m) w) w.1) := rfl
  exact HeckeInert.int_cancel' S 0 2 (by
    show S * 3 = 0 * 3
    calc S * 3 = Z.add (Z.add S S) S := by show S * 3 = S + S + S; lib_int
      _ = 0 := htot
      _ = 0 * 3 := by lib_int)

end Theta36

#print axioms Theta36.in_box
#print axioms Theta36.pre_count
#print axioms Theta36.bij
#print axioms Theta36.img_sum
#print axioms Theta36.c3_even
