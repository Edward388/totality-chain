/-
  ym/SeqCS — T45C-g5 step c10: the Cauchy–Schwarz inequality for limits of rational sequences, in the RNonneg
  language of ym/YMOpen (no real numbers needed).  For coefficient sequences p, q, r that are Cauchy and bounded by
  B, if the form x² p_n + 2xy q_n + y² r_n is RNonneg for every fixed rational x, y, then p_n (p_n r_n − q_n²) is
  RNonneg: take x = q_m, y = −p_m at an index m past the Cauchy index and compare with a later index by
  ym/ApproxCS.form_approx.
    abs_of        every rational is ±(a nonnegative rational)
    abs_le        |x| ≤ B from the two-sided bound
    sq_le         0 ≤ s ≤ 2B ⇒ s² ≤ (2B)²
    cs_seq        the statement above
  Lean 4 core only, no axioms.
-/
import ym.ApproxCS
import ym.RNonnegOf

namespace SeqCS

open LibRat LibRing ApproxCS Open.YangMillsC.RatORing

theorem abs_of (x : Q) : ∃ px, ratPos.nn px ∧ (x = px ∨ x = ratR.neg px) := by
  cases LibOF.OF.total ratOF x with
  | inl h => exact ⟨x, h, Or.inl rfl⟩
  | inr h => exact ⟨ratR.neg x, h, Or.inr (by lib_ring)⟩

theorem abs_le (x px B : Q) (hx : x = px ∨ x = ratR.neg px) (hB : Near B x ratR.zero) :
    ratPos.nn (sub ratR B px) := by
  cases hx with
  | inl e => rw [e] at hB; exact nn_of_eq (by unfold sub; lib_ring) hB.1
  | inr e => rw [e] at hB; exact nn_of_eq (by unfold sub; lib_ring) hB.2

theorem sq_le (s B : Q) (hs : ratPos.nn s) (hB : ratPos.nn B) (h : ratPos.nn (sub ratR (ratR.add B B) s)) :
    ratPos.nn (sub ratR (ratR.mul (ratR.add B B) (ratR.add B B)) (ratR.mul s s)) :=
  nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_mul _ _ h (ratPos.nn_add _ _ (ratPos.nn_add _ _ hB hB) hs))

/-- **Cauchy–Schwarz for limits of rational sequences** -/
theorem cs_seq (p q r : Nat → Q) (B : Q) (hB0 : ratPos.nn B)
    (hB : ∀ m, Near B (p m) ratR.zero ∧ Near B (q m) ratR.zero)
    (hc : ∀ η, ratPos.nn η → η ≠ ratR.zero → ∃ N1, ∀ m n, N1 ≤ m → N1 ≤ n →
      Near η (p n) (p m) ∧ Near η (q n) (q m) ∧ Near η (r n) (r m))
    (hQ : ∀ x y, Open.YangMills.RNonneg (fun n => qf x y (p n) (q n) (r n))) :
    Open.YangMills.RNonneg (fun n => ratR.mul (p n) (ratR.add (ratR.mul (p n) (r n)) (ratR.neg (ratR.mul (q n) (q n))))) := by
  intro e he
  have hM : ratPos.nn (ratR.add (ratR.mul (ratR.add B B) (ratR.add B B)) ratR.one) :=
    ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_add _ _ hB0 hB0) (ratPos.nn_add _ _ hB0 hB0))
      (LibOF.nn_one ratR ratPos)
  obtain ⟨δ, hδ, hδ0, hMδ, _⟩ := RNonnegOf.pick_delta _ e hM he.1 he.2
  obtain ⟨N1, hN1⟩ := hc δ hδ hδ0
  refine ⟨N1, fun m hm => ?_⟩
  obtain ⟨N0, hN0⟩ := hQ (q m) (ratR.neg (p m)) δ ⟨hδ, hδ0⟩
  have hn0 : N0 ≤ N0 + m := Nat.le_add_right N0 m
  have hn1 : N1 ≤ N0 + m := Nat.le_trans hm (Nat.le_add_left m N0)
  have A := hN0 (N0 + m) hn0
  obtain ⟨n1, n2, n3⟩ := hN1 m (N0 + m) hm hn1
  obtain ⟨px, hpx, ex⟩ := abs_of (q m)
  obtain ⟨py, hpy, ey⟩ := abs_of (ratR.neg (p m))
  have F := form_approx (q m) (ratR.neg (p m)) px py δ (p (N0 + m)) (q (N0 + m)) (r (N0 + m)) (p m) (q m) (r m)
    hpx hpy ex ey n1 n2 n3
  have bx := abs_le (q m) px B ex (hB m).2
  have by' : ratPos.nn (sub ratR B py) := by
    cases ey with
    | inl e1 =>
      have e2 : p m = ratR.neg py := by rw [← e1]; lib_ring
      exact abs_le (p m) py B (Or.inr e2) (hB m).1
    | inr e1 =>
      have e2 : p m = py := by
        have : ratR.neg (ratR.neg (p m)) = ratR.neg (ratR.neg py) := by rw [e1]
        rw [show ratR.neg (ratR.neg (p m)) = p m by lib_ring, show ratR.neg (ratR.neg py) = py by lib_ring] at this
        exact this
      exact abs_le (p m) py B (Or.inl e2) (hB m).1
  have hS := sq_le (ratR.add px py) B (ratPos.nn_add _ _ hpx hpy) hB0
    (nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ bx by'))
  have T := ratPos.nn_mul _ _ hS hδ
  have eqv : qf (q m) (ratR.neg (p m)) (p m) (q m) (r m) =
      ratR.mul (p m) (ratR.add (ratR.mul (p m) (r m)) (ratR.neg (ratR.mul (q m) (q m)))) := by
    unfold qf; lib_ring
  rw [eqv] at F
  have A' : ratPos.nn (ratR.add (qf (q m) (ratR.neg (p m)) (p (N0 + m)) (q (N0 + m)) (r (N0 + m))) δ) := by
    have h : ratPos.nn (sub ratR (qf (q m) (ratR.neg (p m)) (p (N0 + m)) (q (N0 + m)) (r (N0 + m))) (ratR.neg δ)) := A
    exact nn_of_eq (by unfold sub; lib_ring) h
  have hMδ' : ratPos.nn (sub ratR e (ratR.mul (ratR.add (ratR.mul (ratR.add B B) (ratR.add B B)) ratR.one) δ)) := hMδ
  show ratPos.nn (sub ratR (ratR.mul (p m) (ratR.add (ratR.mul (p m) (r m)) (ratR.neg (ratR.mul (q m) (q m))))) (ratR.neg e))
  generalize qf (q m) (ratR.neg (p m)) (p (N0 + m)) (q (N0 + m)) (r (N0 + m)) = Qn at F A'
  generalize ratR.mul (p m) (ratR.add (ratR.mul (p m) (r m)) (ratR.neg (ratR.mul (q m) (q m)))) = V at F ⊢
  generalize ratR.add px py = S at F hS T
  have F' : ratPos.nn (sub ratR V (ratR.add Qn (ratR.neg (ratR.mul (ratR.mul S S) δ)))) := F
  exact nn_of_eq (by unfold sub; lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ F' A') T) hMδ')

end SeqCS

#print axioms SeqCS.abs_of
#print axioms SeqCS.abs_le
#print axioms SeqCS.sq_le
#print axioms SeqCS.cs_seq
