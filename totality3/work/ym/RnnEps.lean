/-
  ym/RnnEps — T45C-g5 step 9 (first piece): removing the slack e from a limit inequality.  The lattice gap
  inequalities of ym/GapRnn, ym/ObsLim and ym/FamLim hold as RNonneg (X + e) for every e > 0; the mass-gap clause
  MassGapG of stmt/clay/YMClay has no slack, so we need
      (∀ e > 0, RNonneg (s + e))  ⇒  RNonneg s.
    rnn_eps   the slack lemma (e/2 from lib/CauchySeq.half)
    rnn_add   RNonneg s, RNonneg t ⇒ RNonneg (s + t)
    rnn_le    RNonneg s, s ≤ t pointwise ⇒ RNonneg t
    drop_E    r ≤ 1, E′ ≥ 0: the shifted gap r(A + 2E′) + e ≥ B + 2E′ gives r A + e ≥ B
  Lean 4 core only, no axioms.
-/
import ym.YMOpen

namespace RnnEps

open LibRat LibRing Open.YangMills

theorem rnn_eps (s : RS) (h : ∀ e, qpos e → RNonneg (fun n => ratR.add (s n) e)) : RNonneg s := by
  intro e he
  have hd := LibCauchy.half_pos ratR ratPos ratOF he
  have ea := LibCauchy.half_add ratR ratPos ratOF he
  obtain ⟨N, hN⟩ := h _ hd _ hd
  refine ⟨N, fun n hn => ?_⟩
  have t := hN n hn
  generalize LibCauchy.half ratR ratPos ratOF e = d at t ea
  rw [← ea]
  change ratPos.nn (sub ratR (s n) (ratR.neg (ratR.add d d)))
  change ratPos.nn (sub ratR (ratR.add (s n) d) (ratR.neg d)) at t
  have q : sub ratR (s n) (ratR.neg (ratR.add d d)) = sub ratR (ratR.add (s n) d) (ratR.neg d) := by
    unfold sub; lib_ring
  rw [q]; exact t

/-- RNonneg is closed under addition -/
theorem rnn_add (s t : RS) (hs : RNonneg s) (ht : RNonneg t) : RNonneg (fun n => ratR.add (s n) (t n)) := by
  intro e he
  have hd := LibCauchy.half_pos ratR ratPos ratOF he
  have ea := LibCauchy.half_add ratR ratPos ratOF he
  obtain ⟨N1, h1⟩ := hs _ hd
  obtain ⟨N2, h2⟩ := ht _ hd
  refine ⟨N1 + N2, fun n hn => ?_⟩
  have a1 := h1 n (Nat.le_trans (Nat.le_add_right N1 N2) hn)
  have a2 := h2 n (Nat.le_trans (Nat.le_add_left N2 N1) hn)
  generalize LibCauchy.half ratR ratPos ratOF e = d at a1 a2 ea
  rw [← ea]
  change ratPos.nn (sub ratR (ratR.add (s n) (t n)) (ratR.neg (ratR.add d d)))
  change ratPos.nn (sub ratR (s n) (ratR.neg d)) at a1
  change ratPos.nn (sub ratR (t n) (ratR.neg d)) at a2
  have q : sub ratR (ratR.add (s n) (t n)) (ratR.neg (ratR.add d d)) =
      ratR.add (sub ratR (s n) (ratR.neg d)) (sub ratR (t n) (ratR.neg d)) := by
    unfold sub; lib_ring
  rw [q]; exact ratPos.nn_add _ _ a1 a2

/-- RNonneg is monotone under a pointwise bound -/
theorem rnn_le (s t : RS) (h : ∀ n, ratPos.nn (sub ratR (t n) (s n))) (hs : RNonneg s) : RNonneg t := by
  intro e he
  obtain ⟨N, hN⟩ := hs e he
  refine ⟨N, fun n hn => ?_⟩
  have a := hN n hn
  change ratPos.nn (sub ratR (s n) (ratR.neg e)) at a
  change ratPos.nn (sub ratR (t n) (ratR.neg e))
  have q : sub ratR (t n) (ratR.neg e) = ratR.add (sub ratR (s n) (ratR.neg e)) (sub ratR (t n) (s n)) := by
    unfold sub; lib_ring
  rw [q]; exact ratPos.nn_add _ _ a (h n)

/-- dropping the shift 2E′ of ym/GapClose, ym/ObsLim, ym/FamLim when r ≤ 1:
    RNonneg (r (A + 2E′) + e − (B + 2E′)) ⇒ RNonneg (r A + e − B) -/
theorem drop_E (A B : RS) (r e E : Q) (hE : ratPos.nn E) (hr : ratPos.nn (sub ratR ratR.one r))
    (h : RNonneg (fun n => ratR.add (ratR.add (ratR.mul r (ratR.add (A n) (ratR.add E E))) e)
      (ratR.neg (ratR.add (B n) (ratR.add E E))))) :
    RNonneg (fun n => ratR.add (ratR.add (ratR.mul r (A n)) e) (ratR.neg (B n))) := by
  refine rnn_le _ _ (fun n => ?_) h
  have q : sub ratR (ratR.add (ratR.add (ratR.mul r (A n)) e) (ratR.neg (B n)))
      (ratR.add (ratR.add (ratR.mul r (ratR.add (A n) (ratR.add E E))) e) (ratR.neg (ratR.add (B n) (ratR.add E E)))) =
      ratR.add (ratR.mul E (sub ratR ratR.one r)) (ratR.mul E (sub ratR ratR.one r)) := by
    unfold sub; lib_ring
  rw [q]
  have m := ratPos.nn_mul _ _ hE hr
  exact ratPos.nn_add _ _ m m

end RnnEps

#print axioms RnnEps.rnn_eps
#print axioms RnnEps.rnn_add
#print axioms RnnEps.rnn_le
#print axioms RnnEps.drop_E
