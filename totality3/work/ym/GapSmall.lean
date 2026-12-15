/-
  ym/GapSmall — T45C-g5 step 8: the smallness hypothesis of the gap step can be met by a small error E.
  With B = M + 2E, the gap step (CSErr.gap_err through ym/GapNormN) needs
      ¬ ( P ≤ dE(E, M) (W_{k+1}(B) + B^m) ),    dE(E, M) = 4E·M + 4E·E,
  and this follows from the E-linear sufficient condition  2 · 4E(M + 1) (W_{k+1}(M + 2) + (M + 2)^m) ≤ P
  for 0 ≤ E ≤ 1, P > 0:
    mul_mono    0 ≤ x ≤ x′, 0 ≤ y ≤ y′ ⇒ x y ≤ x′ y′
    wErr_mono   0 ≤ a ≤ b ⇒ W_k(a) ≤ W_k(b)
    not_le_half 0 < P, Q + Q ≤ P ⇒ ¬ P ≤ Q
    dE_le       0 ≤ E ≤ 1, M ≥ 0 ⇒ dE(E, M) ≤ 4E(M + 1)
    gap_small   the smallness hypothesis from the sufficient condition
  Lean 4 core only, no axioms.
-/
import ym.GapIterR

namespace GapSmall

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing

theorem mul_mono (x x' y y' : Q) (hx : ratO.le ratR.zero x) (hxx : ratO.le x x') (hy : ratO.le ratR.zero y)
    (hyy : ratO.le y y') : ratO.le (ratR.mul x y) (ratR.mul x' y') := by
  have s1 := ExpProdTail.mul_le_l ratR ratO x hx hyy
  have hy' : ratO.le ratR.zero y' := ratO.le_trans _ _ _ hy hyy
  have s2 := ratO.mul_le_mul_right _ _ y' hxx hy'
  exact ratO.le_trans _ _ _ s1 s2

theorem pw_mono (a b : Q) (ha : ratO.le ratR.zero a) (hab : ratO.le a b) :
    ∀ n, ratO.le (LinkIntegral.pwR ratR a n) (LinkIntegral.pwR ratR b n)
  | 0 => ratO.le_refl _
  | n + 1 => mul_mono _ _ _ _ (GapIterR.pw_nn a ha n) (pw_mono a b ha hab n) ha hab

theorem wErr_mono (a b : Q) (ha : ratO.le ratR.zero a) (hab : ratO.le a b) :
    ∀ k, ratO.le (CSErr.wErr ratR a k) (CSErr.wErr ratR b k)
  | 0 => ratO.le_refl _
  | k + 1 => by
    have hb : ratO.le ratR.zero b := ratO.le_trans _ _ _ ha hab
    have p0 := GapIterR.pw_nn a ha (CSGap.ee k)
    have pm := pw_mono a b ha hab (CSGap.ee k)
    have w0 := CSErr.wErr_nn ratR ratO one_nn a ha k
    have wm := wErr_mono a b ha hab k
    have t1 := mul_mono _ _ _ _ p0 pm p0 pm
    have ap := mul_mono _ _ _ _ ha hab p0 pm
    have ap0 : ratO.le ratR.zero (ratR.mul a (LinkIntegral.pwR ratR a (CSGap.ee k))) := ratO.mul_nonneg _ _ ha p0
    have ww0 := TMZ.nn_add ratR ratO _ _ w0 w0
    have t2 := mul_mono _ _ _ _ ap0 ap ww0 (ratO.add_le_add _ _ _ _ wm wm)
    have t3 := mul_mono _ _ _ _ w0 wm w0 wm
    exact ratO.add_le_add _ _ _ _ (ratO.add_le_add _ _ _ _ t1 t2) t3

theorem not_le_half (P Q0 : Q) (hP : ratO.le ratR.zero P) (hP0 : P ≠ ratR.zero)
    (h : ratO.le (ratR.add Q0 Q0) P) : ¬ ratO.le P Q0 := fun hle => by
  have a := ratO.add_le_add _ _ _ _ hle hle
  have b := ratO.le_trans _ _ _ a h
  have c := ratO.add_le_add _ _ _ _ b (ratO.le_refl (ratR.neg P))
  have e1 : ratR.add (ratR.add P P) (ratR.neg P) = P := by lib_ring
  have e2 : ratR.add P (ratR.neg P) = ratR.zero := by lib_ring
  rw [e1, e2] at c
  exact hP0 (ratO.le_antisymm _ _ c hP)

theorem dE_le (E M : Q) (hE : ratO.le ratR.zero E) (hE1 : ratO.le E ratR.one) :
    ratO.le (CSGapN.dE E M) (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) (ratR.add M ratR.one)) := by
  have h4 : ratO.le ratR.zero (ratR.add (ratR.add E E) (ratR.add E E)) :=
    TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ hE hE) (TMZ.nn_add ratR ratO _ _ hE hE)
  have s := ExpProdTail.mul_le_l ratR ratO _ h4 hE1
  have a := ratO.add_le_add _ _ _ _ (ratO.le_refl (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) M)) s
  have q : ratR.add (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) M)
      (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) ratR.one) =
      ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) (ratR.add M ratR.one) := by lib_ring
  rw [q] at a
  exact a

/-- **the smallness hypothesis of the gap step from an E-linear condition** -/
theorem gap_small (M E P : Q) (k m : Nat) (hM : ratO.le ratR.zero M) (hE : ratO.le ratR.zero E)
    (hE1 : ratO.le E ratR.one) (hP : ratO.le ratR.zero P) (hP0 : P ≠ ratR.zero)
    (hc : ratO.le (ratR.add
        (ratR.mul (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) (ratR.add M ratR.one))
          (ratR.add (CSErr.wErr ratR (ratR.add M (ratR.add ratR.one ratR.one)) k)
            (LinkIntegral.pwR ratR (ratR.add M (ratR.add ratR.one ratR.one)) m)))
        (ratR.mul (ratR.mul (ratR.add (ratR.add E E) (ratR.add E E)) (ratR.add M ratR.one))
          (ratR.add (CSErr.wErr ratR (ratR.add M (ratR.add ratR.one ratR.one)) k)
            (LinkIntegral.pwR ratR (ratR.add M (ratR.add ratR.one ratR.one)) m)))) P) :
    ¬ ratO.le P (ratR.mul (CSGapN.dE E M) (ratR.add (CSErr.wErr ratR (ratR.add M (ratR.add E E)) k)
        (LinkIntegral.pwR ratR (ratR.add M (ratR.add E E)) m))) := by
  have hB0 : ratO.le ratR.zero (ratR.add M (ratR.add E E)) := TMZ.nn_add ratR ratO _ _ hM (TMZ.nn_add ratR ratO _ _ hE hE)
  have hEE : ratO.le (ratR.add E E) (ratR.add ratR.one ratR.one) := ratO.add_le_add _ _ _ _ hE1 hE1
  have hB : ratO.le (ratR.add M (ratR.add E E)) (ratR.add M (ratR.add ratR.one ratR.one)) :=
    ratO.add_le_add _ _ _ _ (ratO.le_refl M) hEE
  have X := ratO.add_le_add _ _ _ _ (wErr_mono _ _ hB0 hB k) (pw_mono _ _ hB0 hB m)
  have X0 := TMZ.nn_add ratR ratO _ _ (CSErr.wErr_nn ratR ratO one_nn _ hB0 k) (GapIterR.pw_nn _ hB0 m)
  have d0 : ratO.le ratR.zero (CSGapN.dE E M) := by
    unfold CSGapN.dE
    have h4 : ratO.le ratR.zero (ratR.add (ratR.add E E) (ratR.add E E)) :=
      TMZ.nn_add ratR ratO _ _ (TMZ.nn_add ratR ratO _ _ hE hE) (TMZ.nn_add ratR ratO _ _ hE hE)
    exact TMZ.nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ h4 hM) (ratO.mul_nonneg _ _ h4 hE)
  have pr := mul_mono _ _ _ _ d0 (dE_le E M hE hE1) X0 X
  intro hle
  exact not_le_half P _ hP hP0 hc (ratO.le_trans _ _ _ hle pr)

end GapSmall

#print axioms GapSmall.mul_mono
#print axioms GapSmall.pw_mono
#print axioms GapSmall.wErr_mono
#print axioms GapSmall.not_le_half
#print axioms GapSmall.dE_le
#print axioms GapSmall.gap_small
