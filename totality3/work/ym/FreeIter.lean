/-
  ym/FreeIter — T45, CL3, first piece: the free energy per site along the doubled boxes.
    P       the power 16^i of a sequence;  up the same for a number
    iter_up    Z(2^i L) ≤ Z(L)^(16^i) on every box and at every coupling
    iter_low   **Z(L)^(16^i) ≤ 1.0006^(16^i) Z(2^i L) for all i, on a box in the closed state**
    iter_all   both, for all boxes from 2^(j + 7) on, if the box of side 2^(j + 2) has loss at most 1.017
    iter_small both for all β below a positive number, with no further hypothesis
  In logarithms and per site: the free energy of the box 2^i L lies within log(1.0006)/L^4 of that of the box L, for all i at once, so
  the values along the doubled boxes form a Cauchy sequence with an explicit rate.  The logarithm is not formed here: the
  statements are the inequalities between powers, in the limit of the truncation.  Lean 4 core only, no axioms.
-/
import ym.FreeVol

namespace FreeIter

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open YMChain (Pos)
open TwistBox (St)
open LossSplit (fb)
open LossFall (Ls)
open FreeVol (nb0 vol_up vol_low)

def q2 (x : Q) : Q := ratR.mul x x
/-- the power sixteen -/
def s4 (x : Q) : Q := q2 (q2 (q2 (q2 x)))
/-- the power 16^i -/
def up : Nat → Q → Q
  | 0, c => c
  | i + 1, c => s4 (up i c)

def S4 (a : Sq) : Sq := sq (sq (sq (sq a)))
def P : Nat → Sq → Sq
  | 0, a => a
  | i + 1, a => S4 (P i a)

theorem q2_mul (x y : Q) : q2 (ratR.mul x y) = ratR.mul (q2 x) (q2 y) := by
  unfold q2
  lib_ring

theorem s4_mul (x y : Q) : s4 (ratR.mul x y) = ratR.mul (s4 x) (s4 y) := by
  unfold s4
  rw [q2_mul, q2_mul, q2_mul, q2_mul]

theorem mr (c d x : Q) (h : ratO.le c d) (hx : ratO.le ratR.zero x) : ratO.le (ratR.mul c x) (ratR.mul d x) := by
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ h) hx) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

theorem q2_nn (a : Q) (ha : ratO.le ratR.zero a) : ratO.le ratR.zero (q2 a) := ratO.mul_nonneg _ _ ha ha

theorem q2_le (a b : Q) (ha : ratO.le ratR.zero a) (h : ratO.le a b) : ratO.le (q2 a) (q2 b) :=
  ratO.le_trans _ _ _ (mr a b a h ha) (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm b a)) (mr a b b h (ratO.le_trans _ _ _ ha h)))

theorem s4_nn (a : Q) (ha : ratO.le ratR.zero a) : ratO.le ratR.zero (s4 a) := q2_nn _ (q2_nn _ (q2_nn _ (q2_nn _ ha)))

theorem s4_le (a b : Q) (ha : ratO.le ratR.zero a) (h : ratO.le a b) : ratO.le (s4 a) (s4 b) :=
  q2_le _ _ (q2_nn _ (q2_nn _ (q2_nn _ ha))) (q2_le _ _ (q2_nn _ (q2_nn _ ha)) (q2_le _ _ (q2_nn _ ha) (q2_le _ _ ha h)))

theorem S4_nb (a : Sq) (h : Nb a) : Nb (S4 a) := nb_sq _ (nb_sq _ (nb_sq _ (nb_sq _ h)))

theorem S4_le (a b : Sq) (ha : Nb a) (hb : Nb b) (h : Le a b) : Le (S4 a) (S4 b) :=
  sq_le _ _ (nb_sq _ (nb_sq _ (nb_sq _ ha))) (nb_sq _ (nb_sq _ (nb_sq _ hb)))
    (sq_le _ _ (nb_sq _ (nb_sq _ ha)) (nb_sq _ (nb_sq _ hb)) (sq_le _ _ (nb_sq _ ha) (nb_sq _ hb) (sq_le _ _ ha hb h)))

theorem S4_cm (c : Q) (a : Sq) (m : Nat) : S4 (cm c a) m = cm (s4 c) (S4 a) m := s4_mul c (a m)

theorem P_nb (a : Sq) (h : Nb a) : ∀ i, Nb (P i a)
  | 0 => h
  | i + 1 => S4_nb _ (P_nb a h i)

/-- the constant after i doublings -/
def kk : Nat → Q
  | 0 => ratR.one
  | i + 1 => ratR.mul (s4 (kk i)) (l 10076)

theorem p76 : ratO.le ratR.zero (l 10076) := le_dec .z (.l 10076) (by decide +kernel)
theorem p06 : ratO.le ratR.zero (l 10006) := le_dec .z (.l 10006) (by decide +kernel)

theorem kk_nn : ∀ i, ratO.le ratR.zero (kk i)
  | 0 => one_nn
  | i + 1 => ratO.mul_nonneg _ _ (s4_nn _ (kk_nn i)) p76

/-- 1.0076 · 1.0006 is at most 1.0006^16 -/
theorem base : ratO.le (ratR.mul (l 10076) (l 10006)) (s4 (l 10006)) :=
  le_dec (.mul (.l 10076) (.l 10006))
    (.mul (.mul (.mul (.mul (.l 10006) (.l 10006)) (.mul (.l 10006) (.l 10006))) (.mul (.mul (.l 10006) (.l 10006)) (.mul (.l 10006) (.l 10006))))
      (.mul (.mul (.mul (.l 10006) (.l 10006)) (.mul (.l 10006) (.l 10006))) (.mul (.mul (.l 10006) (.l 10006)) (.mul (.l 10006) (.l 10006)))))
    (by decide +kernel)

theorem kk_up : ∀ i, ratO.le (ratR.mul (kk i) (l 10006)) (up i (l 10006))
  | 0 => R2aAbs.leq ratR ratO _ _ (ratR.one_mul _)
  | i + 1 => by
    have a := mr _ _ (s4 (kk i)) base (s4_nn _ (kk_nn i))
    have b := s4_le _ _ (ratO.mul_nonneg _ _ (kk_nn i) p06) (kk_up i)
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (ratO.le_trans _ _ _ a (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) b))
    · show ratR.mul (ratR.mul (s4 (kk i)) (l 10076)) (l 10006) = ratR.mul (ratR.mul (l 10076) (l 10006)) (s4 (kk i))
      generalize s4 (kk i) = x
      generalize l 10076 = y
      generalize l 10006 = z
      lib_ring
    · rw [s4_mul]
      exact ratR.mul_comm _ _

/-- **the constant is at most 1.0006^(16^i)** -/
theorem kk_le (i : Nat) : ratO.le (kk i) (up i (l 10006)) := by
  have h : ratO.le ratR.one (l 10006) := le_dec .o (.l 10006) (by decide +kernel)
  have q := mr _ _ (kk i) h (kk_nn i)
  exact ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm) (ratO.le_trans _ _ _ q
    (ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (kk_up i)))

section
variable (g : Q) (hg : ratO.le ratR.zero g) (n : Nat)
include hg

/-- **from above, at every coupling** -/
theorem iter_up : ∀ i, Le (PF (fb (dn n i)) F0 (b2 g)) (P i (PF (fb n) F0 (b2 g)))
  | 0 => le_of _ _ (fun _ => ratO.le_refl _)
  | i + 1 => le_tran _ _ _ (vol_up g hg (dn n i)) (S4_le _ _ (nb0 g hg _) (P_nb _ (nb0 g hg n) i) (iter_up i))

theorem iter_kk (h : Start g (n, n, n, n)) : ∀ i, Le (P i (PF (fb n) F0 (b2 g))) (cm (kk i) (PF (fb (dn n i)) F0 (b2 g)))
  | 0 => le_of _ _ (fun _ => R2aAbs.leq ratR ratO _ _ (ratR.one_mul _).symm)
  | i + 1 => by
    have s := all_box g hg _ h i
    rw [it_eq] at s
    have a := S4_le _ _ (P_nb _ (nb0 g hg n) i) (nb_cm _ (kk_nn i) _ (nb0 g hg _)) (iter_kk h i)
    have b := cm_le (s4 (kk i)) (s4_nn _ (kk_nn i)) _ _ (vol_low g hg _ s)
    exact le_tran _ _ _ a (le_cg _ _ _ _ (fun m => (S4_cm (kk i) _ m).symm) (fun m => cm_cm _ _ _ m) b)

/-- **from below, for all doublings at once** -/
theorem iter_low (h : Start g (n, n, n, n)) (i : Nat) : Le (P i (PF (fb n) F0 (b2 g))) (cm (up i (l 10006)) (PF (fb (dn n i)) F0 (b2 g))) :=
  le_tran _ _ _ (iter_kk g hg n h i) (cm_mono _ _ (kk_le i) _ (nb0 g hg _))

/-- **all boxes from a closed one on** -/
theorem iter_all (j : Nat) (h : Ls g j (l 10170)) (e : Nat) : ∃ r, sd r = 2 ^ (j + 2 + 5 + e) ∧ ∀ i,
    Le (PF (fb (dn r i)) F0 (b2 g)) (P i (PF (fb r) F0 (b2 g))) ∧ Le (P i (PF (fb r) F0 (b2 g))) (cm (up i (l 10006)) (PF (fb (dn r i)) F0 (b2 g))) := by
  obtain ⟨n0, e0, o⟩ := BandReach.one_of_ls g j h
  have s := all_box g hg _ (FallIff.one_sym g hg n0 o) e
  rw [it_eq] at s
  exact ⟨_, sd_pow (dn n0 5) (j + 2 + 5) (sd_pow n0 (j + 2) e0 5) e, fun i => ⟨iter_up g hg _ i, iter_low g hg _ s i⟩⟩

end

/-- **small β: no further hypothesis** -/
theorem iter_small : ∃ G0, Pos ratR ratO G0 ∧ ∃ j, ∀ g, ratO.le ratR.zero g → ratO.le (b2 g) G0 → ∀ e, ∃ r, sd r = 2 ^ (j + 2 + 5 + e) ∧ ∀ i,
    Le (PF (fb (dn r i)) F0 (b2 g)) (P i (PF (fb r) F0 (b2 g))) ∧ Le (P i (PF (fb r) F0 (b2 g))) (cm (up i (l 10006)) (PF (fb (dn r i)) F0 (b2 g))) := by
  obtain ⟨G0, p0, j, h⟩ := RateLoc.one_small'
  exact ⟨G0, p0, j, fun g hg hl => iter_all g hg j (h g hg hl)⟩

end FreeIter

#print axioms FreeIter.base
#print axioms FreeIter.kk_le
#print axioms FreeIter.iter_up
#print axioms FreeIter.iter_kk
#print axioms FreeIter.iter_low
#print axioms FreeIter.iter_all
#print axioms FreeIter.iter_small
