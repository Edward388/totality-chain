/-
  ns/ModeBesselZ.lean — T37 goal NS-CN1c-9e4i (Bessel at one integer mode): for an integer wave vector k ≠ 0, an
  integer auxiliary vector a with k × a ≠ 0, and a rational 3-vector u ⟂ k,
      |u|² <= (u · e1)² + (u · e2)²,   e1 = k × a,  e2 = k × e1   (the cross basis of ns/CrossBasis).
  The hypotheses |k|² >= 1, |e1|² >= 1 of ns/ModeBessel come from integrality: a nonzero sum of integer squares is
  a positive integer.
    sq_sum_nat     x² + y² + z² is a natural number
    int_ge1        a nonzero natural-number integer s has s >= 1 in Q
    qI_dot         qI (k · e) = Σ qI(k_i) qI(e_i)
    mode_bessel_z  the statement
  Lean 4 core plus ns/ModeBessel, ns/CrossBasis, lib/IntOrder, lib/RatField. Proofs by hand.
-/
import ns.ModeBessel
import ns.CrossBasis
import lib.IntOrder
import lib.RatField

namespace ModeBesselZ
open LibRat LibRing CrossBasis GalerkinQ

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem sq_sum_nat (k : K3) : ∃ n, dot3 k k = Int.ofNat n := by
  obtain ⟨a, ha⟩ := LibIntOrder.sq_nonneg' k.1
  obtain ⟨b, hb⟩ := LibIntOrder.sq_nonneg' k.2.1
  obtain ⟨c, hc⟩ := LibIntOrder.sq_nonneg' k.2.2
  refine ⟨a + b + c, ?_⟩
  show k.1 * k.1 + k.2.1 * k.2.1 + k.2.2 * k.2.2 = Int.ofNat (a + b + c)
  have ha' : k.1 * k.1 = Int.ofNat a := ha
  have hb' : k.2.1 * k.2.1 = Int.ofNat b := hb
  have hc' : k.2.2 * k.2.2 = Int.ofNat c := hc
  rw [ha', hb', hc']
  all_goals rfl

theorem int_ge1 (s : Int) (hs : ∃ n, s = Int.ofNat n) (hz : s ≠ 0) : ratPos.nn (A (qI s) (N ratR.one)) := by
  obtain ⟨n, hn⟩ := hs
  cases n with
  | zero => exact absurd hn hz
  | succ j =>
    have e1 : s = Int.ofNat j + 1 := hn
    rw [e1, ← qI_add]
    have e2 : qI 1 = ratR.one := rfl
    have e3 : A (addQ (qI (Int.ofNat j)) (qI 1)) (N ratR.one) = qI (Int.ofNat j) := by
      show A (A (qI (Int.ofNat j)) (qI 1)) (N ratR.one) = qI (Int.ofNat j)
      rw [e2]
      lib_ring
    rw [e3]
    exact nn_normQ _ ⟨j, rfl⟩

theorem qI_dot (k e : K3) :
    qI (dot3 k e) = A (A (M (qI k.1) (qI e.1)) (M (qI k.2.1) (qI e.2.1))) (M (qI k.2.2) (qI e.2.2)) := by
  show qI (k.1 * e.1 + k.2.1 * e.2.1 + k.2.2 * e.2.2) = _
  rw [← qI_add, ← qI_add, ← qI_mul, ← qI_mul, ← qI_mul]
  all_goals rfl

/-- **Bessel at one integer mode.** -/
theorem mode_bessel_z (k a : K3) (u1 u2 u3 : Q) (hk : dot3 k k ≠ 0) (he : dot3 (crossI k a) (crossI k a) ≠ 0)
    (hu : A (A (M u1 (qI k.1)) (M u2 (qI k.2.1))) (M u3 (qI k.2.2)) = ratR.zero) :
    ratPos.nn (A (A (M (A (A (M u1 (qI (crossI k a).1)) (M u2 (qI (crossI k a).2.1))) (M u3 (qI (crossI k a).2.2)))
                         (A (A (M u1 (qI (crossI k a).1)) (M u2 (qI (crossI k a).2.1))) (M u3 (qI (crossI k a).2.2))))
                      (M (A (A (M u1 (A (M (qI k.2.1) (qI (crossI k a).2.2)) (N (M (qI k.2.2) (qI (crossI k a).2.1)))))
                                (M u2 (A (M (qI k.2.2) (qI (crossI k a).1)) (N (M (qI k.1) (qI (crossI k a).2.2))))))
                                (M u3 (A (M (qI k.1) (qI (crossI k a).2.1)) (N (M (qI k.2.1) (qI (crossI k a).1))))))
                         (A (A (M u1 (A (M (qI k.2.1) (qI (crossI k a).2.2)) (N (M (qI k.2.2) (qI (crossI k a).2.1)))))
                                (M u2 (A (M (qI k.2.2) (qI (crossI k a).1)) (N (M (qI k.1) (qI (crossI k a).2.2))))))
                                (M u3 (A (M (qI k.1) (qI (crossI k a).2.1)) (N (M (qI k.2.1) (qI (crossI k a).1))))))))
             (N (A (A (M u1 u1) (M u2 u2)) (M u3 u3)))) := by
  have hK := int_ge1 _ (sq_sum_nat k) hk
  have hE := int_ge1 _ (sq_sum_nat (crossI k a)) he
  rw [qI_dot] at hK hE
  have hke : A (A (M (qI k.1) (qI (crossI k a).1)) (M (qI k.2.1) (qI (crossI k a).2.1)))
      (M (qI k.2.2) (qI (crossI k a).2.2)) = ratR.zero := by
    rw [← qI_dot k (crossI k a), dot_cross]
    all_goals rfl
  exact ModeBessel.mode_bessel (qI k.1) (qI k.2.1) (qI k.2.2) (qI (crossI k a).1) (qI (crossI k a).2.1)
    (qI (crossI k a).2.2) u1 u2 u3 hu hke hK hE

end ModeBesselZ

#print axioms ModeBesselZ.sq_sum_nat
#print axioms ModeBesselZ.int_ge1
#print axioms ModeBesselZ.qI_dot
#print axioms ModeBesselZ.mode_bessel_z
