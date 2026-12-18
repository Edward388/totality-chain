/-
  lib/ChiStepJ.lean — T46 shared library: the j-step recurrence of SU(2)/GL2 characters chi_n(t, d).
    pq, pa        p_0 = 2, p_1 = t, p_(j+2) = t p_(j+1) − d p_j (pair recursion; pa_rec is rfl)
    chi_stepj     chi_(m+2j) = p_j chi_(m+j) − d^j chi_m        (all j, m)
    pa_two, pa_three   p_2 = t^2 − 2d, p_3 = t^3 − 3td
    sum_ji        Q_j(X) Σ_(k<n+2) chi_(jk+i) X^k = chi_i + (chi_(j+i) − p_j chi_i) X − (tail),  Q_j = 1 − p_j X + d^j X^2
    pa_ab, qj_split    t = a + b, d = a b  ⇒  p_j = a^j + b^j,  Q_j(X) = (1 − a^j X)(1 − b^j X)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ChiMod3

namespace LibChiStepJ
open DetChain YMChain LibORingGeo LibRing LibRSChiSq LibChiEvenOdd

section
variable {R : Type} (K : DetChain.CRing R)

def pq (t d : R) : Nat → R × R
  | 0 => (K.add K.one K.one, t)
  | j + 1 => ((pq t d j).2, K.add (K.mul t (pq t d j).2) (K.neg (K.mul d (pq t d j).1)))

/-- Adams power sums p_j = a^j + b^j in terms of t = a + b, d = a b. -/
def pa (t d : R) (j : Nat) : R := (pq K t d j).1

theorem pa_rec (t d : R) (j : Nat) : pa K t d (j + 2) = K.add (K.mul t (pa K t d (j + 1))) (K.neg (K.mul d (pa K t d j))) := rfl

theorem chi_stepj2 (t d : R) : ∀ j, And
    (∀ m, LibSU2Char.chi K t d (m + 2 * j)
      = K.add (K.mul (pa K t d j) (LibSU2Char.chi K t d (m + j))) (K.neg (K.mul (LibRing.pw K d j) (LibSU2Char.chi K t d m))))
    (∀ m, LibSU2Char.chi K t d (m + 2 * (j + 1))
      = K.add (K.mul (pa K t d (j + 1)) (LibSU2Char.chi K t d (m + (j + 1)))) (K.neg (K.mul (LibRing.pw K d (j + 1)) (LibSU2Char.chi K t d m))))
  | 0 => ⟨fun m => by
      show LibSU2Char.chi K t d m = K.add (K.mul (K.add K.one K.one) (LibSU2Char.chi K t d m)) (K.neg (K.mul K.one (LibSU2Char.chi K t d m)))
      lib_ring,
    fun m => by
      show LibSU2Char.chi K t d (m + 2) = K.add (K.mul t (LibSU2Char.chi K t d (m + 1))) (K.neg (K.mul (K.mul K.one d) (LibSU2Char.chi K t d m)))
      rw [LibSU2Char.chi_rec]; lib_ring⟩
  | j + 1 => by
    have ih := chi_stepj2 t d j
    refine ⟨ih.2, fun m => ?_⟩
    have e0 : m + 2 * (j + 1 + 1) = (m + 2 * j + 2) + 2 := by lib_nat
    have a1 := ih.2 (m + 1)
    have a0 := ih.1 (m + 2)
    have i1 : m + 1 + 2 * (j + 1) = m + 2 * j + 2 + 1 := by lib_nat
    have i1' : m + 1 + (j + 1) = m + (j + 1 + 1) := by lib_nat
    have i0 : m + 2 + 2 * j = m + 2 * j + 2 := by lib_nat
    have i0' : m + 2 + j = m + (j + 1 + 1) := by lib_nat
    rw [i1, i1'] at a1
    rw [i0, i0'] at a0
    rw [e0, LibSU2Char.chi_rec, a1, a0, pa_rec, LibSU2Char.chi_rec K t d m]
    show _ = K.add (K.mul (K.add (K.mul t (pa K t d (j + 1))) (K.neg (K.mul d (pa K t d j)))) (LibSU2Char.chi K t d (m + (j + 1 + 1))))
      (K.neg (K.mul (K.mul (K.mul (LibRing.pw K d j) d) d) (LibSU2Char.chi K t d m)))
    show K.add (K.mul t (K.add (K.mul (pa K t d (j + 1)) (LibSU2Char.chi K t d (m + (j + 1 + 1))))
        (K.neg (K.mul (K.mul (LibRing.pw K d j) d) (LibSU2Char.chi K t d (m + 1))))))
      (K.neg (K.mul d (K.add (K.mul (pa K t d j) (LibSU2Char.chi K t d (m + (j + 1 + 1))))
        (K.neg (K.mul (LibRing.pw K d j) (K.add (K.mul t (LibSU2Char.chi K t d (m + 1))) (K.neg (K.mul d (LibSU2Char.chi K t d m))))))))) = _
    generalize LibSU2Char.chi K t d (m + (j + 1 + 1)) = c; generalize LibSU2Char.chi K t d (m + 1) = c1
    generalize LibSU2Char.chi K t d m = c0; generalize LibRing.pw K d j = D
    lib_ring

/-- **The j-step recurrence.** -/
theorem chi_stepj (t d : R) (j m : Nat) : LibSU2Char.chi K t d (m + 2 * j)
    = K.add (K.mul (pa K t d j) (LibSU2Char.chi K t d (m + j))) (K.neg (K.mul (LibRing.pw K d j) (LibSU2Char.chi K t d m))) :=
  (chi_stepj2 K t d j).1 m

theorem pa_two (t d : R) : pa K t d 2 = K.add (K.mul t t) (K.neg (K.add d d)) := by
  show K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))) = _; lib_ring

theorem pa_three (t d : R) : pa K t d 3 = K.add (K.mul t (K.mul t t)) (K.neg (K.mul (K.add d (K.add d d)) t)) := by
  show K.add (K.mul t (K.add (K.mul t t) (K.neg (K.mul d (K.add K.one K.one))))) (K.neg (K.mul d t)) = _; lib_ring

/-- **Characters along residue classes mod j.** -/
theorem sum_ji (t d X : R) (j i n : Nat) :
    K.mul (Q2 K (pa K t d j) (LibRing.pw K d j) X) (sN K (ws K (fun k => LibSU2Char.chi K t d (j * k + i)) X) (n + 2))
      = K.add (K.add (K.add (LibSU2Char.chi K t d i)
            (K.mul (K.add (LibSU2Char.chi K t d (j + i)) (K.neg (K.mul (pa K t d j) (LibSU2Char.chi K t d i)))) X))
          (K.neg (K.mul (LibSU2Char.chi K t d (j * (n + 2) + i)) (LibRing.pw K X (n + 2)))))
        (K.mul (K.mul (LibRing.pw K d j) (LibSU2Char.chi K t d (j * (n + 1) + i))) (LibRing.pw K X (n + 3))) := by
  have hw : ∀ m, LibSU2Char.chi K t d (j * (m + 2) + i)
      = K.add (K.mul (pa K t d j) (LibSU2Char.chi K t d (j * (m + 1) + i))) (K.neg (K.mul (LibRing.pw K d j) (LibSU2Char.chi K t d (j * m + i)))) := by
    intro m
    have e1 : j * (m + 2) + i = (j * m + i) + 2 * j := by lib_nat
    have e2 : j * (m + 1) + i = (j * m + i) + j := by lib_nat
    rw [e1, e2]; exact chi_stepj K t d j (j * m + i)
  rw [rec2_sum K _ _ X (fun k => LibSU2Char.chi K t d (j * k + i)) hw n]
  have f0 : j * 0 + i = i := by lib_nat
  have f1 : j * 1 + i = j + i := by lib_nat
  show K.add (K.add (K.add (LibSU2Char.chi K t d (j * 0 + i))
      (K.mul (K.add (LibSU2Char.chi K t d (j * 1 + i)) (K.neg (K.mul (pa K t d j) (LibSU2Char.chi K t d (j * 0 + i))))) X)) _) _ = _
  rw [f0, f1]

theorem pa_ab2 (a b : R) : ∀ j, And (pa K (K.add a b) (K.mul a b) j = K.add (LibRing.pw K a j) (LibRing.pw K b j))
    (pa K (K.add a b) (K.mul a b) (j + 1) = K.add (LibRing.pw K a (j + 1)) (LibRing.pw K b (j + 1)))
  | 0 => ⟨by show K.add K.one K.one = K.add K.one K.one; rfl,
          by show K.add a b = K.add (K.mul K.one a) (K.mul K.one b); lib_ring⟩
  | j + 1 => by
    have ih := pa_ab2 a b j
    refine ⟨ih.2, ?_⟩
    rw [pa_rec, ih.1, ih.2]
    show _ = K.add (K.mul (K.mul (LibRing.pw K a j) a) a) (K.mul (K.mul (LibRing.pw K b j) b) b)
    show K.add (K.mul (K.add a b) (K.add (K.mul (LibRing.pw K a j) a) (K.mul (LibRing.pw K b j) b)))
      (K.neg (K.mul (K.mul a b) (K.add (LibRing.pw K a j) (LibRing.pw K b j)))) = _
    lib_ring

theorem pa_ab (a b : R) (j : Nat) : pa K (K.add a b) (K.mul a b) j = K.add (LibRing.pw K a j) (LibRing.pw K b j) :=
  (pa_ab2 K a b j).1

theorem qj_split (a b X : R) (j : Nat) :
    Q2 K (pa K (K.add a b) (K.mul a b) j) (LibRing.pw K (K.mul a b) j) X
      = K.mul (K.add K.one (K.neg (K.mul (LibRing.pw K a j) X))) (K.add K.one (K.neg (K.mul (LibRing.pw K b j) X))) := by
  rw [pa_ab, LibORingRecGeo.pw_mul]; unfold Q2; lib_ring
end

end LibChiStepJ

#print axioms LibChiStepJ.pa_rec
#print axioms LibChiStepJ.chi_stepj2
#print axioms LibChiStepJ.chi_stepj
#print axioms LibChiStepJ.pa_two
#print axioms LibChiStepJ.pa_three
#print axioms LibChiStepJ.sum_ji
#print axioms LibChiStepJ.pa_ab2
#print axioms LibChiStepJ.pa_ab
#print axioms LibChiStepJ.qj_split
