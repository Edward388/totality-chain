/-
  lib/ChiPell.lean — T46 shared library: exact identities between SU(2)/GL2 characters chi_n(t, d) and the Adams sums
  p_n (lib/ChiStepJ.pa: p_n = a^n + b^n for t = a + b, d = a b).
    cassini       chi_(n+1)^2 − chi_(n+2) chi_n = d^(n+1)   (chi form of lib/HeckeCassini.cassini_u)
    pa_chi        p_(n+2) = chi_(n+2) − d chi_n,  pa_one: p_1 = chi_1
    two_chi       2 chi_(n+1) = t chi_n + p_(n+1)
    pell          p_(n+1)^2 − (t^2 − 4d) chi_n^2 = 4 d^(n+1)
    pell_le, pell_ge   in an ordered ring: t^2 ≤ 4d ⇒ p_(n+1)^2 ≤ 4 d^(n+1);  t^2 ≥ 4d ⇒ p_(n+1)^2 ≥ 4 d^(n+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SatoTateExp

namespace LibChiPell
open DetChain YMChain LibORingBnd LibORingGeo LibRing LibChiStepJ

section
variable {R : Type} (K : DetChain.CRing R)

/-- **Cassini identity.** -/
theorem cassini (t d : R) : ∀ n, K.add (K.mul (LibSU2Char.chi K t d (n + 1)) (LibSU2Char.chi K t d (n + 1)))
    (K.neg (K.mul (LibSU2Char.chi K t d (n + 2)) (LibSU2Char.chi K t d n))) = LibRing.pw K d (n + 1)
  | 0 => by
    show K.add (K.mul (LibSU2Char.chi K t d 1) (LibSU2Char.chi K t d 1)) (K.neg (K.mul (LibSU2Char.chi K t d 2) K.one)) = K.mul K.one d
    rw [LibChiEvenOdd.chi2', LibChiEvenOdd.chi1]; lib_ring
  | n + 1 => by
    have ih := cassini t d n
    show K.add (K.mul (LibSU2Char.chi K t d (n + 2)) (LibSU2Char.chi K t d (n + 2)))
      (K.neg (K.mul (LibSU2Char.chi K t d (n + 1 + 2)) (LibSU2Char.chi K t d (n + 1)))) = K.mul (LibRing.pw K d (n + 1)) d
    rw [← ih, LibSU2Char.chi_rec K t d (n + 1)]
    show K.add (K.mul (LibSU2Char.chi K t d (n + 2)) (LibSU2Char.chi K t d (n + 2)))
      (K.neg (K.mul (K.add (K.mul t (LibSU2Char.chi K t d (n + 2))) (K.neg (K.mul d (LibSU2Char.chi K t d (n + 1))))) (LibSU2Char.chi K t d (n + 1))))
      = K.mul (K.add (K.mul (LibSU2Char.chi K t d (n + 1)) (LibSU2Char.chi K t d (n + 1))) (K.neg (K.mul (LibSU2Char.chi K t d (n + 2)) (LibSU2Char.chi K t d n)))) d
    rw [LibSU2Char.chi_rec K t d n]
    generalize LibSU2Char.chi K t d (n + 1) = a; generalize LibSU2Char.chi K t d n = b
    lib_ring

theorem pa_one (t d : R) : pa K t d 1 = LibSU2Char.chi K t d 1 := by
  show t = LibSU2Char.chi K t d 1; rw [LibChiEvenOdd.chi1]

theorem pa_chi2 (t d : R) : ∀ n, And (pa K t d (n + 2) = K.add (LibSU2Char.chi K t d (n + 2)) (K.neg (K.mul d (LibSU2Char.chi K t d n))))
    (pa K t d (n + 3) = K.add (LibSU2Char.chi K t d (n + 3)) (K.neg (K.mul d (LibSU2Char.chi K t d (n + 1)))))
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [pa_two]; show _ = K.add (LibSU2Char.chi K t d 2) (K.neg (K.mul d K.one)); rw [LibChiEvenOdd.chi2']; lib_ring
    · rw [pa_three]; show _ = K.add (LibSU2Char.chi K t d 3) (K.neg (K.mul d (LibSU2Char.chi K t d 1)))
      rw [LibChiEvenOdd.chi3', LibChiEvenOdd.chi1]; lib_ring
  | n + 1 => by
    have ih := pa_chi2 t d n
    refine ⟨ih.2, ?_⟩
    show pa K t d (n + 2 + 2) = _
    rw [pa_rec, show n + 2 + 1 = n + 3 from rfl, ih.2, ih.1]
    show _ = K.add (LibSU2Char.chi K t d (n + 2 + 2)) (K.neg (K.mul d (LibSU2Char.chi K t d (n + 2))))
    rw [LibSU2Char.chi_rec K t d (n + 2), show n + 2 + 1 = (n + 1) + 2 from rfl, LibSU2Char.chi_rec K t d (n + 1),
      LibSU2Char.chi_rec K t d n]
    show K.add (K.mul t (K.add (K.add (K.mul t (K.add (K.mul t (LibSU2Char.chi K t d (n + 1))) (K.neg (K.mul d (LibSU2Char.chi K t d n)))))
        (K.neg (K.mul d (LibSU2Char.chi K t d (n + 1))))) (K.neg (K.mul d (LibSU2Char.chi K t d (n + 1))))))
      (K.neg (K.mul d (K.add (K.add (K.mul t (LibSU2Char.chi K t d (n + 1))) (K.neg (K.mul d (LibSU2Char.chi K t d n)))) (K.neg (K.mul d (LibSU2Char.chi K t d n)))))) = _
    generalize LibSU2Char.chi K t d (n + 1) = a; generalize LibSU2Char.chi K t d n = b
    lib_ring

/-- **p_(n+2) = chi_(n+2) − d chi_n.** -/
theorem pa_chi (t d : R) (n : Nat) : pa K t d (n + 2) = K.add (LibSU2Char.chi K t d (n + 2)) (K.neg (K.mul d (LibSU2Char.chi K t d n))) :=
  (pa_chi2 K t d n).1

/-- **2 chi_(n+1) = t chi_n + p_(n+1).** -/
theorem two_chi (t d : R) : ∀ n, K.add (LibSU2Char.chi K t d (n + 1)) (LibSU2Char.chi K t d (n + 1)) = K.add (K.mul t (LibSU2Char.chi K t d n)) (pa K t d (n + 1))
  | 0 => by
    rw [pa_one]; show K.add (LibSU2Char.chi K t d 1) (LibSU2Char.chi K t d 1) = K.add (K.mul t K.one) (LibSU2Char.chi K t d 1)
    rw [LibChiEvenOdd.chi1]; lib_ring
  | n + 1 => by
    rw [pa_chi]
    show K.add (LibSU2Char.chi K t d (n + 2)) (LibSU2Char.chi K t d (n + 2)) = K.add (K.mul t (LibSU2Char.chi K t d (n + 1)))
      (K.add (LibSU2Char.chi K t d (n + 2)) (K.neg (K.mul d (LibSU2Char.chi K t d n))))
    rw [LibSU2Char.chi_rec]
    generalize LibSU2Char.chi K t d (n + 1) = a; generalize LibSU2Char.chi K t d n = b
    lib_ring

/-- t^2 − 4d. -/
def disc (t d : R) : R := K.add (K.mul t t) (K.neg (K.add (K.add d d) (K.add d d)))

/-- **Pell identity.** -/
theorem pell (t d : R) (n : Nat) :
    K.add (K.mul (pa K t d (n + 1)) (pa K t d (n + 1))) (K.neg (K.mul (disc K t d) (K.mul (LibSU2Char.chi K t d n) (LibSU2Char.chi K t d n))))
      = K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (LibRing.pw K d (n + 1)) := by
  have h2 := two_chi K t d n
  have hc := cassini K t d n
  rw [← hc]
  have hp : pa K t d (n + 1) = K.add (K.add (LibSU2Char.chi K t d (n + 1)) (LibSU2Char.chi K t d (n + 1))) (K.neg (K.mul t (LibSU2Char.chi K t d n))) := by
    rw [h2]; lib_ring
  rw [hp]
  show _ = K.mul _ (K.add (K.mul (LibSU2Char.chi K t d (n + 1)) (LibSU2Char.chi K t d (n + 1)))
    (K.neg (K.mul (LibSU2Char.chi K t d (n + 2)) (LibSU2Char.chi K t d n))))
  rw [LibSU2Char.chi_rec]
  unfold disc
  generalize LibSU2Char.chi K t d (n + 1) = a; generalize LibSU2Char.chi K t d n = b
  lib_ring
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sq_nn (a : R) : O.le K.zero (K.mul a a) := by
  cases O.le_total K.zero a with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have hn : O.le K.zero (K.neg a) := le_congr K O (by lib_ring) rfl (le_neg K O h)
    have := O.mul_nonneg _ _ hn hn
    exact le_congr K O rfl (by lib_ring) this

theorem pell_le (t d : R) (h : O.le (K.mul t t) (K.add (K.add d d) (K.add d d))) (n : Nat) :
    O.le (K.mul (pa K t d (n + 1)) (pa K t d (n + 1))) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (LibRing.pw K d (n + 1))) := by
  have hd : O.le (disc K t d) K.zero :=
    le_congr K O rfl (by lib_ring) (O.add_le_add _ _ _ _ h (O.le_refl (K.neg (K.add (K.add d d) (K.add d d)))))
  have hs : O.le K.zero (K.mul (LibSU2Char.chi K t d n) (LibSU2Char.chi K t d n)) := sq_nn K O _
  have hm : O.le (K.mul (disc K t d) (K.mul (LibSU2Char.chi K t d n) (LibSU2Char.chi K t d n))) K.zero := by
    have := O.mul_le_mul_right _ _ _ hd hs
    exact le_congr K O rfl (by lib_ring) this
  have e := pell K t d n
  have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (LibRing.pw K d (n + 1)))) hm
  exact le_congr K O (by rw [← e]; lib_ring) (by lib_ring) this

theorem pell_ge (t d : R) (h : O.le (K.add (K.add d d) (K.add d d)) (K.mul t t)) (n : Nat) :
    O.le (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (LibRing.pw K d (n + 1))) (K.mul (pa K t d (n + 1)) (pa K t d (n + 1))) := by
  have hd : O.le K.zero (disc K t d) :=
    le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h (O.le_refl (K.neg (K.add (K.add d d) (K.add d d)))))
  have hs : O.le K.zero (K.mul (LibSU2Char.chi K t d n) (LibSU2Char.chi K t d n)) := sq_nn K O _
  have hm : O.le K.zero (K.mul (disc K t d) (K.mul (LibSU2Char.chi K t d n) (LibSU2Char.chi K t d n))) := O.mul_nonneg _ _ hd hs
  have e := pell K t d n
  have := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (LibRing.pw K d (n + 1)))) hm
  exact le_congr K O (by lib_ring) (by rw [← e]; lib_ring) this
end

end LibChiPell

#print axioms LibChiPell.cassini
#print axioms LibChiPell.pa_one
#print axioms LibChiPell.pa_chi2
#print axioms LibChiPell.pa_chi
#print axioms LibChiPell.two_chi
#print axioms LibChiPell.pell
#print axioms LibChiPell.sq_nn
#print axioms LibChiPell.pell_le
#print axioms LibChiPell.pell_ge
