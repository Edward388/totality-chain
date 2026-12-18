/-
  ym/Cover16T8 — T45, G5: every β ∈ [0, 16] and every truncation Kk' = 60 + m: the 4D Migdal flow (L = 10) from the
  Wilson weight enters Cone(2⁻⁸) and stays there forever, uniformly in m (final check q = 8).
    t ≤ 4        Cover08T8.cover08T8  (m' = 20 + m)
    4 ≤ t ≤ 8    TMCoverPC8.cover_mid (degree-36 Taylor models, base Kk = 60, tail 2⁻¹⁷⁰, S = 2¹¹⁰⁰)
  Lean 4 core only, no axioms.
-/
import ym.Cover08T8
import ym.TMCoverPC8
import ym.TruncCert60


set_option exponentiation.threshold 4096
set_option maxRecDepth 100000

namespace Cover16T8

open YMChain SU2Char MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **Every β ∈ [0, 16], uniformly in the truncation 60 + m.** -/
theorem cover16T8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 8)) (m : Nat) :
    ∃ k, ∀ j, ConeBound.Bd K O (pwR K h 8) 0
      (K.one :: MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t (60 + m) 11).tail (k + j)) := by
  have em : 40 + (20 + m) = 60 + m := by lib_nat
  cases O.le_total t (cN K 4) with
  | inl hle =>
    have := Cover08T8.cover08T8 K O F h1 h10 h hh h0 t ht0 hle (20 + m)
    rw [em] at this; exact this
  | inr hge =>
    have tl := fun n => TruncCert60.tail_hyp K O F h1 h10 h hh h0 t ht0 ht m n
    exact TMCoverPC8.cover_mid K O F h1 h10 h hh h0 t
      (CoverBridge2.ge_c K O h1 (2 ^ 1100) 4 t hge) (CoverBridge2.le_c K O h1 (2 ^ 1100) 8 t ht)
      (pwR K h 170) (Cover08T8.pad_eq K h hh 930 170) (60 + m) (fun n => (tl n).1) (fun n => (tl n).2)

end Cover16T8

#print axioms Cover16T8.cover16T8
