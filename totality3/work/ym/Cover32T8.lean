/-
  ym/Cover32T8 — T45, G25: every β ∈ [0, 32] and every truncation Kk' = 160 + m: the 4D Migdal flow (L = 10) from the
  Wilson weight enters Cone(2⁻⁸) and stays there forever, uniformly in m (final check q = 8).
    t ≤ 8        Cover16T8.cover16T8  (m' = 100 + m)
    8 ≤ t ≤ 16   TMCoverPD8.cover_mid (degree-36 Taylor models, base Kk = 160, tail 2⁻⁵⁰⁰, S = 2¹⁸⁰⁰)
  Lean 4 core only, no axioms. (Built on Kamiak: TMCoverPD8 depends on the generated TSE* certificates.)
-/
import ym.Cover16T8
import ym.TMCoverPD8
import ym.TruncCert160

set_option exponentiation.threshold 4096
set_option maxRecDepth 100000

namespace Cover32T8

open YMChain SU2Char MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **Every β ∈ [0, 32], uniformly in the truncation 160 + m.** -/
theorem cover32T8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 16)) (m : Nat) :
    ∃ k, ∀ j, ConeBound.Bd K O (pwR K h 8) 0
      (K.one :: MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t (160 + m) 11).tail (k + j)) := by
  have em : 60 + (100 + m) = 160 + m := by lib_nat
  cases O.le_total t (cN K 8) with
  | inl hle =>
    have := Cover16T8.cover16T8 K O F h1 h10 h hh h0 t ht0 hle (100 + m)
    rw [em] at this; exact this
  | inr hge =>
    have tl := fun n => TruncCert160.tail_hyp K O F h1 h10 h hh h0 t ht0 ht m n
    exact TMCoverPD8.cover_mid K O F h1 h10 h hh h0 t
      (CoverBridge2.ge_c K O h1 (2 ^ 1800) 8 t hge) (CoverBridge2.le_c K O h1 (2 ^ 1800) 16 t ht)
      (pwR K h 500) (Cover08T8.pad_eq K h hh 1300 500) (160 + m) (fun n => (tl n).1) (fun n => (tl n).2)

end Cover32T8

#print axioms Cover32T8.cover32T8
