/-
  ym/Cover04 — T45, B1q: every β ∈ [0, 4] (t = β/2 ∈ [0, 2]). CertCover29.cover01 (interval certificates, t ≤ 1/2)
  and TMCoverAll.cover_mid (Taylor-model certificates, 1/2 ≤ t ≤ 2), both at truncation Kk = 29, joined by CoverBridge.
  Lean 4 core only, no axioms.
-/
import ym.CertCover29
import ym.TMCoverAll
import ym.CoverBridge

namespace Cover04

open YMChain SU2Char CertCover MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **Every β ∈ [0, 4]: the truncated 4D Migdal flow (Kk = 29, L = 10) from the Wilson weight enters Cone(1/16)
  and stays there forever.** -/
theorem cover04 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 2)) :
    ∃ k, ∀ j, ConeBound.Bd K O (pwR K h 4) 0
      (K.one :: MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t 29 11).tail (k + j)) := by
  cases O.le_total t (rat K O F 1 2) with
  | inl hle =>
    obtain ⟨k, _, hk⟩ := CertCover29.cover01 K O F h1 h10 h hh h0 t ht0 hle
    exact ⟨k, hk⟩
  | inr hge =>
    exact TMCoverAll.cover_mid K O F h1 h10 h hh h0 t
      (CoverBridge.half_le K O F h1 h10 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698688 t hge)
      (CoverBridge.le_two K O h1 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 t ht)

end Cover04

#print axioms Cover04.cover04
