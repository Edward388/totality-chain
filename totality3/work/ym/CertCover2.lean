/-
  ym/CertCover2 — T45, middle range: every β ∈ [0, 1] (t = β/2 ∈ [0, 1/2]).
  32 interval certificates (CertJ, adaptive dyadic cover work/cert/cover_38_12.txt) cover t ∈ [3/8, 1/2]; with
  CertCover.cover (t ∈ [0, 3/8]) every t ∈ [0, 1/2] is covered: the truncated 4D Migdal flow (Kk = 30, L = 10) from the
  Wilson weight enters Cone(1/16) within 8 steps and stays there forever. Beyond t ≈ 1/2 the required widths shrink to
  ~2⁻¹⁶ at t ≈ 0.7 (thousands of intervals): plain intervals stop being practical there.
  Lean 4 core only, no axioms.
-/
import ym.CertJ
import ym.CertCover

namespace CertCover2

open YMChain LinkIntegral SU2Char CertData CertCover

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **Every t ∈ [3/8, 1/2].** -/
theorem cover2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le (rat K O F 3 8) t) (ht : O.le t (rat K O F 1 2)) :
    ∃ k, k ≤ 8 ∧ ∀ j, ConeBound.Bd K O (pwR K h 4) 0
      (K.one :: MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t 30 11).tail (k + j)) := by
  cases O.le_total t (rat K O F 25 64) with
  | inl hle1 => exact ⟨6, by decide, j0_forever K O F h1 h10 h hh h0 t (rat K O F 3 8) (rat K O F 25 64) (rat_nn K O F h1 h10 3 8 (by decide)) ht0 hle1 (rat_eq K O F h1 h10 3 8 (by decide)) (rat_eq K O F h1 h10 25 64 (by decide))⟩
  | inr hc1 =>
    cases O.le_total t (rat K O F 51 128) with
    | inl hle2 => exact ⟨4, by decide, j1_forever K O F h1 h10 h hh h0 t (rat K O F 25 64) (rat K O F 51 128) (rat_nn K O F h1 h10 25 64 (by decide)) hc1 hle2 (rat_eq K O F h1 h10 25 64 (by decide)) (rat_eq K O F h1 h10 51 128 (by decide))⟩
    | inr hc2 =>
      cases O.le_total t (rat K O F 13 32) with
      | inl hle3 => exact ⟨4, by decide, j2_forever K O F h1 h10 h hh h0 t (rat K O F 51 128) (rat K O F 13 32) (rat_nn K O F h1 h10 51 128 (by decide)) hc2 hle3 (rat_eq K O F h1 h10 51 128 (by decide)) (rat_eq K O F h1 h10 13 32 (by decide))⟩
      | inr hc3 =>
        cases O.le_total t (rat K O F 53 128) with
        | inl hle4 => exact ⟨5, by decide, j3_forever K O F h1 h10 h hh h0 t (rat K O F 13 32) (rat K O F 53 128) (rat_nn K O F h1 h10 13 32 (by decide)) hc3 hle4 (rat_eq K O F h1 h10 13 32 (by decide)) (rat_eq K O F h1 h10 53 128 (by decide))⟩
        | inr hc4 =>
          cases O.le_total t (rat K O F 27 64) with
          | inl hle5 => exact ⟨5, by decide, j4_forever K O F h1 h10 h hh h0 t (rat K O F 53 128) (rat K O F 27 64) (rat_nn K O F h1 h10 53 128 (by decide)) hc4 hle5 (rat_eq K O F h1 h10 53 128 (by decide)) (rat_eq K O F h1 h10 27 64 (by decide))⟩
          | inr hc5 =>
            cases O.le_total t (rat K O F 55 128) with
            | inl hle6 => exact ⟨6, by decide, j5_forever K O F h1 h10 h hh h0 t (rat K O F 27 64) (rat K O F 55 128) (rat_nn K O F h1 h10 27 64 (by decide)) hc5 hle6 (rat_eq K O F h1 h10 27 64 (by decide)) (rat_eq K O F h1 h10 55 128 (by decide))⟩
            | inr hc6 =>
              cases O.le_total t (rat K O F 111 256) with
              | inl hle7 => exact ⟨4, by decide, j6_forever K O F h1 h10 h hh h0 t (rat K O F 55 128) (rat K O F 111 256) (rat_nn K O F h1 h10 55 128 (by decide)) hc6 hle7 (rat_eq K O F h1 h10 55 128 (by decide)) (rat_eq K O F h1 h10 111 256 (by decide))⟩
              | inr hc7 =>
                cases O.le_total t (rat K O F 7 16) with
                | inl hle8 => exact ⟨5, by decide, j7_forever K O F h1 h10 h hh h0 t (rat K O F 111 256) (rat K O F 7 16) (rat_nn K O F h1 h10 111 256 (by decide)) hc7 hle8 (rat_eq K O F h1 h10 111 256 (by decide)) (rat_eq K O F h1 h10 7 16 (by decide))⟩
                | inr hc8 =>
                  cases O.le_total t (rat K O F 113 256) with
                  | inl hle9 => exact ⟨5, by decide, j8_forever K O F h1 h10 h hh h0 t (rat K O F 7 16) (rat K O F 113 256) (rat_nn K O F h1 h10 7 16 (by decide)) hc8 hle9 (rat_eq K O F h1 h10 7 16 (by decide)) (rat_eq K O F h1 h10 113 256 (by decide))⟩
                  | inr hc9 =>
                    cases O.le_total t (rat K O F 57 128) with
                    | inl hle10 => exact ⟨5, by decide, j9_forever K O F h1 h10 h hh h0 t (rat K O F 113 256) (rat K O F 57 128) (rat_nn K O F h1 h10 113 256 (by decide)) hc9 hle10 (rat_eq K O F h1 h10 113 256 (by decide)) (rat_eq K O F h1 h10 57 128 (by decide))⟩
                    | inr hc10 =>
                      cases O.le_total t (rat K O F 115 256) with
                      | inl hle11 => exact ⟨5, by decide, j10_forever K O F h1 h10 h hh h0 t (rat K O F 57 128) (rat K O F 115 256) (rat_nn K O F h1 h10 57 128 (by decide)) hc10 hle11 (rat_eq K O F h1 h10 57 128 (by decide)) (rat_eq K O F h1 h10 115 256 (by decide))⟩
                      | inr hc11 =>
                        cases O.le_total t (rat K O F 29 64) with
                        | inl hle12 => exact ⟨5, by decide, j11_forever K O F h1 h10 h hh h0 t (rat K O F 115 256) (rat K O F 29 64) (rat_nn K O F h1 h10 115 256 (by decide)) hc11 hle12 (rat_eq K O F h1 h10 115 256 (by decide)) (rat_eq K O F h1 h10 29 64 (by decide))⟩
                        | inr hc12 =>
                          cases O.le_total t (rat K O F 117 256) with
                          | inl hle13 => exact ⟨5, by decide, j12_forever K O F h1 h10 h hh h0 t (rat K O F 29 64) (rat K O F 117 256) (rat_nn K O F h1 h10 29 64 (by decide)) hc12 hle13 (rat_eq K O F h1 h10 29 64 (by decide)) (rat_eq K O F h1 h10 117 256 (by decide))⟩
                          | inr hc13 =>
                            cases O.le_total t (rat K O F 59 128) with
                            | inl hle14 => exact ⟨5, by decide, j13_forever K O F h1 h10 h hh h0 t (rat K O F 117 256) (rat K O F 59 128) (rat_nn K O F h1 h10 117 256 (by decide)) hc13 hle14 (rat_eq K O F h1 h10 117 256 (by decide)) (rat_eq K O F h1 h10 59 128 (by decide))⟩
                            | inr hc14 =>
                              cases O.le_total t (rat K O F 119 256) with
                              | inl hle15 => exact ⟨6, by decide, j14_forever K O F h1 h10 h hh h0 t (rat K O F 59 128) (rat K O F 119 256) (rat_nn K O F h1 h10 59 128 (by decide)) hc14 hle15 (rat_eq K O F h1 h10 59 128 (by decide)) (rat_eq K O F h1 h10 119 256 (by decide))⟩
                              | inr hc15 =>
                                cases O.le_total t (rat K O F 15 32) with
                                | inl hle16 => exact ⟨8, by decide, j15_forever K O F h1 h10 h hh h0 t (rat K O F 119 256) (rat K O F 15 32) (rat_nn K O F h1 h10 119 256 (by decide)) hc15 hle16 (rat_eq K O F h1 h10 119 256 (by decide)) (rat_eq K O F h1 h10 15 32 (by decide))⟩
                                | inr hc16 =>
                                  cases O.le_total t (rat K O F 241 512) with
                                  | inl hle17 => exact ⟨5, by decide, j16_forever K O F h1 h10 h hh h0 t (rat K O F 15 32) (rat K O F 241 512) (rat_nn K O F h1 h10 15 32 (by decide)) hc16 hle17 (rat_eq K O F h1 h10 15 32 (by decide)) (rat_eq K O F h1 h10 241 512 (by decide))⟩
                                  | inr hc17 =>
                                    cases O.le_total t (rat K O F 121 256) with
                                    | inl hle18 => exact ⟨5, by decide, j17_forever K O F h1 h10 h hh h0 t (rat K O F 241 512) (rat K O F 121 256) (rat_nn K O F h1 h10 241 512 (by decide)) hc17 hle18 (rat_eq K O F h1 h10 241 512 (by decide)) (rat_eq K O F h1 h10 121 256 (by decide))⟩
                                    | inr hc18 =>
                                      cases O.le_total t (rat K O F 243 512) with
                                      | inl hle19 => exact ⟨5, by decide, j18_forever K O F h1 h10 h hh h0 t (rat K O F 121 256) (rat K O F 243 512) (rat_nn K O F h1 h10 121 256 (by decide)) hc18 hle19 (rat_eq K O F h1 h10 121 256 (by decide)) (rat_eq K O F h1 h10 243 512 (by decide))⟩
                                      | inr hc19 =>
                                        cases O.le_total t (rat K O F 61 128) with
                                        | inl hle20 => exact ⟨5, by decide, j19_forever K O F h1 h10 h hh h0 t (rat K O F 243 512) (rat K O F 61 128) (rat_nn K O F h1 h10 243 512 (by decide)) hc19 hle20 (rat_eq K O F h1 h10 243 512 (by decide)) (rat_eq K O F h1 h10 61 128 (by decide))⟩
                                        | inr hc20 =>
                                          cases O.le_total t (rat K O F 245 512) with
                                          | inl hle21 => exact ⟨5, by decide, j20_forever K O F h1 h10 h hh h0 t (rat K O F 61 128) (rat K O F 245 512) (rat_nn K O F h1 h10 61 128 (by decide)) hc20 hle21 (rat_eq K O F h1 h10 61 128 (by decide)) (rat_eq K O F h1 h10 245 512 (by decide))⟩
                                          | inr hc21 =>
                                            cases O.le_total t (rat K O F 123 256) with
                                            | inl hle22 => exact ⟨5, by decide, j21_forever K O F h1 h10 h hh h0 t (rat K O F 245 512) (rat K O F 123 256) (rat_nn K O F h1 h10 245 512 (by decide)) hc21 hle22 (rat_eq K O F h1 h10 245 512 (by decide)) (rat_eq K O F h1 h10 123 256 (by decide))⟩
                                            | inr hc22 =>
                                              cases O.le_total t (rat K O F 247 512) with
                                              | inl hle23 => exact ⟨5, by decide, j22_forever K O F h1 h10 h hh h0 t (rat K O F 123 256) (rat K O F 247 512) (rat_nn K O F h1 h10 123 256 (by decide)) hc22 hle23 (rat_eq K O F h1 h10 123 256 (by decide)) (rat_eq K O F h1 h10 247 512 (by decide))⟩
                                              | inr hc23 =>
                                                cases O.le_total t (rat K O F 31 64) with
                                                | inl hle24 => exact ⟨5, by decide, j23_forever K O F h1 h10 h hh h0 t (rat K O F 247 512) (rat K O F 31 64) (rat_nn K O F h1 h10 247 512 (by decide)) hc23 hle24 (rat_eq K O F h1 h10 247 512 (by decide)) (rat_eq K O F h1 h10 31 64 (by decide))⟩
                                                | inr hc24 =>
                                                  cases O.le_total t (rat K O F 249 512) with
                                                  | inl hle25 => exact ⟨5, by decide, j24_forever K O F h1 h10 h hh h0 t (rat K O F 31 64) (rat K O F 249 512) (rat_nn K O F h1 h10 31 64 (by decide)) hc24 hle25 (rat_eq K O F h1 h10 31 64 (by decide)) (rat_eq K O F h1 h10 249 512 (by decide))⟩
                                                  | inr hc25 =>
                                                    cases O.le_total t (rat K O F 125 256) with
                                                    | inl hle26 => exact ⟨5, by decide, j25_forever K O F h1 h10 h hh h0 t (rat K O F 249 512) (rat K O F 125 256) (rat_nn K O F h1 h10 249 512 (by decide)) hc25 hle26 (rat_eq K O F h1 h10 249 512 (by decide)) (rat_eq K O F h1 h10 125 256 (by decide))⟩
                                                    | inr hc26 =>
                                                      cases O.le_total t (rat K O F 251 512) with
                                                      | inl hle27 => exact ⟨5, by decide, j26_forever K O F h1 h10 h hh h0 t (rat K O F 125 256) (rat K O F 251 512) (rat_nn K O F h1 h10 125 256 (by decide)) hc26 hle27 (rat_eq K O F h1 h10 125 256 (by decide)) (rat_eq K O F h1 h10 251 512 (by decide))⟩
                                                      | inr hc27 =>
                                                        cases O.le_total t (rat K O F 63 128) with
                                                        | inl hle28 => exact ⟨5, by decide, j27_forever K O F h1 h10 h hh h0 t (rat K O F 251 512) (rat K O F 63 128) (rat_nn K O F h1 h10 251 512 (by decide)) hc27 hle28 (rat_eq K O F h1 h10 251 512 (by decide)) (rat_eq K O F h1 h10 63 128 (by decide))⟩
                                                        | inr hc28 =>
                                                          cases O.le_total t (rat K O F 253 512) with
                                                          | inl hle29 => exact ⟨6, by decide, j28_forever K O F h1 h10 h hh h0 t (rat K O F 63 128) (rat K O F 253 512) (rat_nn K O F h1 h10 63 128 (by decide)) hc28 hle29 (rat_eq K O F h1 h10 63 128 (by decide)) (rat_eq K O F h1 h10 253 512 (by decide))⟩
                                                          | inr hc29 =>
                                                            cases O.le_total t (rat K O F 127 256) with
                                                            | inl hle30 => exact ⟨6, by decide, j29_forever K O F h1 h10 h hh h0 t (rat K O F 253 512) (rat K O F 127 256) (rat_nn K O F h1 h10 253 512 (by decide)) hc29 hle30 (rat_eq K O F h1 h10 253 512 (by decide)) (rat_eq K O F h1 h10 127 256 (by decide))⟩
                                                            | inr hc30 =>
                                                              cases O.le_total t (rat K O F 255 512) with
                                                              | inl hle31 => exact ⟨6, by decide, j30_forever K O F h1 h10 h hh h0 t (rat K O F 127 256) (rat K O F 255 512) (rat_nn K O F h1 h10 127 256 (by decide)) hc30 hle31 (rat_eq K O F h1 h10 127 256 (by decide)) (rat_eq K O F h1 h10 255 512 (by decide))⟩
                                                              | inr hc31 =>
                                                                exact ⟨6, by decide, j31_forever K O F h1 h10 h hh h0 t (rat K O F 255 512) (rat K O F 1 2) (rat_nn K O F h1 h10 255 512 (by decide)) hc31 ht (rat_eq K O F h1 h10 255 512 (by decide)) (rat_eq K O F h1 h10 1 2 (by decide))⟩

/-- **Every β ∈ [0, 1]: the 4D Migdal flow from the Wilson weight enters Cone(1/16) and stays there forever.** -/
theorem cover01 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (rat K O F 1 2)) :
    ∃ k, k ≤ 8 ∧ ∀ j, ConeBound.Bd K O (pwR K h 4) 0
      (K.one :: MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t 30 11).tail (k + j)) := by
  cases O.le_total t (rat K O F 3 8) with
  | inl hle =>
    obtain ⟨k, hk, hb⟩ := cover K O F h1 h10 h hh h0 t ht0 hle
    exact ⟨k, Nat.le_trans hk (by decide), hb⟩
  | inr hc => exact cover2 K O F h1 h10 h hh h0 t hc ht

end CertCover2

#print axioms CertCover2.cover01
