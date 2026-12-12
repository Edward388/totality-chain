/-
  ym/CertCover29T8 — T45, G15: β ∈ [0, 1], uniformly in the truncation 29 + mm (t = β/2 ∈ [0, 1/2]) at truncation Kk = 29, the truncation of the Taylor-model cover
  (TMCoverAll, β ∈ [1, 4]). 39 interval certificates (CertK29, cert/emit_k29.py; same intervals as CertI1–7 and CertJ).
  Lean 4 core only, no axioms.
-/
import ym.CertK29T8
import ym.CertCover
import ym.TruncCert

namespace CertCover29T8

open YMChain LinkIntegral SU2Char CertData29T8 CertCover

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **Every β ∈ [0, 1] (Kk = 29): the 4D Migdal flow from the Wilson weight enters Cone(2⁻⁸) within 9 steps, forever.** -/
theorem cover01T8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (rat K O F 1 2)) (ht4 : O.le t (cN K 4)) (mm : Nat) :
    ∃ k, k ≤ 9 ∧ ∀ j, ConeBound.Bd K O (pwR K h 8) 0
      (K.one :: MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t (29 + mm) 11).tail (k + j)) := by
  have hε : K.mul (pwR K h 84) (cN K (2 ^ 84)) = K.one := by
    rw [K.mul_comm, GapInputs.cN_pow2]; exact GapInputs.pow2_h K h hh 84
  have hlo := fun n => (TruncCert.tail_hyp K O F h1 h10 h hh h0 t ht0 ht4 mm n).1
  have hup := fun n => (TruncCert.tail_hyp K O F h1 h10 h hh h0 t ht0 ht4 mm n).2
  cases O.le_total t (rat K O F 1 8) with
  | inl hle0 => exact ⟨3, by decide, k0_forever K O F h1 h10 h hh h0 t (rat K O F 0 1) (rat K O F 1 8) (pwR K h 84) (rat_nn K O F h1 h10 0 1 (by decide)) (by rw [rat_zero K O F h1 h10]; exact ht0) hle0 (rat_eq K O F h1 h10 0 1 (by decide)) (rat_eq K O F h1 h10 1 8 (by decide)) hε (29 + mm) hlo hup⟩
  | inr hc0 =>
    cases O.le_total t (rat K O F 1 4) with
    | inl hle1 => exact ⟨4, by decide, k1_forever K O F h1 h10 h hh h0 t (rat K O F 1 8) (rat K O F 1 4) (pwR K h 84) (rat_nn K O F h1 h10 1 8 (by decide)) hc0 hle1 (rat_eq K O F h1 h10 1 8 (by decide)) (rat_eq K O F h1 h10 1 4 (by decide)) hε (29 + mm) hlo hup⟩
    | inr hc1 =>
      cases O.le_total t (rat K O F 9 32) with
      | inl hle2 => exact ⟨4, by decide, k2_forever K O F h1 h10 h hh h0 t (rat K O F 1 4) (rat K O F 9 32) (pwR K h 84) (rat_nn K O F h1 h10 1 4 (by decide)) hc1 hle2 (rat_eq K O F h1 h10 1 4 (by decide)) (rat_eq K O F h1 h10 9 32 (by decide)) hε (29 + mm) hlo hup⟩
      | inr hc2 =>
        cases O.le_total t (rat K O F 5 16) with
        | inl hle3 => exact ⟨4, by decide, k3_forever K O F h1 h10 h hh h0 t (rat K O F 9 32) (rat K O F 5 16) (pwR K h 84) (rat_nn K O F h1 h10 9 32 (by decide)) hc2 hle3 (rat_eq K O F h1 h10 9 32 (by decide)) (rat_eq K O F h1 h10 5 16 (by decide)) hε (29 + mm) hlo hup⟩
        | inr hc3 =>
          cases O.le_total t (rat K O F 11 32) with
          | inl hle4 => exact ⟨5, by decide, k4_forever K O F h1 h10 h hh h0 t (rat K O F 5 16) (rat K O F 11 32) (pwR K h 84) (rat_nn K O F h1 h10 5 16 (by decide)) hc3 hle4 (rat_eq K O F h1 h10 5 16 (by decide)) (rat_eq K O F h1 h10 11 32 (by decide)) hε (29 + mm) hlo hup⟩
          | inr hc4 =>
            cases O.le_total t (rat K O F 23 64) with
            | inl hle5 => exact ⟨5, by decide, k5_forever K O F h1 h10 h hh h0 t (rat K O F 11 32) (rat K O F 23 64) (pwR K h 84) (rat_nn K O F h1 h10 11 32 (by decide)) hc4 hle5 (rat_eq K O F h1 h10 11 32 (by decide)) (rat_eq K O F h1 h10 23 64 (by decide)) hε (29 + mm) hlo hup⟩
            | inr hc5 =>
              cases O.le_total t (rat K O F 3 8) with
              | inl hle6 => exact ⟨5, by decide, k6_forever K O F h1 h10 h hh h0 t (rat K O F 23 64) (rat K O F 3 8) (pwR K h 84) (rat_nn K O F h1 h10 23 64 (by decide)) hc5 hle6 (rat_eq K O F h1 h10 23 64 (by decide)) (rat_eq K O F h1 h10 3 8 (by decide)) hε (29 + mm) hlo hup⟩
              | inr hc6 =>
                cases O.le_total t (rat K O F 25 64) with
                | inl hle7 => exact ⟨6, by decide, k7_forever K O F h1 h10 h hh h0 t (rat K O F 3 8) (rat K O F 25 64) (pwR K h 84) (rat_nn K O F h1 h10 3 8 (by decide)) hc6 hle7 (rat_eq K O F h1 h10 3 8 (by decide)) (rat_eq K O F h1 h10 25 64 (by decide)) hε (29 + mm) hlo hup⟩
                | inr hc7 =>
                  cases O.le_total t (rat K O F 51 128) with
                  | inl hle8 => exact ⟨5, by decide, k8_forever K O F h1 h10 h hh h0 t (rat K O F 25 64) (rat K O F 51 128) (pwR K h 84) (rat_nn K O F h1 h10 25 64 (by decide)) hc7 hle8 (rat_eq K O F h1 h10 25 64 (by decide)) (rat_eq K O F h1 h10 51 128 (by decide)) hε (29 + mm) hlo hup⟩
                  | inr hc8 =>
                    cases O.le_total t (rat K O F 13 32) with
                    | inl hle9 => exact ⟨5, by decide, k9_forever K O F h1 h10 h hh h0 t (rat K O F 51 128) (rat K O F 13 32) (pwR K h 84) (rat_nn K O F h1 h10 51 128 (by decide)) hc8 hle9 (rat_eq K O F h1 h10 51 128 (by decide)) (rat_eq K O F h1 h10 13 32 (by decide)) hε (29 + mm) hlo hup⟩
                    | inr hc9 =>
                      cases O.le_total t (rat K O F 53 128) with
                      | inl hle10 => exact ⟨5, by decide, k10_forever K O F h1 h10 h hh h0 t (rat K O F 13 32) (rat K O F 53 128) (pwR K h 84) (rat_nn K O F h1 h10 13 32 (by decide)) hc9 hle10 (rat_eq K O F h1 h10 13 32 (by decide)) (rat_eq K O F h1 h10 53 128 (by decide)) hε (29 + mm) hlo hup⟩
                      | inr hc10 =>
                        cases O.le_total t (rat K O F 27 64) with
                        | inl hle11 => exact ⟨6, by decide, k11_forever K O F h1 h10 h hh h0 t (rat K O F 53 128) (rat K O F 27 64) (pwR K h 84) (rat_nn K O F h1 h10 53 128 (by decide)) hc10 hle11 (rat_eq K O F h1 h10 53 128 (by decide)) (rat_eq K O F h1 h10 27 64 (by decide)) hε (29 + mm) hlo hup⟩
                        | inr hc11 =>
                          cases O.le_total t (rat K O F 55 128) with
                          | inl hle12 => exact ⟨7, by decide, k12_forever K O F h1 h10 h hh h0 t (rat K O F 27 64) (rat K O F 55 128) (pwR K h 84) (rat_nn K O F h1 h10 27 64 (by decide)) hc11 hle12 (rat_eq K O F h1 h10 27 64 (by decide)) (rat_eq K O F h1 h10 55 128 (by decide)) hε (29 + mm) hlo hup⟩
                          | inr hc12 =>
                            cases O.le_total t (rat K O F 111 256) with
                            | inl hle13 => exact ⟨5, by decide, k13_forever K O F h1 h10 h hh h0 t (rat K O F 55 128) (rat K O F 111 256) (pwR K h 84) (rat_nn K O F h1 h10 55 128 (by decide)) hc12 hle13 (rat_eq K O F h1 h10 55 128 (by decide)) (rat_eq K O F h1 h10 111 256 (by decide)) hε (29 + mm) hlo hup⟩
                            | inr hc13 =>
                              cases O.le_total t (rat K O F 7 16) with
                              | inl hle14 => exact ⟨5, by decide, k14_forever K O F h1 h10 h hh h0 t (rat K O F 111 256) (rat K O F 7 16) (pwR K h 84) (rat_nn K O F h1 h10 111 256 (by decide)) hc13 hle14 (rat_eq K O F h1 h10 111 256 (by decide)) (rat_eq K O F h1 h10 7 16 (by decide)) hε (29 + mm) hlo hup⟩
                              | inr hc14 =>
                                cases O.le_total t (rat K O F 113 256) with
                                | inl hle15 => exact ⟨5, by decide, k15_forever K O F h1 h10 h hh h0 t (rat K O F 7 16) (rat K O F 113 256) (pwR K h 84) (rat_nn K O F h1 h10 7 16 (by decide)) hc14 hle15 (rat_eq K O F h1 h10 7 16 (by decide)) (rat_eq K O F h1 h10 113 256 (by decide)) hε (29 + mm) hlo hup⟩
                                | inr hc15 =>
                                  cases O.le_total t (rat K O F 57 128) with
                                  | inl hle16 => exact ⟨5, by decide, k16_forever K O F h1 h10 h hh h0 t (rat K O F 113 256) (rat K O F 57 128) (pwR K h 84) (rat_nn K O F h1 h10 113 256 (by decide)) hc15 hle16 (rat_eq K O F h1 h10 113 256 (by decide)) (rat_eq K O F h1 h10 57 128 (by decide)) hε (29 + mm) hlo hup⟩
                                  | inr hc16 =>
                                    cases O.le_total t (rat K O F 115 256) with
                                    | inl hle17 => exact ⟨5, by decide, k17_forever K O F h1 h10 h hh h0 t (rat K O F 57 128) (rat K O F 115 256) (pwR K h 84) (rat_nn K O F h1 h10 57 128 (by decide)) hc16 hle17 (rat_eq K O F h1 h10 57 128 (by decide)) (rat_eq K O F h1 h10 115 256 (by decide)) hε (29 + mm) hlo hup⟩
                                    | inr hc17 =>
                                      cases O.le_total t (rat K O F 29 64) with
                                      | inl hle18 => exact ⟨6, by decide, k18_forever K O F h1 h10 h hh h0 t (rat K O F 115 256) (rat K O F 29 64) (pwR K h 84) (rat_nn K O F h1 h10 115 256 (by decide)) hc17 hle18 (rat_eq K O F h1 h10 115 256 (by decide)) (rat_eq K O F h1 h10 29 64 (by decide)) hε (29 + mm) hlo hup⟩
                                      | inr hc18 =>
                                        cases O.le_total t (rat K O F 117 256) with
                                        | inl hle19 => exact ⟨6, by decide, k19_forever K O F h1 h10 h hh h0 t (rat K O F 29 64) (rat K O F 117 256) (pwR K h 84) (rat_nn K O F h1 h10 29 64 (by decide)) hc18 hle19 (rat_eq K O F h1 h10 29 64 (by decide)) (rat_eq K O F h1 h10 117 256 (by decide)) hε (29 + mm) hlo hup⟩
                                        | inr hc19 =>
                                          cases O.le_total t (rat K O F 59 128) with
                                          | inl hle20 => exact ⟨6, by decide, k20_forever K O F h1 h10 h hh h0 t (rat K O F 117 256) (rat K O F 59 128) (pwR K h 84) (rat_nn K O F h1 h10 117 256 (by decide)) hc19 hle20 (rat_eq K O F h1 h10 117 256 (by decide)) (rat_eq K O F h1 h10 59 128 (by decide)) hε (29 + mm) hlo hup⟩
                                          | inr hc20 =>
                                            cases O.le_total t (rat K O F 119 256) with
                                            | inl hle21 => exact ⟨6, by decide, k21_forever K O F h1 h10 h hh h0 t (rat K O F 59 128) (rat K O F 119 256) (pwR K h 84) (rat_nn K O F h1 h10 59 128 (by decide)) hc20 hle21 (rat_eq K O F h1 h10 59 128 (by decide)) (rat_eq K O F h1 h10 119 256 (by decide)) hε (29 + mm) hlo hup⟩
                                            | inr hc21 =>
                                              cases O.le_total t (rat K O F 15 32) with
                                              | inl hle22 => exact ⟨9, by decide, k22_forever K O F h1 h10 h hh h0 t (rat K O F 119 256) (rat K O F 15 32) (pwR K h 84) (rat_nn K O F h1 h10 119 256 (by decide)) hc21 hle22 (rat_eq K O F h1 h10 119 256 (by decide)) (rat_eq K O F h1 h10 15 32 (by decide)) hε (29 + mm) hlo hup⟩
                                              | inr hc22 =>
                                                cases O.le_total t (rat K O F 241 512) with
                                                | inl hle23 => exact ⟨5, by decide, k23_forever K O F h1 h10 h hh h0 t (rat K O F 15 32) (rat K O F 241 512) (pwR K h 84) (rat_nn K O F h1 h10 15 32 (by decide)) hc22 hle23 (rat_eq K O F h1 h10 15 32 (by decide)) (rat_eq K O F h1 h10 241 512 (by decide)) hε (29 + mm) hlo hup⟩
                                                | inr hc23 =>
                                                  cases O.le_total t (rat K O F 121 256) with
                                                  | inl hle24 => exact ⟨5, by decide, k24_forever K O F h1 h10 h hh h0 t (rat K O F 241 512) (rat K O F 121 256) (pwR K h 84) (rat_nn K O F h1 h10 241 512 (by decide)) hc23 hle24 (rat_eq K O F h1 h10 241 512 (by decide)) (rat_eq K O F h1 h10 121 256 (by decide)) hε (29 + mm) hlo hup⟩
                                                  | inr hc24 =>
                                                    cases O.le_total t (rat K O F 243 512) with
                                                    | inl hle25 => exact ⟨5, by decide, k25_forever K O F h1 h10 h hh h0 t (rat K O F 121 256) (rat K O F 243 512) (pwR K h 84) (rat_nn K O F h1 h10 121 256 (by decide)) hc24 hle25 (rat_eq K O F h1 h10 121 256 (by decide)) (rat_eq K O F h1 h10 243 512 (by decide)) hε (29 + mm) hlo hup⟩
                                                    | inr hc25 =>
                                                      cases O.le_total t (rat K O F 61 128) with
                                                      | inl hle26 => exact ⟨5, by decide, k26_forever K O F h1 h10 h hh h0 t (rat K O F 243 512) (rat K O F 61 128) (pwR K h 84) (rat_nn K O F h1 h10 243 512 (by decide)) hc25 hle26 (rat_eq K O F h1 h10 243 512 (by decide)) (rat_eq K O F h1 h10 61 128 (by decide)) hε (29 + mm) hlo hup⟩
                                                      | inr hc26 =>
                                                        cases O.le_total t (rat K O F 245 512) with
                                                        | inl hle27 => exact ⟨5, by decide, k27_forever K O F h1 h10 h hh h0 t (rat K O F 61 128) (rat K O F 245 512) (pwR K h 84) (rat_nn K O F h1 h10 61 128 (by decide)) hc26 hle27 (rat_eq K O F h1 h10 61 128 (by decide)) (rat_eq K O F h1 h10 245 512 (by decide)) hε (29 + mm) hlo hup⟩
                                                        | inr hc27 =>
                                                          cases O.le_total t (rat K O F 123 256) with
                                                          | inl hle28 => exact ⟨6, by decide, k28_forever K O F h1 h10 h hh h0 t (rat K O F 245 512) (rat K O F 123 256) (pwR K h 84) (rat_nn K O F h1 h10 245 512 (by decide)) hc27 hle28 (rat_eq K O F h1 h10 245 512 (by decide)) (rat_eq K O F h1 h10 123 256 (by decide)) hε (29 + mm) hlo hup⟩
                                                          | inr hc28 =>
                                                            cases O.le_total t (rat K O F 247 512) with
                                                            | inl hle29 => exact ⟨6, by decide, k29_forever K O F h1 h10 h hh h0 t (rat K O F 123 256) (rat K O F 247 512) (pwR K h 84) (rat_nn K O F h1 h10 123 256 (by decide)) hc28 hle29 (rat_eq K O F h1 h10 123 256 (by decide)) (rat_eq K O F h1 h10 247 512 (by decide)) hε (29 + mm) hlo hup⟩
                                                            | inr hc29 =>
                                                              cases O.le_total t (rat K O F 31 64) with
                                                              | inl hle30 => exact ⟨6, by decide, k30_forever K O F h1 h10 h hh h0 t (rat K O F 247 512) (rat K O F 31 64) (pwR K h 84) (rat_nn K O F h1 h10 247 512 (by decide)) hc29 hle30 (rat_eq K O F h1 h10 247 512 (by decide)) (rat_eq K O F h1 h10 31 64 (by decide)) hε (29 + mm) hlo hup⟩
                                                              | inr hc30 =>
                                                                cases O.le_total t (rat K O F 249 512) with
                                                                | inl hle31 => exact ⟨6, by decide, k31_forever K O F h1 h10 h hh h0 t (rat K O F 31 64) (rat K O F 249 512) (pwR K h 84) (rat_nn K O F h1 h10 31 64 (by decide)) hc30 hle31 (rat_eq K O F h1 h10 31 64 (by decide)) (rat_eq K O F h1 h10 249 512 (by decide)) hε (29 + mm) hlo hup⟩
                                                                | inr hc31 =>
                                                                  cases O.le_total t (rat K O F 125 256) with
                                                                  | inl hle32 => exact ⟨6, by decide, k32_forever K O F h1 h10 h hh h0 t (rat K O F 249 512) (rat K O F 125 256) (pwR K h 84) (rat_nn K O F h1 h10 249 512 (by decide)) hc31 hle32 (rat_eq K O F h1 h10 249 512 (by decide)) (rat_eq K O F h1 h10 125 256 (by decide)) hε (29 + mm) hlo hup⟩
                                                                  | inr hc32 =>
                                                                    cases O.le_total t (rat K O F 251 512) with
                                                                    | inl hle33 => exact ⟨6, by decide, k33_forever K O F h1 h10 h hh h0 t (rat K O F 125 256) (rat K O F 251 512) (pwR K h 84) (rat_nn K O F h1 h10 125 256 (by decide)) hc32 hle33 (rat_eq K O F h1 h10 125 256 (by decide)) (rat_eq K O F h1 h10 251 512 (by decide)) hε (29 + mm) hlo hup⟩
                                                                    | inr hc33 =>
                                                                      cases O.le_total t (rat K O F 63 128) with
                                                                      | inl hle34 => exact ⟨6, by decide, k34_forever K O F h1 h10 h hh h0 t (rat K O F 251 512) (rat K O F 63 128) (pwR K h 84) (rat_nn K O F h1 h10 251 512 (by decide)) hc33 hle34 (rat_eq K O F h1 h10 251 512 (by decide)) (rat_eq K O F h1 h10 63 128 (by decide)) hε (29 + mm) hlo hup⟩
                                                                      | inr hc34 =>
                                                                        cases O.le_total t (rat K O F 253 512) with
                                                                        | inl hle35 => exact ⟨6, by decide, k35_forever K O F h1 h10 h hh h0 t (rat K O F 63 128) (rat K O F 253 512) (pwR K h 84) (rat_nn K O F h1 h10 63 128 (by decide)) hc34 hle35 (rat_eq K O F h1 h10 63 128 (by decide)) (rat_eq K O F h1 h10 253 512 (by decide)) hε (29 + mm) hlo hup⟩
                                                                        | inr hc35 =>
                                                                          cases O.le_total t (rat K O F 127 256) with
                                                                          | inl hle36 => exact ⟨6, by decide, k36_forever K O F h1 h10 h hh h0 t (rat K O F 253 512) (rat K O F 127 256) (pwR K h 84) (rat_nn K O F h1 h10 253 512 (by decide)) hc35 hle36 (rat_eq K O F h1 h10 253 512 (by decide)) (rat_eq K O F h1 h10 127 256 (by decide)) hε (29 + mm) hlo hup⟩
                                                                          | inr hc36 =>
                                                                            cases O.le_total t (rat K O F 255 512) with
                                                                            | inl hle37 => exact ⟨6, by decide, k37_forever K O F h1 h10 h hh h0 t (rat K O F 127 256) (rat K O F 255 512) (pwR K h 84) (rat_nn K O F h1 h10 127 256 (by decide)) hc36 hle37 (rat_eq K O F h1 h10 127 256 (by decide)) (rat_eq K O F h1 h10 255 512 (by decide)) hε (29 + mm) hlo hup⟩
                                                                            | inr hc37 =>
                                                                              exact ⟨7, by decide, k38_forever K O F h1 h10 h hh h0 t (rat K O F 255 512) (rat K O F 1 2) (pwR K h 84) (rat_nn K O F h1 h10 255 512 (by decide)) hc37 ht (rat_eq K O F h1 h10 255 512 (by decide)) (rat_eq K O F h1 h10 1 2 (by decide)) hε (29 + mm) hlo hup⟩

end CertCover29T8

#print axioms CertCover29T8.cover01T8
