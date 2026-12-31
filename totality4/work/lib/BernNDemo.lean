/-
  lib/BernNDemo.lean — T46 shared library (G1934): an n-variable Bernstein check on [0, 1]^4 produced by
  work/gen_cert.py (bernstein_cert): the Bernstein coefficients (degree vector (4, 1, 1, 2), elevated in x0) are all ≥ 0,
  and D·P = Σ λ_α Π x_i^(α_i) (1 − x_i)^(m_i − α_i) is a scaled Handelman certificate with generators x_i, 1 − x_i
  (LibBernNWrap.bern_unit_n: the only hypothesis is 0 ≤ x_i ≤ 1).
    bern4   0 ≤ 4x0² − 4x0 + 2 + x1x2x3 − x1x3 + x3²  when 0 ≤ x_i ≤ 1   (one `decide +kernel`)
  Lean 4 core only, no axioms. Generated text below the namespace line (python3 work/gen_cert.py, bernstein_cert).
-/
import lib.BernNWrap

namespace LibBernNDemo

theorem bern4_ok : LibScaleCert.scaledF 5 (.add (.add (.add (.add (.add (.mul (.c (4)) (.pow (.v 0) 2)) (.neg (.mul (.c (4)) (.v 0)))) (.c (2))) (.mul (.mul (.v 1) (.v 2)) (.v 3))) (.neg (.mul (.v 1) (.v 3)))) (.pow (.v 3) 2))
    (LibBernNWrap.unitGens 4)
    [(12, [0, 0, 0, 0, 4, 1, 1, 2]), (24, [0, 0, 0, 1, 4, 1, 1, 1]), (18, [0, 0, 0, 2, 4, 1, 1, 0]), (12, [0, 0, 1, 0, 4, 1, 0, 2]), (24, [0, 0, 1, 1, 4, 1, 0, 1]), (18, [0, 0, 1, 2, 4, 1, 0, 0]), (12, [0, 1, 0, 0, 4, 0, 1, 2]), (18, [0, 1, 0, 1, 4, 0, 1, 1]), (12, [0, 1, 0, 2, 4, 0, 1, 0]), (12, [0, 1, 1, 0, 4, 0, 0, 2]), (24, [0, 1, 1, 1, 4, 0, 0, 1]), (18, [0, 1, 1, 2, 4, 0, 0, 0]), (24, [1, 0, 0, 0, 3, 1, 1, 2]), (48, [1, 0, 0, 1, 3, 1, 1, 1]), (48, [1, 0, 0, 2, 3, 1, 1, 0]), (24, [1, 0, 1, 0, 3, 1, 0, 2]), (48, [1, 0, 1, 1, 3, 1, 0, 1]), (48, [1, 0, 1, 2, 3, 1, 0, 0]), (24, [1, 1, 0, 0, 3, 0, 1, 2]), (24, [1, 1, 0, 1, 3, 0, 1, 1]), (24, [1, 1, 0, 2, 3, 0, 1, 0]), (24, [1, 1, 1, 0, 3, 0, 0, 2]), (48, [1, 1, 1, 1, 3, 0, 0, 1]), (48, [1, 1, 1, 2, 3, 0, 0, 0]), (24, [2, 0, 0, 0, 2, 1, 1, 2]), (48, [2, 0, 0, 1, 2, 1, 1, 1]), (60, [2, 0, 0, 2, 2, 1, 1, 0]), (24, [2, 0, 1, 0, 2, 1, 0, 2]), (48, [2, 0, 1, 1, 2, 1, 0, 1]), (60, [2, 0, 1, 2, 2, 1, 0, 0]), (24, [2, 1, 0, 0, 2, 0, 1, 2]), (12, [2, 1, 0, 1, 2, 0, 1, 1]), (24, [2, 1, 0, 2, 2, 0, 1, 0]), (24, [2, 1, 1, 0, 2, 0, 0, 2]), (48, [2, 1, 1, 1, 2, 0, 0, 1]), (60, [2, 1, 1, 2, 2, 0, 0, 0]), (24, [3, 0, 0, 0, 1, 1, 1, 2]), (48, [3, 0, 0, 1, 1, 1, 1, 1]), (48, [3, 0, 0, 2, 1, 1, 1, 0]), (24, [3, 0, 1, 0, 1, 1, 0, 2]), (48, [3, 0, 1, 1, 1, 1, 0, 1]), (48, [3, 0, 1, 2, 1, 1, 0, 0]), (24, [3, 1, 0, 0, 1, 0, 1, 2]), (24, [3, 1, 0, 1, 1, 0, 1, 1]), (24, [3, 1, 0, 2, 1, 0, 1, 0]), (24, [3, 1, 1, 0, 1, 0, 0, 2]), (48, [3, 1, 1, 1, 1, 0, 0, 1]), (48, [3, 1, 1, 2, 1, 0, 0, 0]), (12, [4, 0, 0, 0, 0, 1, 1, 2]), (24, [4, 0, 0, 1, 0, 1, 1, 1]), (18, [4, 0, 0, 2, 0, 1, 1, 0]), (12, [4, 0, 1, 0, 0, 1, 0, 2]), (24, [4, 0, 1, 1, 0, 1, 0, 1]), (18, [4, 0, 1, 2, 0, 1, 0, 0]), (12, [4, 1, 0, 0, 0, 0, 1, 2]), (18, [4, 1, 0, 1, 0, 0, 1, 1]), (12, [4, 1, 0, 2, 0, 0, 1, 0]), (12, [4, 1, 1, 0, 0, 0, 0, 2]), (24, [4, 1, 1, 1, 0, 0, 0, 1]), (18, [4, 1, 1, 2, 0, 0, 0, 0])] = true := by decide +kernel
theorem bern4 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (env : List R)
    (henv : LibDegBound.EnvUnit K O env) : O.le K.zero (LibPolyN.evalEN K env (.add (.add (.add (.add (.add (.mul (.c (4)) (.pow (.v 0) 2)) (.neg (.mul (.c (4)) (.v 0)))) (.c (2))) (.mul (.mul (.v 1) (.v 2)) (.v 3))) (.neg (.mul (.v 1) (.v 3)))) (.pow (.v 3) 2))) :=
  LibBernNWrap.bern_unit_n K O h10 4 5 _ _ bern4_ok env henv

end LibBernNDemo

#print axioms LibBernNDemo.bern4

#print axioms LibBernNDemo.bern4_ok
