/-
  lib/MixDemo.lean — T46 shared library (G1955): mixed-domain certificates produced by work/gen_cert.py (mixed_cert):
  box variables in [0, 1], ray variables ≥ 0 (LibMixCert.mix_sound).
    mx1   x0 ∈ [0, 1]; x1, x2 ≥ 0
    mx2   x0, x1 ∈ [0, 1]; x2 ≥ 0
  Lean 4 core only, no axioms. Generated text below the namespace line.
-/
import lib.MixCert

namespace LibMixDemo
open DetChain LibRing

theorem mx1_ok : LibScaleCertG.scaledG 2 (.add (.add (.add (.add (.mul (.add (.add (.mul (.c (4)) (.pow (.v 0) 2)) (.neg (.mul (.c (4)) (.v 0)))) (.c (2))) (.add (.c (1)) (.v 2))) (.mul (.mul (.v 1) (.v 2)) (.add (.c (1)) (.neg (.v 0))))) (.neg (.mul (.v 0) (.v 1)))) (.v 1)) (.pow (.v 2) 2))
    (LibMixCert.mixGens 3 1)
    [(6, [0, 0, 0, 3]), (6, [0, 0, 1, 3]), (3, [0, 0, 2, 3]), (3, [0, 1, 0, 3]), (3, [0, 1, 1, 3]), (6, [1, 0, 0, 2]), (6, [1, 0, 1, 2]), (9, [1, 0, 2, 2]), (6, [1, 1, 0, 2]), (6, [1, 1, 1, 2]), (6, [2, 0, 0, 1]), (6, [2, 0, 1, 1]), (9, [2, 0, 2, 1]), (3, [2, 1, 0, 1]), (3, [2, 1, 1, 1]), (6, [3, 0, 0, 0]), (6, [3, 0, 1, 0]), (3, [3, 0, 2, 0])] = true := by decide +kernel

theorem mx1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 x2 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h2 : O.le K.zero x2) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.add (.add (.mul (.add (.add (.mul (.c (4)) (.pow (.v 0) 2)) (.neg (.mul (.c (4)) (.v 0)))) (.c (2))) (.add (.c (1)) (.v 2))) (.mul (.mul (.v 1) (.v 2)) (.add (.c (1)) (.neg (.v 0))))) (.neg (.mul (.v 0) (.v 1)))) (.v 1)) (.pow (.v 2) 2))) :=
  LibMixCert.mix_sound K O h10 3 1 2 _ _ mx1_ok [x0, x1, x2] ⟨⟨h0, h0'⟩, ⟨h1, h2, trivial⟩⟩

theorem mx2_ok : LibScaleCertG.scaledG 0 (.add (.add (.add (.add (.add (.mul (.mul (.add (.c (1)) (.neg (.v 0))) (.add (.c (1)) (.neg (.v 1)))) (.add (.c (1)) (.v 2))) (.mul (.mul (.v 0) (.v 1)) (.pow (.v 2) 2))) (.v 0)) (.neg (.mul (.v 0) (.v 1)))) (.neg (.mul (.v 1) (.v 2)))) (.v 2))
    (LibMixCert.mixGens 3 2)
    [(1, [0, 0, 0, 1, 1]), (2, [0, 0, 1, 1, 1]), (1, [1, 0, 0, 0, 1]), (1, [1, 0, 1, 0, 1]), (1, [1, 1, 2, 0, 0])] = true := by decide +kernel

theorem mx2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (h10 : K.one ≠ K.zero) (x0 x1 x2 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) (h2 : O.le K.zero x2) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.add (.add (.add (.mul (.mul (.add (.c (1)) (.neg (.v 0))) (.add (.c (1)) (.neg (.v 1)))) (.add (.c (1)) (.v 2))) (.mul (.mul (.v 0) (.v 1)) (.pow (.v 2) 2))) (.v 0)) (.neg (.mul (.v 0) (.v 1)))) (.neg (.mul (.v 1) (.v 2)))) (.v 2))) :=
  LibMixCert.mix_sound K O h10 3 2 0 _ _ mx2_ok [x0, x1, x2] ⟨⟨h0, h0'⟩, ⟨⟨h1, h1'⟩, ⟨h2, trivial⟩⟩⟩

end LibMixDemo

#print axioms LibMixDemo.mx1
#print axioms LibMixDemo.mx2

#print axioms LibMixDemo.mx1_ok
#print axioms LibMixDemo.mx2_ok
