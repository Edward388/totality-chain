/-
  lib/BernAxisDemo.lean — T46 shared library (G1974): axis-by-axis Bernstein checks (lib/BernAxis), produced by
  work/gen_cert.py bernax.
    ax1   0 ≤ (x0 + x1 + x2 − 1)^8 + 1 − x0x1x2 on [0, 1]³, degrees (9, 9, 9): 1000 Bernstein coefficients, Mac 12 s
          (the expanded Handelman certificate of the same degrees hits the kernel recursion limit after 300 s)
    ax2   0 ≤ (x0x1 − x2x3)^4 + 1 − x0x1x2x3 on [0, 1]^4, degrees (4, 4, 4, 4): 625 coefficients, Mac 4 s
  Lean 4 core only, no axioms. Generated text below the namespace line.
-/
import lib.BernAxis

namespace LibBernAxisDemo
open DetChain LibRing

theorem ax1_ok : LibBernAxis.bernAx [9, 9, 9] (.add (.add (.pow (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.neg (.c (1)))) 8) (.c (1))) (.neg (.mul (.mul (.v 0) (.v 1)) (.v 2)))) = true := by decide +kernel

theorem ax1 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (x0 x1 x2 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) (h2 : O.le K.zero x2) (h2' : O.le x2 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2] (.add (.add (.pow (.add (.add (.add (.v 0) (.v 1)) (.v 2)) (.neg (.c (1)))) 8) (.c (1))) (.neg (.mul (.mul (.v 0) (.v 1)) (.v 2))))) :=
  LibBernAxis.bernAx_sound K O [9, 9, 9] _ ax1_ok [x0, x1, x2, K.add K.one (K.neg x0), K.add K.one (K.neg x1), K.add K.one (K.neg x2)]
    ⟨h0, h1, h2, LibIneqWrap.sub_nn_of_le K O _ _ h0', LibIneqWrap.sub_nn_of_le K O _ _ h1', LibIneqWrap.sub_nn_of_le K O _ _ h2', trivial⟩
    ⟨(by show K.add x0 (K.add K.one (K.neg x0)) = K.one; lib_ring), (by show K.add x1 (K.add K.one (K.neg x1)) = K.one; lib_ring), (by show K.add x2 (K.add K.one (K.neg x2)) = K.one; lib_ring), trivial⟩

theorem ax2_ok : LibBernAxis.bernAx [4, 4, 4, 4] (.add (.add (.pow (.add (.mul (.v 0) (.v 1)) (.neg (.mul (.v 2) (.v 3)))) 4) (.c (1))) (.neg (.mul (.mul (.mul (.v 0) (.v 1)) (.v 2)) (.v 3)))) = true := by decide +kernel

theorem ax2 {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K) (x0 x1 x2 x3 : R)
    (h0 : O.le K.zero x0) (h0' : O.le x0 K.one) (h1 : O.le K.zero x1) (h1' : O.le x1 K.one) (h2 : O.le K.zero x2) (h2' : O.le x2 K.one) (h3 : O.le K.zero x3) (h3' : O.le x3 K.one) :
    O.le K.zero (LibPolyN.evalEN K [x0, x1, x2, x3] (.add (.add (.pow (.add (.mul (.v 0) (.v 1)) (.neg (.mul (.v 2) (.v 3)))) 4) (.c (1))) (.neg (.mul (.mul (.mul (.v 0) (.v 1)) (.v 2)) (.v 3))))) :=
  LibBernAxis.bernAx_sound K O [4, 4, 4, 4] _ ax2_ok [x0, x1, x2, x3, K.add K.one (K.neg x0), K.add K.one (K.neg x1), K.add K.one (K.neg x2), K.add K.one (K.neg x3)]
    ⟨h0, h1, h2, h3, LibIneqWrap.sub_nn_of_le K O _ _ h0', LibIneqWrap.sub_nn_of_le K O _ _ h1', LibIneqWrap.sub_nn_of_le K O _ _ h2', LibIneqWrap.sub_nn_of_le K O _ _ h3', trivial⟩
    ⟨(by show K.add x0 (K.add K.one (K.neg x0)) = K.one; lib_ring), (by show K.add x1 (K.add K.one (K.neg x1)) = K.one; lib_ring), (by show K.add x2 (K.add K.one (K.neg x2)) = K.one; lib_ring), (by show K.add x3 (K.add K.one (K.neg x3)) = K.one; lib_ring), trivial⟩

end LibBernAxisDemo

#print axioms LibBernAxisDemo.ax1
#print axioms LibBernAxisDemo.ax2

#print axioms LibBernAxisDemo.ax1_ok
#print axioms LibBernAxisDemo.ax2_ok
