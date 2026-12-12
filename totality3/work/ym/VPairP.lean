/-
  ym/VPairP — T45, G56e-4b5f (a): the pair coefficients E0, E1, E2 of VPairDec from nine sparse-list certificates.
  With α = α_L, β = A_L(0), α′ = α_{L′}, β′ = A_{L′}(0), U = Z^{2S+1}·u, V = Z^{4S+4}·u² (u = Z^{2t} ∈ [0,1]),
  each E_i = P0 + u·P2 + u²·P4 (P2 carries Z^{2S+1}, P4 carries Z^{4S+4}); VQuadU needs 0 ≤ P0, 2P0 + P2, P0 + P2 + P4,
  and each of these is val of a list built from aterms / bterms by VSparseOps.  Lean 4 core only, no axioms.
-/
import ym.VPairDec
import ym.VQuadU
import ym.VSparseOps
import ym.VBeta

namespace VPairP

open DetChain LibRing PolyBox VSparse SU2Char VSparseOps

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

def lA (L n : Nat) : Ms := VAlpha.aterms L n (L + 1)
def lB (L n : Nat) : Ms := VBeta.bterms L n (L + 1)
/-- c·α + β as a list (A(c) when c = M²) -/
def lAc (L n c : Nat) : Ms := smul c (lA L n) ++ lB L n

/-- the three Bernstein lists of a quadratic P0 + u P2 + u² P4 with P2 = Z^{s2}(Q − R0), P4 = −Z^{s4} Q4 -/
def b0 (P0 : Ms) (n : Nat) : Ms := reshape n P0
def b1 (P0 Q R0 : Ms) (s2 n : Nat) : Ms := reshape n (smul 2 P0 ++ shift s2 (Q ++ neg R0))
def b2 (P0 Q R0 Q4 : Ms) (s2 s4 n : Nat) : Ms := reshape n (P0 ++ shift s2 (Q ++ neg R0) ++ neg (shift s4 Q4))

theorem val_b1 (Z : R) (P0 Q R0 : Ms) (s2 n : Nat) :
    val K Z K.one (b1 P0 Q R0 s2 n) = K.add (K.add (val K Z K.one P0) (val K Z K.one P0))
      (K.mul (pw K Z s2) (K.add (val K Z K.one Q) (K.neg (val K Z K.one R0)))) := by
  unfold b1
  rw [val_reshape, VXL.val_app, val_smul, val_shift, VXL.val_app, val_neg]
  have c2 : cN K 2 = K.add K.one K.one := by show K.add K.one (K.add K.one K.zero) = _; lib_ring
  rw [c2]
  generalize val K Z K.one P0 = p
  lib_ring

theorem val_b2 (Z : R) (P0 Q R0 Q4 : Ms) (s2 s4 n : Nat) :
    val K Z K.one (b2 P0 Q R0 Q4 s2 s4 n) = K.add (K.add (val K Z K.one P0)
      (K.mul (pw K Z s2) (K.add (val K Z K.one Q) (K.neg (val K Z K.one R0)))))
      (K.neg (K.mul (pw K Z s4) (val K Z K.one Q4))) := by
  unfold b2
  rw [val_reshape, VXL.val_app, VXL.val_app, val_shift, VXL.val_app, val_neg, val_neg, val_shift]

/-- **one pair coefficient**: P0 + u·Z^{s2}(Q − R0) − u²·Z^{s4}·Q4 ≥ 0 from the three list certificates -/
theorem coef_nn (Z u : R) (P0 Q R0 Q4 : Ms) (s2 s4 n : Nat) (hu0 : O.le K.zero u) (hu1 : O.le u K.one)
    (h0 : O.le K.zero (val K Z K.one (b0 P0 n)))
    (h1 : O.le K.zero (val K Z K.one (b1 P0 Q R0 s2 n)))
    (h2 : O.le K.zero (val K Z K.one (b2 P0 Q R0 Q4 s2 s4 n))) :
    O.le K.zero (K.add (K.add (val K Z K.one P0)
      (K.mul u (K.mul (pw K Z s2) (K.add (val K Z K.one Q) (K.neg (val K Z K.one R0))))))
      (K.mul (K.mul u u) (K.neg (K.mul (pw K Z s4) (val K Z K.one Q4))))) := by
  unfold b0 at h0
  rw [val_reshape] at h0
  rw [val_b1] at h1
  rw [val_b2] at h2
  exact VQuadU.quad_nn K O u _ _ _ hu0 hu1 h0 h1 h2

end VPairP

#print axioms VPairP.val_b1
#print axioms VPairP.val_b2
#print axioms VPairP.coef_nn
