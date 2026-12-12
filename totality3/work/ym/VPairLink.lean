/-
  ym/VPairLink — T45, G56e-4b5f (a): the paired decrease E(S + t) ≥ 0 from the nine list certificates of VPairP.
  With a = val (lA L), b = val (lB L), a′ = val (lA L′), b′ = val (lB L′), U = Z^{2S+1}·u, V = Z^{4S+4}·u²:
  each of E0, E1, E2 is one VPairP.coef_nn instance, and VPairDec.pair_nn adds them up.
  Lean 4 core only, no axioms.
-/
import ym.VPairP
import ym.SU2CharExp

namespace VPairLink

open DetChain LibRing PolyBox VSparse SU2Char VSparseOps VPairP

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

theorem val_lAc (Z : R) (L n c : Nat) :
    val K Z K.one (lAc L n c) = K.add (K.mul (cN K c) (val K Z K.one (lA L n))) (val K Z K.one (lB L n)) := by
  unfold lAc
  rw [VXL.val_app, val_smul]

/-- the three E-coefficient certificates, packaged -/
structure Certs (Z : R) (L L' n S : Nat) : Prop where
  c20 : O.le K.zero (val K Z K.one (b0 (lA L n) n))
  c21 : O.le K.zero (val K Z K.one (b1 (lA L n) (lA L' n) (lA L n) (2 * S + 1) n))
  c22 : O.le K.zero (val K Z K.one (b2 (lA L n) (lA L' n) (lA L n) (lA L' n) (2 * S + 1) (4 * S + 4) n))
  c10 : O.le K.zero (val K Z K.one (b0 (smul (2 * S) (lA L n)) n))
  c11 : O.le K.zero (val K Z K.one (b1 (smul (2 * S) (lA L n)) (smul (2 * (S + 1)) (lA L' n))
          (smul (2 * (S + 1)) (lA L n)) (2 * S + 1) n))
  c12 : O.le K.zero (val K Z K.one (b2 (smul (2 * S) (lA L n)) (smul (2 * (S + 1)) (lA L' n))
          (smul (2 * (S + 1)) (lA L n)) (smul (2 * (S + 2)) (lA L' n)) (2 * S + 1) (4 * S + 4) n))
  c00 : O.le K.zero (val K Z K.one (b0 (lAc L n (S * S)) n))
  c01 : O.le K.zero (val K Z K.one (b1 (lAc L n (S * S)) (lAc L' n ((S + 1) * (S + 1)))
          (lAc L n ((S + 1) * (S + 1))) (2 * S + 1) n))
  c02 : O.le K.zero (val K Z K.one (b2 (lAc L n (S * S)) (lAc L' n ((S + 1) * (S + 1)))
          (lAc L n ((S + 1) * (S + 1))) (lAc L' n ((S + 2) * (S + 2))) (2 * S + 1) (4 * S + 4) n))

theorem pair_lists (Z u : R) (L L' n S t : Nat) (h1 : O.le K.zero K.one)
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (C : Certs K O Z L L' n S) :
    O.le K.zero (VPairDec.E K (val K Z K.one (lA L n)) (val K Z K.one (lB L n))
      (val K Z K.one (lA L' n)) (val K Z K.one (lB L' n))
      (K.mul (pw K Z (2 * S + 1)) u) (K.mul (pw K Z (4 * S + 4)) (K.mul u u)) (S + t)) := by
  apply VPairDec.pair_nn K O _ _ _ _ _ _ S t h1
  · have c := coef_nn K O Z u _ _ _ _ _ _ n hu0 hu1 C.c00 C.c01 C.c02
    rw [val_lAc, val_lAc, val_lAc, val_lAc, SU2CharExp.cN_mul K S S, SU2CharExp.cN_mul K (S + 1) (S + 1),
      SU2CharExp.cN_mul K (S + 2) (S + 2)] at c
    refine O.le_trans _ _ _ c (N0Close.le_eq K O _ _ ?_)
    unfold VPairDec.E0 VPairDec.E VCond.A
    generalize val K Z K.one (lA L n) = a; generalize val K Z K.one (lB L n) = b
    generalize val K Z K.one (lA L' n) = a'; generalize val K Z K.one (lB L' n) = b'
    generalize pw K Z (2 * S + 1) = p; generalize pw K Z (4 * S + 4) = q
    generalize cN K S = s; generalize cN K (S + 1) = s1; generalize cN K (S + 2) = s2
    lib_ring
  · have c := coef_nn K O Z u _ _ _ _ _ _ n hu0 hu1 C.c10 C.c11 C.c12
    rw [val_smul, val_smul, val_smul, val_smul] at c
    refine O.le_trans _ _ _ c (N0Close.le_eq K O _ _ ?_)
    unfold VPairDec.E1
    generalize val K Z K.one (lA L n) = a; generalize val K Z K.one (lA L' n) = a'
    generalize pw K Z (2 * S + 1) = p; generalize pw K Z (4 * S + 4) = q
    generalize cN K (2 * S) = s; generalize cN K (2 * (S + 1)) = s1; generalize cN K (2 * (S + 2)) = s2
    lib_ring
  · have c := coef_nn K O Z u _ _ _ _ _ _ n hu0 hu1 C.c20 C.c21 C.c22
    refine O.le_trans _ _ _ c (N0Close.le_eq K O _ _ ?_)
    unfold VPairDec.E2
    generalize val K Z K.one (lA L n) = a; generalize val K Z K.one (lA L' n) = a'
    generalize pw K Z (2 * S + 1) = p; generalize pw K Z (4 * S + 4) = q
    lib_ring

end VPairLink

#print axioms VPairLink.val_lAc
#print axioms VPairLink.pair_lists
