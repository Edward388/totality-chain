/-
  lang/FacInit — the starting state of the iterated Hensel lifting from a discriminant-controlled factorization
  (LGL P2d-0, T4, Tr23f-3f, K4). In polRing over a ring with a zero test, let
      h = G1 G2 + M e     (G1 = g1 ++ [1]),        G1 U + G2 V = D + M W        (lang/FacBez),
  with D = c w, M = c (Q (c l)) (Q = 1 · l^0 for the first step), and an inverse of w modulo l: w′ w + k l = 1.
  Then the state (g1, G2, e, 0, d) with d = −k + (c Q) w′ W satisfies the invariant HenselIter.Inv for the Bézout
  pair (w′ U, w′ V), the constant c and the scale Q (fac_init): from precision c² l (= ℓ^(2δ+1) for c = ℓ^δ, l = ℓ)
  the factorization lifts ℓ-adically, the first factor keeping its degree.
    init_alg, fac_init
  Lean 4 core plus lang/HenselIter and lang/CompHom; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselIter
import lang.CompHom

namespace FacInit

open DetChain LibRing
open Found.Mot60 (ZTest PolT mk polRing)
open HenselDeg (mk_cmul)

/-- the Bézout identity rescaled by w′, as a ring identity. -/
theorem init_alg {S : Type} (K : CRing S) (G1 G2 U V W C Cw Cw' Ck Cl CQ Dc M : S)
    (hD : Dc = K.mul C Cw) (hM : M = K.mul C (K.mul CQ (K.mul C Cl)))
    (hw : K.add (K.mul Cw' Cw) (K.mul Ck Cl) = K.one)
    (hb : K.add (K.mul G1 U) (K.mul G2 V) = K.add Dc (K.mul M W)) :
    K.add (K.mul (K.mul Cw' U) G1) (K.mul (K.mul Cw' V) G2)
      = K.add C (K.add (K.mul (K.mul C Cl) (K.add (K.neg Ck) (K.mul (K.mul C CQ) (K.mul Cw' W))))
        (K.mul K.zero K.zero)) := by
  calc _ = K.mul Cw' (K.add (K.mul G1 U) (K.mul G2 V)) := by lib_ring
    _ = K.mul Cw' (K.add Dc (K.mul M W)) := by rw [hb]
    _ = K.add (K.mul C (K.add (K.mul Cw' Cw) (K.mul Ck Cl))) (K.add (K.mul (K.mul C Cl) (K.neg Ck))
          (K.mul Cw' (K.mul M W))) := by rw [hD]; lib_ring
    _ = _ := by rw [hw, hM]; lib_ring

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- **the starting invariant** of HenselIter. -/
theorem fac_init (h g1 : List R) (r : Nat) (G2 e U V W : PolT K Z) (c w w' k l Q : R) (hr : g1.length = r)
    (hh : mk K Z h = (polRing K Z).add ((polRing K Z).mul (mk K Z (g1 ++ [K.one])) G2)
      ((polRing K Z).mul (mk K Z [K.mul c (K.mul Q (K.mul c l))]) e))
    (hw : K.add (K.mul w' w) (K.mul k l) = K.one)
    (hb : (polRing K Z).add ((polRing K Z).mul (mk K Z (g1 ++ [K.one])) U) ((polRing K Z).mul G2 V)
      = (polRing K Z).add (mk K Z [K.mul c w]) ((polRing K Z).mul (mk K Z [K.mul c (K.mul Q (K.mul c l))]) W)) :
    HenselIter.Inv K Z h r ((polRing K Z).mul (mk K Z [w']) U) ((polRing K Z).mul (mk K Z [w']) V)
      (polRing K Z).zero c l K.zero Q
      (g1, G2, e, (polRing K Z).zero,
        (polRing K Z).add ((polRing K Z).neg (mk K Z [k])) ((polRing K Z).mul (mk K Z [K.mul c Q])
          ((polRing K Z).mul (mk K Z [w']) W))) := by
  have hz : mk K Z [K.zero] = (polRing K Z).zero := CompHom.zero_single K Z
  refine ⟨?_, ?_, hr⟩
  · show mk K Z h = (polRing K Z).add ((polRing K Z).mul (mk K Z (g1 ++ [K.one])) G2)
      ((polRing K Z).add ((polRing K Z).mul (mk K Z [K.mul c (K.mul Q (K.mul c l))]) e)
        ((polRing K Z).mul (mk K Z [K.zero]) (polRing K Z).zero))
    rw [hh, hz]
    lib_ring
  · show (polRing K Z).add ((polRing K Z).mul ((polRing K Z).mul (mk K Z [w']) U) (mk K Z (g1 ++ [K.one])))
        ((polRing K Z).mul ((polRing K Z).mul (mk K Z [w']) V) G2)
      = (polRing K Z).add (mk K Z [c]) ((polRing K Z).add ((polRing K Z).mul (mk K Z [K.mul c l])
          ((polRing K Z).add ((polRing K Z).neg (mk K Z [k])) ((polRing K Z).mul (mk K Z [K.mul c Q])
            ((polRing K Z).mul (mk K Z [w']) W))))
        ((polRing K Z).mul (mk K Z [K.zero]) (polRing K Z).zero))
    rw [hz, mk_cmul K Z c l, mk_cmul K Z c Q]
    have hw' : (polRing K Z).add ((polRing K Z).mul (mk K Z [w']) (mk K Z [w])) ((polRing K Z).mul (mk K Z [k]) (mk K Z [l]))
        = (polRing K Z).one := by
      rw [← mk_cmul, ← mk_cmul, ← CompHom.single_add K Z]
      exact congrArg (fun x => mk K Z [x]) hw
    have key := init_alg (polRing K Z) (mk K Z (g1 ++ [K.one])) G2 U V W (mk K Z [c]) (mk K Z [w]) (mk K Z [w'])
      (mk K Z [k]) (mk K Z [l]) (mk K Z [Q]) (mk K Z [K.mul c w]) (mk K Z [K.mul c (K.mul Q (K.mul c l))])
      (mk_cmul K Z c w)
      (by rw [mk_cmul K Z c (K.mul Q (K.mul c l)), mk_cmul K Z Q (K.mul c l), mk_cmul K Z c l]) hw' hb
    exact key.trans (by lib_ring)

end

end FacInit

#print axioms FacInit.init_alg
#print axioms FacInit.fac_init
