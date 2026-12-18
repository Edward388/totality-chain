/-
  ym/VTailIIa — T45, W-pos, pair route, step e10, region IIa (5·w ≤ 2, w = Z^(2a), Z = 1 − x, 0 ≤ 100·x ≤ 1, a ≥ 31):
  the pair tail bracket 2·Alt_m + bd is nonnegative for m = 8 + n, with no Boole step:
    bd_eq      2⁸·bd = Z^(a²)·2⁸·bA                     (VTailAtom.tail_atom at m = 0, h8A = hsum(G; 0))
    s_nn       0 ≤ 2·Alt_{8+n}(G) + bA                  (VHeadIIa.head_IIa for Alt_8, VTailIIa1.tail_abs for the rest,
                                                        the coefficient bounds of VRemP with the d = 1 data VFarII.dat1)
    core       0 ≤ 2·Alt_{8+n}(h) + bd                  (VPairBoole.tail_gq, VAlt8.alt_shift8)
    tail_IIa   the same at m = 10a³ (VFarI.mF)
  Lean 4 core only, no axioms.
-/
import ym.VHeadIIa
import ym.VTailIIa1
import ym.VAlt8
import ym.VFarII
import ym.VTailPos

namespace VTailIIa

open YMChain LinkIntegral SU2Char VRemP

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- A = cA(U, V, M), M = a + xo -/
def Ac (Z : R) (a xo : Nat) : R :=
  VPairTheta2.cA K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4)) (a + xo)

/-- B = cB(U, V) -/
def Bc (Z : R) (a xo : Nat) : R :=
  VPairTheta2.cB K (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (4 * (a + xo) + 4))

/-- the boundary terms of the pair tail bracket -/
def bd (Z : R) (a xo : Nat) : R :=
  K.add (K.add (K.add (K.add (K.neg (VPairTheta.Ff K Z (a + xo) a))
        (K.mul (K.add (K.add (pwR K Z (2 * (a + xo) + 1)) (pwR K Z (2 * (a + xo) + 1))) (pwR K Z (2 * (a + xo) + 1)))
          (VPairTheta.Ff K Z ((a + xo) + 1) a)))
        (K.neg (K.mul (pwR K Z (2 * (a + xo) + 1)) (VPairTheta.Ff K Z ((a + xo) + 1) (a + 1)))))
        (K.neg (K.mul (K.add (pwR K Z (4 * (a + xo) + 4)) (pwR K Z (4 * (a + xo) + 4))) (VPairTheta.Ff K Z ((a + xo) + 2) a))))
        (K.mul (pwR K Z (4 * (a + xo) + 4)) (VPairTheta.Ff K Z ((a + xo) + 2) (a + 1)))

/-- the pair tail bracket 2·Alt_m + bd -/
def br (Z : R) (a xo m : Nat) : R :=
  K.add (K.mul (K.add K.one K.one) (BooleAlt.alt K (fun k => VThetaAB.hAB K Z (Ac K Z a xo) (Bc K Z a xo) (a + k)) m))
    (bd K Z a xo)

set_option maxHeartbeats 0 in
/-- **the boundary terms in the atoms** -/
theorem bd_eq (Z : R) (a xo : Nat) :
    K.mul (BooleAlt.two K 8) (bd K Z a xo) = K.mul (pwR K Z (a * a)) (K.mul (BooleAlt.two K 8) (VTailAtom.bA K Z a xo)) := by
  have ta : K.mul (BooleAlt.two K 8) (K.add (K.mul (K.add K.one K.one)
        (BooleAlt.alt K (fun k => VThetaAB.hAB K Z (Ac K Z a xo) (Bc K Z a xo) (a + k)) 0)) (bd K Z a xo))
      = K.mul (pwR K Z (a * a)) (K.add (K.mul (K.add K.one K.one)
          (K.add (K.add (VTailAtom.h8A K Z a xo)
              (K.neg (K.mul (AltSplit.sgn K 0) (VHead8.hsum K (VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a) 0))))
            (K.mul (AltSplit.sgn K 8) (BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a) 8) 0))))
        (K.mul (BooleAlt.two K 8) (VTailAtom.bA K Z a xo))) := VTailAtom.tail_atom K Z a xo 0
  have hh : VTailAtom.h8A K Z a xo = VHead8.hsum K (VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a) 0 := by
    rw [VHeadPow.hsum_pow K Z (Ac K Z a xo) (Bc K Z a xo) a 0]
    unfold Ac Bc VTailAtom.h8A
    rw [VH8Atom.h8_atom K Z a xo]
  have z0 : BooleAlt.alt K (fun k => VThetaAB.hAB K Z (Ac K Z a xo) (Bc K Z a xo) (a + k)) 0 = K.zero := rfl
  have z1 : BooleAlt.alt K (BooleAlt.dltK K (VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a) 8) 0 = K.zero := rfl
  have s0 : AltSplit.sgn K 0 = K.one := rfl
  rw [z0, z1, s0, ← hh] at ta
  generalize VTailAtom.h8A K Z a xo = h at ta
  generalize AltSplit.sgn K 8 = s at ta
  generalize BooleAlt.two K 8 = t at ta ⊢
  generalize VTailAtom.bA K Z a xo = b at ta ⊢
  generalize pwR K Z (a * a) = p at ta ⊢
  generalize bd K Z a xo = d at ta ⊢
  have e1 : K.mul t d = K.mul t (K.add (K.mul (K.add K.one K.one) K.zero) d) := by lib_ring
  have e2 : K.mul p (K.add (K.mul (K.add K.one K.one) (K.add (K.add h (K.neg (K.mul K.one h))) (K.mul s K.zero))) (K.mul t b))
      = K.mul p (K.mul t b) := by lib_ring
  rw [e1, ta, e2]

/-- the region IIa hypotheses -/
structure Reg (x : R) (a : Nat) : Prop where
  a31 : 31 ≤ a
  w5 : O.le (K.mul (cN K 5) (pwR K (K.add K.one (K.neg x)) (2 * a))) (cN K 2)
  x0 : O.le K.zero x
  x1 : O.le (K.mul (cN K 100) x) K.one
  xx : O.le x K.one

set_option maxHeartbeats 0 in
/-- **the bracket over the G terms** -/
theorem s_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x Z : R) (hz : Z = K.add K.one (K.neg x))
    (a xo n : Nat) (H : Reg K O x a) :
    O.le K.zero (K.add (K.mul (K.add K.one K.one) (BooleAlt.alt K (VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a) (8 + n)))
      (VTailAtom.bA K Z a xo)) := by
  have zs : LibRing.sub K K.one x = Z := by
    show K.add K.one (K.neg x) = Z
    rw [hz]
  have z0 : O.le K.zero Z := by rw [hz]; exact VRemI.z_nn K O x H.xx
  have z1 : O.le Z K.one := by rw [hz]; exact VRemI.z_le K O x H.x0
  have w5 : O.le (K.mul (cN K 5) (pwR K Z (2 * a))) (cN K 2) := by rw [hz]; exact H.w5
  have Hd := VHeadIIa.head_IIa K O h1 h10 x a xo H.a31 (by rw [zs]; exact w5) H.x0 H.x1 H.xx
  rw [zs] at Hd
  have Hd' : O.le K.zero (K.add (K.mul (cN K 27) (K.add (K.mul (cN K 256)
        (BooleAlt.alt K (VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a) 8)) (K.mul (cN K 128) (VTailAtom.bA K Z a xo))))
      (K.neg (K.mul (cN K 256) (K.mul (pwR K (pwR K Z (2 * a)) 8) (VHeadIIa.cc K Z a xo))))) := Hd
  have D := VFarII.dat1 K O h1 x H.x0 H.xx (a + xo)
  rw [← hz] at D
  have P0 := VRemP.p0_abs K O h1 h10 _ _ _ D a xo
  have P1 := VRemP.p1_abs K O h1 h10 _ _ _ D a
  have P2 := VRemP.p2_abs K O _ _ _ D
  rw [← VRemI.v_eq K Z (a + xo)] at P0 P1 P2
  have l1 := VHPart.le_sub K O _ _ z1
  have bB1 : O.le K.zero (VRemP.bB K K.one Z) := by
    unfold VRemP.bB
    exact HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ h1 h1) (HeatGoodL.add_nn K O _ _ l1 l1)
  have cx := B2Box.cN_nn K O h1 xo
  have ca := B2Box.cN_nn K O h1 a
  have c1 : O.le K.zero (K.mul (K.mul (cN K 2) (cN K a)) (VRemP.bB K K.one Z)) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) ca) bB1
  have bP0 : O.le K.zero (VRemP.bP K K.one Z a xo) := by
    unfold VRemP.bP
    exact HeatGoodL.add_nn K O _ _
      (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ cx cx)
        (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) ca) cx)) bB1)
      (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (B2Box.cN_nn K O h1 (a + xo)))
          (HeatGoodL.add_nn K O _ _ h1 (HeatGoodL.add_nn K O _ _ l1 l1)))
        (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ h1 h1) h1))
  have w0 := AreaLower.pw_nn K O Z z0 h1 (2 * a)
  have w1 := HeatClass.pw_le_one K O Z z0 z1 (2 * a)
  have T := VTailIIa1.tail_abs K O h1 _ _ _ _ _ _ (pwR K Z (2 * a)) Z w0 w1 w5 z0 z1 bP0 c1 bB1 P0 P1 P2 n
  have T1 : O.le (K.neg (K.mul (pwR K (pwR K Z (2 * a)) 8) (VHeadIIa.cc K Z a xo)))
      (K.mul (cN K 27) (BooleAlt.alt K (fun k => VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a (8 + k)) n)) := T.1
  have T2 := VHPart.le_sub K O _ _ T1
  have sum := HeatGoodL.add_nn K O _ _ Hd' (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 256) T2)
  have key : K.mul (cN K 3456) (K.add (K.mul (K.add K.one K.one)
        (BooleAlt.alt K (VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a) (8 + n))) (VTailAtom.bA K Z a xo))
      = K.add (K.add (K.mul (cN K 27) (K.add (K.mul (cN K 256)
          (BooleAlt.alt K (VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a) 8)) (K.mul (cN K 128) (VTailAtom.bA K Z a xo))))
        (K.neg (K.mul (cN K 256) (K.mul (pwR K (pwR K Z (2 * a)) 8) (VHeadIIa.cc K Z a xo)))))
        (K.mul (cN K 256) (K.add (K.mul (cN K 27)
          (BooleAlt.alt K (fun k => VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a (8 + k)) n))
          (K.neg (K.neg (K.mul (pwR K (pwR K Z (2 * a)) 8) (VHeadIIa.cc K Z a xo)))))) := by
    rw [VAlt8.alt_shift8 K (VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a) n]
    generalize BooleAlt.alt K (VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a) 8 = A8
    generalize BooleAlt.alt K (fun k => VPairBoole.Gq K Z (Ac K Z a xo) (Bc K Z a xo) a (8 + k)) n = tl
    generalize VTailAtom.bA K Z a xo = b
    generalize K.mul (pwR K (pwR K Z (2 * a)) 8) (VHeadIIa.cc K Z a xo) = c
    unfold SU2Char.cN
    ring_z
  rw [← key] at sum
  exact B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 3455) sum

set_option maxHeartbeats 0 in
/-- **the pair tail bracket on region IIa, m = 8 + n** -/
theorem core (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo n : Nat) (H : Reg K O x a) :
    O.le K.zero (br K (K.add K.one (K.neg x)) a xo (8 + n)) := by
  have S := s_nn K O h1 h10 x _ rfl a xo n H
  have z0 := VRemI.z_nn K O x H.xx
  have p0 := AreaLower.pw_nn K O _ z0 h1 (a * a)
  have tp : Pos K O (BooleAlt.two K 8) := R2aPos.pw_pos K O h1 h10 _ (VTailPos.two_pos K O h1 h10) 8
  have m := O.mul_nonneg _ _ p0 (O.mul_nonneg _ _ tp.1 S)
  have e : K.mul (BooleAlt.two K 8) (br K (K.add K.one (K.neg x)) a xo (8 + n))
      = K.mul (pwR K (K.add K.one (K.neg x)) (a * a)) (K.mul (BooleAlt.two K 8)
          (K.add (K.mul (K.add K.one K.one) (BooleAlt.alt K (VPairBoole.Gq K (K.add K.one (K.neg x))
            (Ac K (K.add K.one (K.neg x)) a xo) (Bc K (K.add K.one (K.neg x)) a xo) a) (8 + n)))
            (VTailAtom.bA K (K.add K.one (K.neg x)) a xo))) := by
    unfold br
    have d := bd_eq K (K.add K.one (K.neg x)) a xo
    rw [VPairBoole.tail_gq K (K.add K.one (K.neg x)) (Ac K (K.add K.one (K.neg x)) a xo) (Bc K (K.add K.one (K.neg x)) a xo) a (8 + n)]
    generalize BooleAlt.alt K (VPairBoole.Gq K (K.add K.one (K.neg x)) (Ac K (K.add K.one (K.neg x)) a xo)
      (Bc K (K.add K.one (K.neg x)) a xo) a) (8 + n) = g
    generalize BooleAlt.two K 8 = t at d ⊢
    generalize bd K (K.add K.one (K.neg x)) a xo = b at d ⊢
    generalize VTailAtom.bA K (K.add K.one (K.neg x)) a xo = c at d ⊢
    generalize pwR K (K.add K.one (K.neg x)) (a * a) = p at d ⊢
    have r : K.mul t (K.add (K.mul (K.add K.one K.one) (K.mul p g)) b)
        = K.add (K.mul (K.mul (K.add K.one K.one) (K.mul p g)) t) (K.mul t b) := by lib_ring
    rw [r, d]
    lib_ring
  rw [← e] at m
  exact B2Box.nn_cancel K O _ _ tp m

/-- 10a³ = 8 + n -/
theorem mF_eq (a : Nat) (ha : 31 ≤ a) : ∃ n, VFarI.mF a = 8 + n := by
  cases a with
  | zero => exact absurd ha (Nat.not_succ_le_zero 30)
  | succ b =>
    show ∃ n, VFarI.mF (b + 1) = 8 + n
    have e : VFarI.mF (b + 1) = ((b + 1) * (b + 1) * b + ((b + 1) * b + b) + 1) * 10 := rfl
    rw [e]
    generalize (b + 1) * (b + 1) * b + ((b + 1) * b + b) = f
    exact ⟨2 + f * 10, by lib_nat⟩

/-- **the pair tail bracket on region IIa at m = 10a³** -/
theorem tail_IIa (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (a xo : Nat) (H : Reg K O x a) :
    O.le K.zero (br K (K.add K.one (K.neg x)) a xo (VFarI.mF a)) := by
  have ⟨n, hn⟩ := mF_eq a H.a31
  rw [hn]
  exact core K O h1 h10 x a xo n H

end VTailIIa

#print axioms VTailIIa.bd_eq
#print axioms VTailIIa.s_nn
#print axioms VTailIIa.core
#print axioms VTailIIa.mF_eq
#print axioms VTailIIa.tail_IIa
