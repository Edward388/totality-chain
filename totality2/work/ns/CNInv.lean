/-
  ns/CNInv.lean — T37 goal NS-CN1c-9e4j (3q1) (the CN step keeps the data conditions): the next state
  aNext a s = 2 s - a keeps the three conditions of ns/CNOne.cn_one on the datum when the midpoint field s has them:
  zero off the box, real (v(-k) = conj v(k)) and divergence free on the box. With s = sfield (bE (HB R)) c n
  (ns/HalfGB.hs_half, hR_half, hdiv_half) every state of a run from good data is good data again.
    cx_ext       a Cx is fixed by its two parts
    kdot_next    k . (2 X - Y) = 0 when k . X = k . Y = 0
    next_box, next_real, next_div    the three conditions for aNext
    next_half    the three conditions for the CN step on the half-box basis
  Lean 4 core plus ns/MfieldReal, ns/Nonlin2. Proofs by hand.
-/
import ns.MfieldReal
import ns.Nonlin2

namespace CNInv
open LibRat LibRing GalerkinQ GalerkinCN FlatV CNZero HalfE HalfGram HalfGB NonlinReal DualSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem cx_ext (a b : Cx) (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a with
  | mk r i =>
    cases b with
    | mk r' i' =>
      cases h1
      cases h2
      rfl

/-- **k . (2 X - Y) = 0** when k . X = k . Y = 0. -/
theorem kdot_next (k : K3) (X Y : V) (hX : kdot k X = cz) (hY : kdot k Y = cz) :
    kdot k (vadd (vsc (qI 2) X) (vneg Y)) = cz := by
  have xr : A (A (M (qI k.1) X.x.re) (M (qI k.2.1) X.y.re)) (M (qI k.2.2) X.z.re) = ratR.zero := congrArg Cx.re hX
  have xi : A (A (M (qI k.1) X.x.im) (M (qI k.2.1) X.y.im)) (M (qI k.2.2) X.z.im) = ratR.zero := congrArg Cx.im hX
  have yr : A (A (M (qI k.1) Y.x.re) (M (qI k.2.1) Y.y.re)) (M (qI k.2.2) Y.z.re) = ratR.zero := congrArg Cx.re hY
  have yi : A (A (M (qI k.1) Y.x.im) (M (qI k.2.1) Y.y.im)) (M (qI k.2.2) Y.z.im) = ratR.zero := congrArg Cx.im hY
  apply cx_ext
  · show A (A (M (qI k.1) (A (M (qI 2) X.x.re) (M (N ratR.one) Y.x.re)))
        (M (qI k.2.1) (A (M (qI 2) X.y.re) (M (N ratR.one) Y.y.re))))
        (M (qI k.2.2) (A (M (qI 2) X.z.re) (M (N ratR.one) Y.z.re))) = ratR.zero
    calc _ = A (M (qI 2) (A (A (M (qI k.1) X.x.re) (M (qI k.2.1) X.y.re)) (M (qI k.2.2) X.z.re)))
          (N (A (A (M (qI k.1) Y.x.re) (M (qI k.2.1) Y.y.re)) (M (qI k.2.2) Y.z.re))) := by lib_ring
      _ = ratR.zero := by rw [xr, yr]; lib_ring
  · show A (A (M (qI k.1) (A (M (qI 2) X.x.im) (M (N ratR.one) Y.x.im)))
        (M (qI k.2.1) (A (M (qI 2) X.y.im) (M (N ratR.one) Y.y.im))))
        (M (qI k.2.2) (A (M (qI 2) X.z.im) (M (N ratR.one) Y.z.im))) = ratR.zero
    calc _ = A (M (qI 2) (A (A (M (qI k.1) X.x.im) (M (qI k.2.1) X.y.im)) (M (qI k.2.2) X.z.im)))
          (N (A (A (M (qI k.1) Y.x.im) (M (qI k.2.1) Y.y.im)) (M (qI k.2.2) Y.z.im))) := by lib_ring
      _ = ratR.zero := by rw [xi, yi]; lib_ring

theorem zz0 : A (M (qI 2) ratR.zero) (M (N ratR.one) ratR.zero) = ratR.zero := by lib_ring

/-- **Zero off the box.** -/
theorem next_box (a s : K3 → V) (k : K3) (ha : a k = vz) (hs : s k = vz) : aNext a s k = vz := by
  show vadd (vsc (qI 2) (s k)) (vneg (a k)) = vz
  rw [ha, hs]
  exact v_ext _ _ zz0 zz0 zz0 zz0 zz0 zz0

/-- **Real.** -/
theorem next_real (a s : K3 → V) (k : K3) (ha : vconj (a k) = a (kneg k)) (hs : vconj (s k) = s (kneg k)) :
    vconj (aNext a s k) = aNext a s (kneg k) := by
  show vconj (vadd (vsc (qI 2) (s k)) (vneg (a k))) = vadd (vsc (qI 2) (s (kneg k))) (vneg (a (kneg k)))
  rw [MfieldReal.vconj_vadd, MfieldReal.vconj_vsc, vconj_vneg, ha, hs]

/-- **Divergence free.** -/
theorem next_div (a s : K3 → V) (k : K3) (ha : kdot k (a k) = cz) (hs : kdot k (s k) = cz) :
    kdot k (aNext a s k) = cz :=
  kdot_next k (s k) (a k) hs ha

/-- **The CN step on the half-box basis keeps good data good.** -/
theorem next_half (R : Nat) (c : Nat → Q) (a : K3 → V)
    (ha : ∀ k, inBox R k = false → a k = vz)
    (haR : ∀ k, vconj (a k) = a (kneg k)) (haD : ∀ k, inBox R k = true → kdot k (a k) = cz) :
    (∀ k, inBox R k = false → aNext a (sfield (bE (HB R)) c (nb (HB R))) k = vz) ∧
    (∀ k, vconj (aNext a (sfield (bE (HB R)) c (nb (HB R))) k) = aNext a (sfield (bE (HB R)) c (nb (HB R))) (kneg k)) ∧
    (∀ k, inBox R k = true → kdot k (aNext a (sfield (bE (HB R)) c (nb (HB R))) k) = cz) :=
  ⟨fun k hk => next_box _ _ k (ha k hk) (hs_half R _ c k hk),
   fun k => next_real _ _ k (haR k) (hR_half R _ c k),
   fun k hk => next_div _ _ k (haD k hk) (hdiv_half R _ c k)⟩

end CNInv

#print axioms CNInv.cx_ext
#print axioms CNInv.kdot_next
#print axioms CNInv.zz0
#print axioms CNInv.next_box
#print axioms CNInv.next_real
#print axioms CNInv.next_div
#print axioms CNInv.next_half
