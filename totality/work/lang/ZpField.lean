/-
  lang/ZpField — ℤ/p (p = j + 2 prime, lang/ZMod) as a field with a zero test and inverses x^(p−2), in the form
  ResEuclid.FieldT, so that the extended Euclidean algorithm runs over 𝔽_p[x] (TowerExists step T1, coefficients
  of the residue field). An instance over 𝔽_7 type-checks the Bezout identity of the algorithm.
    isz, zIsZ           the zero test on ℤ/p (by the value)
    zIsZ_sound, zIsZ_zero
    zpField j hpr       the FieldT of ℤ/(j+2)
    ex7_bezout          the Bezout identity of the example (an instance of xg_bezout)
  Lean 4 core plus lang/ZMod and lang/ResEuclid; proofs by hand, no axioms.
-/
import lang.ZMod
import lang.ResEuclid

namespace ZpField

open DetChain FTAChain ZMod

/-- the zero test on values. -/
def isz : Nat → Bool
  | 0 => true
  | _ + 1 => false

/-- the zero test on ℤ/p. -/
def zIsZ (m : Nat) (x : Zp m) : Bool := isz x.val

theorem zIsZ_sound (m : Nat) (x : Zp m) (h : zIsZ m x = true) : x = (ring m).zero := by
  apply Subtype.ext
  show x.val = md m 0
  cases e : x.val with
  | zero => rfl
  | succ n =>
    have h' : isz x.val = true := h
    rw [e] at h'
    exact nomatch h'

theorem zIsZ_zero (m : Nat) : zIsZ m (ring m).zero = true := rfl

/-- the zero test as a ZTest. -/
def zTest (m : Nat) : Found.Mot60.ZTest (ring m) where
  isZ := zIsZ m
  sound := zIsZ_sound m
  zero := zIsZ_zero m

/-- **ℤ/p as a field**: inverse x^(p−2). -/
def zpField (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) : ResEuclid.FieldT (ring (j + 1)) where
  Z := zTest (j + 1)
  inv := fun x => Frobenius.pw (ring (j + 1)) x j
  inv_mul := fun x hx => inv_exists j hpr x (fun h => by
    have h0 : zIsZ (j + 1) x = true := by rw [h]; rfl
    have h1 : zIsZ (j + 1) x = false := hx
    rw [h0] at h1
    exact nomatch h1)

/-- the element n of ℤ/7. -/
abbrev z7 (n : Nat) : Zp 6 := mk 6 n

/-- the Bezout identity of the example. -/
theorem ex7_bezout (hpr : ∀ d, Dv d (5 + 1 + 1) → d = 1 ∨ d = 5 + 1 + 1) :
    (Found.Mot60.polRing (ring 6) (zTest 6)).add
      ((Found.Mot60.polRing (ring 6) (zTest 6)).mul
        (ResEuclid.xg (ring 6) (zpField 5 hpr) 3 [z7 2, z7 4, z7 1] [z7 3, z7 3, z7 1]).1
        (Found.Mot60.mk (ring 6) (zTest 6) [z7 2, z7 4, z7 1]))
      ((Found.Mot60.polRing (ring 6) (zTest 6)).mul
        (ResEuclid.xg (ring 6) (zpField 5 hpr) 3 [z7 2, z7 4, z7 1] [z7 3, z7 3, z7 1]).2.1
        (Found.Mot60.mk (ring 6) (zTest 6) [z7 3, z7 3, z7 1]))
      = (ResEuclid.xg (ring 6) (zpField 5 hpr) 3 [z7 2, z7 4, z7 1] [z7 3, z7 3, z7 1]).2.2 :=
  ResEuclid.xg_bezout (ring 6) (zpField 5 hpr) 3 _ _

end ZpField

#print axioms ZpField.zIsZ_sound
#print axioms ZpField.zIsZ_zero
#print axioms ZpField.zTest
#print axioms ZpField.zpField
#print axioms ZpField.ex7_bezout
