/-
  bsd/SqClass.lean — T39 (goal G289e-6f): square classes supported on {−1, 2, 3, 73, 97} as bit vectors.
    fb p b            p if b, else 1
    cls s a b c d     (−1)^s · 2^a · 3^b · 73^c · 97^d
    fb_mul            fb p b · fb p b′ = fb p (b xor b′) · (fb p (b ∧ b′))²
    cls_mul           cls(β) · cls(β′) = cls(β xor β′) · (cls(β ∧ β′))²            (the class map is a homomorphism)
    cls_ne_zero       cls β ≠ 0
  Lean 4 core plus lib/IntRing.
-/
import lib.IntRing

namespace SqClass
open LibInt

def fb (p : Int) : Bool → Int
  | true => p
  | false => 1

def cls (s a b c d : Bool) : Int := fb (-1) s * fb 2 a * fb 3 b * fb 73 c * fb 97 d

theorem fb_mul (p : Int) : ∀ b b' : Bool, fb p b * fb p b' = fb p (xor b b') * (fb p (b && b') * fb p (b && b'))
  | true, true => by show p * p = 1 * (p * p); lib_int
  | true, false => by show p * 1 = p * (1 * 1); lib_int
  | false, true => by show 1 * p = p * (1 * 1); lib_int
  | false, false => by show (1 : Int) * 1 = 1 * (1 * 1); lib_int

theorem prod5 (A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Int) :
    A1 * A2 * A3 * A4 * A5 * (B1 * B2 * B3 * B4 * B5) = (A1 * B1) * (A2 * B2) * (A3 * B3) * (A4 * B4) * (A5 * B5) := by
  lib_int

theorem prod5sq (C1 C2 C3 C4 C5 D1 D2 D3 D4 D5 : Int) :
    (C1 * (D1 * D1)) * (C2 * (D2 * D2)) * (C3 * (D3 * D3)) * (C4 * (D4 * D4)) * (C5 * (D5 * D5))
      = (C1 * C2 * C3 * C4 * C5) * ((D1 * D2 * D3 * D4 * D5) * (D1 * D2 * D3 * D4 * D5)) := by
  lib_int

/-- **The class map is multiplicative modulo squares.** -/
theorem cls_mul (s a b c d s' a' b' c' d' : Bool) :
    cls s a b c d * cls s' a' b' c' d'
      = cls (xor s s') (xor a a') (xor b b') (xor c c') (xor d d')
        * (cls (s && s') (a && a') (b && b') (c && c') (d && d') * cls (s && s') (a && a') (b && b') (c && c') (d && d')) := by
  unfold cls
  rw [prod5, fb_mul (-1) s s', fb_mul 2 a a', fb_mul 3 b b', fb_mul 73 c c', fb_mul 97 d d', prod5sq]

theorem fb_ne_zero (p : Int) (hp : p ≠ 0) : ∀ b : Bool, fb p b ≠ 0
  | true => hp
  | false => fun h => Nat.noConfusion (Int.ofNat.inj h)

theorem mul_ne_zero' {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := fun h => by
  cases int_noZD x y h with
  | inl h1 => exact hx h1
  | inr h1 => exact hy h1

theorem cls_ne_zero (s a b c d : Bool) : cls s a b c d ≠ 0 := by
  unfold cls
  refine mul_ne_zero' (mul_ne_zero' (mul_ne_zero' (mul_ne_zero' ?_ ?_) ?_) ?_) ?_
  · exact fb_ne_zero (-1) (fun h => Int.noConfusion h) s
  · exact fb_ne_zero 2 (fun h => Nat.noConfusion (Int.ofNat.inj h)) a
  · exact fb_ne_zero 3 (fun h => Nat.noConfusion (Int.ofNat.inj h)) b
  · exact fb_ne_zero 73 (fun h => Nat.noConfusion (Int.ofNat.inj h)) c
  · exact fb_ne_zero 97 (fun h => Nat.noConfusion (Int.ofNat.inj h)) d

end SqClass

#print axioms SqClass.fb_mul
#print axioms SqClass.prod5
#print axioms SqClass.prod5sq
#print axioms SqClass.cls_mul
#print axioms SqClass.fb_ne_zero
#print axioms SqClass.mul_ne_zero'
#print axioms SqClass.cls_ne_zero
