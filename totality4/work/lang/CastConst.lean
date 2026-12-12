/-
  lang/CastConst — T49 (O3') (i'): **equal images in ℤ/(M+1) ⇒ integers differ by a multiple of M + 1**.
    cast_eq    castZ x = castZ y in ℤ/(M+1) ⇒ x = y + (M + 1)·q      (IntCast.castZ_add, HasseDavenport.castZ_zero_dvd)
  Used to turn RootsConst (coefficients of W constant mod p^k) into W(b) = W(b₀) + p^k·u(b).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.HasseDavenport
import lib.IntRing
import lib.RingTac

namespace CastConst

open ZMod LibRing

theorem cast_eq (M : Nat) (x y : Int) (h : castZ (ring M) x = castZ (ring M) y) :
    ∃ q : Int, x = y + Int.ofNat (M + 1) * q := by
  have ha := IntCast.castZ_add (ring M) (x - y) y
  rw [show x - y + y = x by lib_int, h] at ha
  have h0 : castZ (ring M) (x - y) = (ring M).zero := by
    calc castZ (ring M) (x - y)
        = (ring M).add ((ring M).add (castZ (ring M) (x - y)) (castZ (ring M) y)) ((ring M).neg (castZ (ring M) y)) := by
          lib_ring
      _ = (ring M).add (castZ (ring M) y) ((ring M).neg (castZ (ring M) y)) := by rw [← ha]
      _ = (ring M).zero := by lib_ring
  obtain ⟨q, hq⟩ := HasseDavenport.castZ_zero_dvd M (x - y) h0
  exact ⟨q, by calc x = (x - y) + y := by lib_int
    _ = Int.ofNat (M + 1) * q + y := by rw [hq]
    _ = y + Int.ofNat (M + 1) * q := by lib_int⟩

end CastConst

#print axioms CastConst.cast_eq
