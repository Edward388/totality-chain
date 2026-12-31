/-
  lib/acc/AccGipDiffRows.lean — T46 shared library, P vs NP cell 5' (round 1572, route F1 step 5b). The GIP of the
  differences in row-list form. dl x0 x1 K q m lists the bits x0 xor x1 of row q at positions below m (last position
  first) and dT x0 x1 K r lists those rows of length K+1 for the rows below r. Then
    andL (dl x0 x1 K q m) = andD (bq x0 x1 K q) m          (and_dl)
    gipD x0 x1 K r = gipT (dT x0 x1 K r)                     (gipD_rows)
  so the cube sign sgn (gipD x0 x1 K r) of cube_sign (AccCubeSign) is the GIP sign of an r-tuple of (K+1)-bit rows,
  the object counted by gip_bias (AccGipBias).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCubeSign
namespace LibAccGipDiffRows
set_option autoImplicit false
open LibAccGipCube (bq andD gipD)
open LibAccGipBias (andL gipT)

/-- the difference bits of row q below position m, last position first. -/
def dl (x0 x1 : Nat → Bool) (K q : Nat) : Nat → List Bool
  | 0 => []
  | m + 1 => xor (x0 ((K + 1) * q + m)) (x1 ((K + 1) * q + m)) :: dl x0 x1 K q m

/-- the difference rows below r, last row first. -/
def dT (x0 x1 : Nat → Bool) (K : Nat) : Nat → List (List Bool)
  | 0 => []
  | r + 1 => dl x0 x1 K r (K + 1) :: dT x0 x1 K r

theorem and_dl (x0 x1 : Nat → Bool) (K q : Nat) : ∀ m, andL (dl x0 x1 K q m) = andD (bq x0 x1 K q) m
  | 0 => rfl
  | m + 1 => by
    show (xor (x0 ((K + 1) * q + m)) (x1 ((K + 1) * q + m)) && andL (dl x0 x1 K q m))
      = (andD (bq x0 x1 K q) m && xor (x0 ((K + 1) * q + m)) (x1 ((K + 1) * q + m)))
    rw [and_dl x0 x1 K q m]
    cases andD (bq x0 x1 K q) m <;> cases xor (x0 ((K + 1) * q + m)) (x1 ((K + 1) * q + m)) <;> rfl

/-- **gipD_rows**: the GIP of the differences is the GIP of the difference rows. -/
theorem gipD_rows (x0 x1 : Nat → Bool) (K : Nat) : ∀ r, gipD x0 x1 K r = gipT (dT x0 x1 K r)
  | 0 => rfl
  | r + 1 => by
    show xor (gipD x0 x1 K r) (andD (bq x0 x1 K r) (K + 1)) = xor (andL (dl x0 x1 K r (K + 1))) (gipT (dT x0 x1 K r))
    rw [gipD_rows x0 x1 K r, and_dl]
    cases gipT (dT x0 x1 K r) <;> cases andD (bq x0 x1 K r) (K + 1) <;> rfl

end LibAccGipDiffRows

#print axioms LibAccGipDiffRows.and_dl
#print axioms LibAccGipDiffRows.gipD_rows
