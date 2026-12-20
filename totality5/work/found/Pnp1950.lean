/-
  T330 piece 1950. found/Pnp1950 -- the skip check over all registers SkAllAt (Pnp1543) from one instruction list
  (route (a)-2, concrete checker H10-k): register r is the skip record list SkRegEL (Pnp1934) held at o + D * r and
  ending at o + D * (r + 1); every record has length D (hypothesis hD).

  skE, skE_len, SkAllL, SkAllAt_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1934
import found.Pnp1932

namespace Found.Pnp1950

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1932 (famL fam_at)

/-- Register r, held at x and ending at x + D. -/
def skE (k R Nn D : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool) (x r : Nat) : List IIns :=
  Found.Pnp1934.SkRegEL x (x + D) k R Nn (ps0 r) (ps1 r) (ps2 r) (ps3 r)

theorem skE_len (k R Nn D : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool)
    (hD : forall r, 2 * (ps0 r).length + 2 * (ps1 r).length + 2 * (ps2 r).length + (ps3 r).length + 631 = D)
    (x r : Nat) : (skE k R Nn D ps0 ps1 ps2 ps3 x r).length = D := by
  unfold skE
  rewrite [Found.Pnp1934.SkRegEL_len]
  exact hD r

/-- The K register records as one list. -/
def SkAllL (o k R Nn D K : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool) : List IIns :=
  famL (skE k R Nn D ps0 ps1 ps2 ps3) o D K

theorem SkAllAt_of_code (q : List IIns) (o k R Nn D K : Nat) (ps0 ps1 ps2 ps3 : Nat -> List Bool)
    (hD : forall r, 2 * (ps0 r).length + 2 * (ps1 r).length + 2 * (ps2 r).length + (ps3 r).length + 631 = D)
    (h : CodeAt q o (SkAllL o k R Nn D K ps0 ps1 ps2 ps3)) :
    Found.Pnp1543.SkAllAt q o D k R Nn K ps0 ps1 ps2 ps3 := fun r hr => by
  have t := fam_at q (skE k R Nn D ps0 ps1 ps2 ps3) o D K (skE_len k R Nn D ps0 ps1 ps2 ps3 hD) h r hr
  have u := Found.Pnp1934.SkRegE_of_code q (o + D * r) (o + D * r + D) k R Nn (ps0 r) (ps1 r) (ps2 r) (ps3 r) t
  have eq : o + D * r + D = o + D * (r + 1) := Nat.add_assoc o (D * r) D
  rewrite [eq] at u
  exact u

end Found.Pnp1950

#print axioms Found.Pnp1950.skE
#print axioms Found.Pnp1950.skE_len
#print axioms Found.Pnp1950.SkAllL
#print axioms Found.Pnp1950.SkAllAt_of_code
