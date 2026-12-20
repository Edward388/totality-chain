/-
  T330 piece 1947. found/Pnp1947 -- the zero-test skip Sk1ZT (Pnp1667) from one instruction list (route (a)-2,
  concrete checker H10-k): the generated Sk1ZZ list (Pnp1946) with its fail exit at the eight clears, the eight
  clears of R + 6 .. R + 13 (layout Pnp1925) and the SkAAt list (layout Pnp1927).

  Sk1ZTL, Sk1ZTL_len, Sk1ZT_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1946
import found.Pnp1667
import found.Pnp1925
import lib.Semi

namespace Found.Pnp1947

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1921 (CodeAt)

/-- The zero-test skip as one list. -/
def Sk1ZTL (o : Nat) (R : Nat) (Y : Nat) (Nn : Nat) : List IIns :=
  Found.Pnp1946.Sk1ZZL o R Y (o + 117) ++
    (Found.Pnp1925.ClrsAtL (o + 117) (fun j => R + 6 + j) 8 ++ Found.Pnp1927.SkAAtL (o + 125) R Y Nn)

theorem len_SkAAt (o R Y Nn : Nat) : (Found.Pnp1927.SkAAtL o R Y Nn).length = 73 := rfl

theorem Sk1ZTL_len (o : Nat) (R : Nat) (Y : Nat) (Nn : Nat) : (Sk1ZTL o R Y Nn).length = 198 := by
  unfold Sk1ZTL
  rewrite [Found.Pnp668.len_app, Found.Pnp1946.Sk1ZZL_len, Found.Pnp668.len_app, Found.Pnp1929.ClrsAtL_len, len_SkAAt]
  rfl

theorem Sk1ZT_of_code (q : List IIns) (o : Nat) (R : Nat) (Y : Nat) (Nn : Nat) (h : CodeAt q o (Sk1ZTL o R Y Nn)) :
    Found.Pnp1667.Sk1ZT q o R (o + 12) (o + 13) (o + 14) (o + 26) (o + 27) (o + 39) (o + 51) (o + 63) (o + 75) (o + 87) (o + 99) (o + 111) (o + 117) (o + 125 + 12) (o + 125 + 13) (o + 125 + 25) (o + 125 + 37) (o + 125 + 44) (o + 125 + 56) (o + 125 + 69) Y Nn := by
  have s0 := Found.Pnp1929.code_app q o _ _ h
  have r1 := Found.Pnp1929.code_eq q _ (o + 117) _ (by rewrite [Found.Pnp1946.Sk1ZZL_len]; rfl) s0.2
  have s1 := Found.Pnp1929.code_app q (o + 117) _ _ r1
  have r2 := Found.Pnp1929.code_eq q _ (o + 125) _ (by rewrite [Found.Pnp1929.ClrsAtL_len]; rfl) s1.2
  have cs := Found.Pnp1925.ClrsAt_of_code q (o + 117) (fun j => R + 6 + j) 8 s1.1
  exact ⟨Found.Pnp1946.Sk1ZZ_of_code q o R Y (o + 117) s0.1, fun j hj => (cs j hj).pp,
    Found.Pnp1927.SkAAt_of_code q (o + 125) R Y Nn r2⟩

end Found.Pnp1947

#print axioms Found.Pnp1947.Sk1ZTL
#print axioms Found.Pnp1947.len_SkAAt
#print axioms Found.Pnp1947.Sk1ZTL_len
#print axioms Found.Pnp1947.Sk1ZT_of_code
