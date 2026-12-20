/-
  T330 piece 1948. found/Pnp1948 -- the zero-window check WinZE (Pnp1424) from one instruction list (route (a)-2,
  concrete checker H10-k): the first-count skip Sk0Z (layout Pnp1927) whose pass exit is the zero-test skip
  Sk1ZT (layout Pnp1947) whose pass exit is the count check CntZAt (layout Pnp1928). The generator loads this
  layout, so window record layouts no longer carry WinZE parts as hypotheses.

  WinZEL, WinZEL_len, WinZE_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1947
import found.Pnp1928
import found.Pnp1424
import lib.Semi

namespace Found.Pnp1948

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1921 (CodeAt)

/-- The zero-window check as one list. -/
def WinZEL (o : Nat) (B : Nat) (Y : Nat) (Nn : Nat) : List IIns :=
  Found.Pnp1927.Sk0ZL o B (o + 104) Nn ++
    (Found.Pnp1947.Sk1ZTL (o + 104) (B + 14) (o + 104 + 198) Nn ++ Found.Pnp1928.CntZAtL (o + 104 + 198) (B + 28) Y Nn)

theorem len_Sk0Z (o R Y Nn : Nat) : (Found.Pnp1927.Sk0ZL o R Y Nn).length = 104 := rfl

set_option maxRecDepth 8000 in
theorem len_CntZAt (o R Y Nn : Nat) : (Found.Pnp1928.CntZAtL o R Y Nn).length = 351 := rfl

theorem WinZEL_len (o : Nat) (B : Nat) (Y : Nat) (Nn : Nat) : (WinZEL o B Y Nn).length = 653 := by
  unfold WinZEL
  rewrite [Found.Pnp668.len_app, len_Sk0Z, Found.Pnp668.len_app, Found.Pnp1947.Sk1ZTL_len, len_CntZAt]
  rfl

theorem WinZE_of_code (q : List IIns) (o : Nat) (B : Nat) (Y : Nat) (Nn : Nat) (h : CodeAt q o (WinZEL o B Y Nn)) :
    Found.Pnp1424.WinZE q o B Y Nn := by
  have s0 := Found.Pnp1929.code_app q o _ _ h
  have r1 := Found.Pnp1929.code_eq q _ (o + 104) _ (by rewrite [len_Sk0Z]; rfl) s0.2
  have s1 := Found.Pnp1929.code_app q (o + 104) _ _ r1
  have r2 := Found.Pnp1929.code_eq q _ (o + 104 + 198) _ (by rewrite [Found.Pnp1947.Sk1ZTL_len]; rfl) s1.2
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    Found.Pnp1927.Sk0Z_of_code q o B (o + 104) Nn s0.1,
    Found.Pnp1947.Sk1ZT_of_code q (o + 104) (B + 14) (o + 104 + 198) Nn s1.1,
    Found.Pnp1928.CntZAt_of_code q (o + 104 + 198) (B + 28) Y Nn r2⟩

end Found.Pnp1948

#print axioms Found.Pnp1948.WinZEL
#print axioms Found.Pnp1948.len_Sk0Z
#print axioms Found.Pnp1948.len_CntZAt
#print axioms Found.Pnp1948.WinZEL_len
#print axioms Found.Pnp1948.WinZE_of_code
