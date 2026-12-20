/-
  T330 piece 1944. found/Pnp1944 -- the readout pre-check CoE (Pnp1594) from one instruction list (route (a)-2,
  concrete checker H10-k): CoPreAt, CoLoadAt (layout Pnp1927), CntChk2At and OffChkAt (layouts Pnp1943) and
  CoEndAt = 26 clears (layout Pnp1925), placed one after another; the end label is E4 + 26.

  e3, e4, CoEL, len_CoLoadAt, CoE_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1943
import found.Pnp1594
import found.Pnp1925
import found.Pnp1927

namespace Found.Pnp1944

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1921 (CodeAt)

/-- Start of the count check CntChk2At ends here (start of OffChkAt). -/
def e3 (o : Nat) (ps0 ps1 ps2 : List Bool) : Nat := (o + 112 + (ps0.length + ps1.length + ps2.length + 160))

/-- Start of the closing clears. -/
def e4 (o : Nat) (ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2 : List Bool) : Nat :=
  e3 o ps0 ps1 ps2 + (qb0.length + qa0.length + qa1.length + qa1.length + qb2.length + qa2.length + psC.length + 513)

/-- The readout pre-check as one list. -/
def CoEL (o k R B Nn : Nat) (ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2 : List Bool) : List IIns :=
  Found.Pnp1943.CoPreAtL o k (R + 13) (B + 8) (B + 9) B (o + 76) ++
  (Found.Pnp1927.CoLoadAtL (o + 76) (R + 24 + 12) (R + 24 + 5) (R + 24 + 6) (B + 10) (B + 9) (o + 112) ++
  (Found.Pnp1943.CntChk2AtL (o + 112) k (B + 10) (B + 1) (e3 o ps0 ps1 ps2) Nn ps0 ps1 ps2 ++
  (Found.Pnp1943.OffChkAtL (e3 o ps0 ps1 ps2) k (B + 10) (B + 2) (B + 3) (B + 4) (B + 5) B (B + 6) (B + 7)
      (e4 o ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2) Nn (e4 o ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2) Nn
      qa0 qa1 qa2 psC qb0 qa1 qb2 ++
  Found.Pnp1925.ClrsAtL (e4 o ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2) (fun m => B + m) 26)))

theorem len_CoLoadAt (o a12 a5 a6 R t e : Nat) : (Found.Pnp1927.CoLoadAtL o a12 a5 a6 R t e).length = 36 := rfl

set_option maxHeartbeats 0 in
theorem CoE_of_code (q : List IIns) (o k R B Nn : Nat) (ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2 : List Bool)
    (h : CodeAt q o (CoEL o k R B Nn ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2)) :
    Found.Pnp1594.CoE q o k R B Nn (e4 o ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2 + 26) ps0 qa1 psC := by
  have s0 := Found.Pnp1929.code_app q o _ _ h
  have r1 := Found.Pnp1929.code_eq q _ (o + 76) _ (by rewrite [Found.Pnp1943.CoPreAtL_len]; rfl) s0.2
  have s1 := Found.Pnp1929.code_app q (o + 76) _ _ r1
  have r2 := Found.Pnp1929.code_eq q _ (o + 112) _ (by rewrite [len_CoLoadAt]; rfl) s1.2
  have s2 := Found.Pnp1929.code_app q (o + 112) _ _ r2
  have r3 := Found.Pnp1929.code_eq q _ (e3 o ps0 ps1 ps2) _ (by rewrite [Found.Pnp1943.CntChk2AtL_len]; rfl) s2.2
  have s3 := Found.Pnp1929.code_app q (e3 o ps0 ps1 ps2) _ _ r3
  have r4 := Found.Pnp1929.code_eq q _ (e4 o ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2) _
    (by rewrite [Found.Pnp1943.OffChkAtL_len]; rfl) s3.2
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, ps1, ps2, qa0, qa2, qb0, qb2,
    Found.Pnp1943.CoPreAt_of_code q o k (R + 13) (B + 8) (B + 9) B (o + 76) s0.1,
    Found.Pnp1927.CoLoadAt_of_code q (o + 76) (R + 24 + 12) (R + 24 + 5) (R + 24 + 6) (B + 10) (B + 9) (o + 112) s1.1,
    Found.Pnp1943.CntChk2At_of_code q (o + 112) k (B + 10) (B + 1) (e3 o ps0 ps1 ps2) Nn ps0 ps1 ps2 s2.1,
    Found.Pnp1943.OffChkAt_of_code q (e3 o ps0 ps1 ps2) k (B + 10) (B + 2) (B + 3) (B + 4) (B + 5) B (B + 6) (B + 7)
      (e4 o ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2) Nn (e4 o ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2) Nn
      qa0 qa1 qa2 psC qb0 qa1 qb2 s3.1,
    Found.Pnp1925.ClrsAt_of_code q (e4 o ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2) (fun m => B + m) 26 r4, rfl⟩

end Found.Pnp1944

#print axioms Found.Pnp1944.e3
#print axioms Found.Pnp1944.e4
#print axioms Found.Pnp1944.CoEL
#print axioms Found.Pnp1944.len_CoLoadAt
#print axioms Found.Pnp1944.CoE_of_code
