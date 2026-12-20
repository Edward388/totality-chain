/-
  T330 piece 1945. found/Pnp1945 -- the readout family OutAllCSo (Pnp1597) from one instruction list (route (a)-2,
  concrete checker H10-k): for each simulated register r < T one member, the readout pre-check CoEL (Pnp1944)
  followed by the strict readout OutAtCSL (Pnp1942); the members are laid out with stride D when every member has
  length D (hypothesis hD on the list lengths).

  cLen, CoEL_len, e4_eq, outE, outE_len, OutAllL, OutAllCSo_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1944
import found.Pnp1942
import found.Pnp1932
import found.Pnp1597
import lib.Semi

namespace Found.Pnp1945

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1932 (famL fam_at)

/-- Length of the readout pre-check list. -/
def cLen (ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2 : List Bool) : Nat :=
  112 + (ps0.length + ps1.length + ps2.length + 160) +
    (qb0.length + qa0.length + qa1.length + qa1.length + qb2.length + qa2.length + psC.length + 513) + 26

theorem CoEL_len (o k R B Nn : Nat) (ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2 : List Bool) :
    (Found.Pnp1944.CoEL o k R B Nn ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2).length = cLen ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2 := by
  unfold Found.Pnp1944.CoEL cLen
  rewrite [Found.Pnp668.len_app, Found.Pnp1943.CoPreAtL_len, Found.Pnp668.len_app, Found.Pnp1944.len_CoLoadAt,
    Found.Pnp668.len_app, Found.Pnp1943.CntChk2AtL_len, Found.Pnp668.len_app, Found.Pnp1943.OffChkAtL_len,
    Found.Pnp1929.ClrsAtL_len]
  lib_nat

theorem e4_eq (o : Nat) (ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2 : List Bool) :
    Found.Pnp1944.e4 o ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2 + 26 = o + cLen ps0 ps1 ps2 qa0 qa1 qa2 psC qb0 qb2 := by
  unfold Found.Pnp1944.e4 Found.Pnp1944.e3 cLen
  lib_nat

/-- Member r of the readout family, held at x and ending at x + D. -/
def outE (k R B T Nn D : Nat) (Q0 P1 P2 A0 Q1 A2 Cl B0 B2 psCF psF : Nat -> List Bool) (x r : Nat) : List IIns :=
  Found.Pnp1944.CoEL x k R B Nn (Q0 r) (P1 r) (P2 r) (A0 r) (Q1 r) (A2 r) (Cl r) (B0 r) (B2 r) ++
    Found.Pnp1942.OutAtCSL (Found.Pnp1944.e4 x (Q0 r) (P1 r) (P2 r) (A0 r) (Q1 r) (A2 r) (Cl r) (B0 r) (B2 r) + 26) k R r T (x + D) Nn (psCF r) (psF r)

theorem outE_len (k R B T Nn D : Nat) (Q0 P1 P2 A0 Q1 A2 Cl B0 B2 psCF psF : Nat -> List Bool)
    (hD : forall r, cLen (Q0 r) (P1 r) (P2 r) (A0 r) (Q1 r) (A2 r) (Cl r) (B0 r) (B2 r) + (2 * (psF r).length + (psCF r).length + 292) = D) (x r : Nat) :
    (outE k R B T Nn D Q0 P1 P2 A0 Q1 A2 Cl B0 B2 psCF psF x r).length = D := by
  unfold outE
  rewrite [Found.Pnp668.len_app, CoEL_len, Found.Pnp1942.OutAtCSL_len]
  exact hD r

/-- The readout family as one list. -/
def OutAllL (o k R B T Nn D : Nat) (Q0 P1 P2 A0 Q1 A2 Cl B0 B2 psCF psF : Nat -> List Bool) : List IIns :=
  famL (outE k R B T Nn D Q0 P1 P2 A0 Q1 A2 Cl B0 B2 psCF psF) o D T

theorem OutAllCSo_of_code (q : List IIns) (o k R B T Nn D : Nat) (Q0 P1 P2 A0 Q1 A2 Cl B0 B2 psCF psF : Nat -> List Bool)
    (hD : forall r, cLen (Q0 r) (P1 r) (P2 r) (A0 r) (Q1 r) (A2 r) (Cl r) (B0 r) (B2 r) + (2 * (psF r).length + (psCF r).length + 292) = D)
    (h : CodeAt q o (OutAllL o k R B T Nn D Q0 P1 P2 A0 Q1 A2 Cl B0 B2 psCF psF)) :
    Found.Pnp1597.OutAllCSo q o D k R B T Nn psCF psF Q0 Q1 Cl := fun r hr => by
  have t := fam_at q (outE k R B T Nn D Q0 P1 P2 A0 Q1 A2 Cl B0 B2 psCF psF) o D T
    (outE_len k R B T Nn D Q0 P1 P2 A0 Q1 A2 Cl B0 B2 psCF psF hD) h r hr
  have s0 := Found.Pnp1929.code_app q (o + D * r) _ _ t
  have r1 := Found.Pnp1929.code_eq q _ (Found.Pnp1944.e4 (o + D * r) (Q0 r) (P1 r) (P2 r) (A0 r) (Q1 r) (A2 r) (Cl r) (B0 r) (B2 r) + 26) _
    (by rewrite [CoEL_len, e4_eq]; rfl) s0.2
  have u := Found.Pnp1942.OutAtCS_of_code q _ k R r T (o + D * r + D) Nn (psCF r) (psF r) r1
  have eq : o + D * r + D = o + D * (r + 1) := Nat.add_assoc o (D * r) D
  rewrite [eq] at u
  exact ⟨_, Found.Pnp1944.CoE_of_code q (o + D * r) k R B Nn (Q0 r) (P1 r) (P2 r) (A0 r) (Q1 r) (A2 r) (Cl r) (B0 r) (B2 r) s0.1,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, u⟩

end Found.Pnp1945

#print axioms Found.Pnp1945.cLen
#print axioms Found.Pnp1945.CoEL_len
#print axioms Found.Pnp1945.e4_eq
#print axioms Found.Pnp1945.outE
#print axioms Found.Pnp1945.outE_len
#print axioms Found.Pnp1945.OutAllL
#print axioms Found.Pnp1945.OutAllCSo_of_code
