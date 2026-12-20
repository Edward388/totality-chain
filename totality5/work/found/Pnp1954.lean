/-
  T330 piece 1954. found/Pnp1954 -- the item check ItemAtP3o (Pnp1600) from one instruction list (route (a)-2,
  concrete checker H10-k): the item head (layout Pnp1930), the pc load (Pnp1930), the predecessor check
  (Pnp1930), the length bound LeAt (Pnp1929), the T record windows (Pnp1951, stride D), the simulation with
  its pc check SimPAt (Pnp1937) and the T readouts (Pnp1953, stride D2).

  loI, obI, e1I, ItemP3oL, ItemAtP3o_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1951
import found.Pnp1953
import found.Pnp1937
import found.Pnp1930
import found.Pnp1600

namespace Found.Pnp1954

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1921 (CodeAt)

/-- Start of the length bound. -/
def loI (o : Nat) (ps psPd : List Bool) : Nat := o + 96 + (ps.length + psPd.length + 182)

/-- Start of the record windows. -/
def obI (o : Nat) (ps psPd : List Bool) (Pg : List IIns) : Nat := loI o ps psPd + (12 + (1 * Pg.length + 1))

/-- Start of the readouts. -/
def e1I (o D T : Nat) (ps psPd : List Bool) (Pg : List IIns) : Nat :=
  obI o ps psPd Pg + D * T + (11 * Pg.length + ps.length + 105)

/-- The item check as one list. -/
def ItemP3oL (o k R M u T Nn S t v K L0 B D D2 : Nat) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool) (Pg : List IIns)
    (ps psPd : List Bool) (Q0 X1 X2 Y0 Q1 Y2 Cl Z0 Z2 : Nat -> List Bool) : List IIns :=
  Found.Pnp1930.ItemHdAtL o k R M (o + 52) ++
  (Found.Pnp1930.PcLdAtL (o + 52) k R u (o + 96) ++
  (Found.Pnp1930.PredChkAtL (o + 96) k K L0 (R + 13) (R + 23) u (loI o ps psPd) Nn ps psPd ++
  (Found.Pnp1929.LeAtL (loI o ps psPd) u (L0 + 1) (L0 + 2) Pg.length (obI o ps psPd Pg) Nn ++
  (Found.Pnp1951.RecsL (obI o ps psPd Pg) k R T Nn D T C0 C1 Ps K0 P1 P2 Hh ++
  (Found.Pnp1937.SimPAtL (obI o ps psPd Pg + D * T) S t u v T k K (R + 13) (R + 23) (e1I o D T ps psPd Pg) Nn Pg ps ++
  Found.Pnp1953.OutAllL (e1I o D T ps psPd Pg) k R B T Nn D2 Q0 X1 X2 Y0 Q1 Y2 Cl Z0 Z2 psO psG)))))

theorem ItemAtP3o_of_code (q : List IIns) (o k R M u T Nn S t v K L0 B D D2 : Nat) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool)
    (Pg : List IIns) (ps psPd : List Bool) (Q0 X1 X2 Y0 Q1 Y2 Cl Z0 Z2 : Nat -> List Bool)
    (hD : forall i, 2 * (Hh i).length + 2 * (Ps i).length + (K0 i).length + (P1 i).length + (P2 i).length +
      3 * (C0 i).length + 3 * (C1 i).length + 1938 = D)
    (hN : forall i, i < T -> Nat.beq ((obI o ps psPd Pg + D * i + 2 * (Hh i).length + (K0 i).length + (P1 i).length +
      (P2 i).length + 2 * (C0 i).length + 2 * (C1 i).length + 1431) + 47) Nn = false)
    (hD2 : forall r, Found.Pnp1953.cLen (Q0 r) (X1 r) (X2 r) (Y0 r) (Q1 r) (Y2 r) (Cl r) (Z0 r) (Z2 r) +
      (2 * (psG r).length + (psO r).length + 292) = D2)
    (h : CodeAt q o (ItemP3oL o k R M u T Nn S t v K L0 B D D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg ps psPd Q0 X1 X2 Y0 Q1 Y2 Cl Z0 Z2)) :
    Found.Pnp1600.ItemAtP3o q o k R M u (o + 1) (o + 13) (o + 14) (o + 15) (o + 52) (fun i => obI o ps psPd Pg + D * i)
      T Nn S t ((obI o ps psPd Pg + D * T) + Pg.length + 13) ((obI o ps psPd Pg + D * T) + 11 * Pg.length + 16) (e1I o D T ps psPd Pg) D2
      C0 C1 Ps K0 P1 P2 Hh psO psG Pg v ((obI o ps psPd Pg + D * T) + 9 * Pg.length + 14) ((obI o ps psPd Pg + D * T) + 11 * Pg.length + 18) K
      ((obI o ps psPd Pg + D * T) + 11 * Pg.length + ps.length + 81) ((obI o ps psPd Pg + D * T) + 11 * Pg.length + ps.length + 100) ((obI o ps psPd Pg + D * T) + 11 * Pg.length + ps.length + 104) ps L0 (o + 96) ((o + 96) + psPd.length + 51)
      ((o + 96) + ps.length + psPd.length + 157) ((o + 96) + ps.length + psPd.length + 176) ((o + 96) + psPd.length + 82)
      ((o + 96) + ps.length + psPd.length + 180) ((o + 96) + ps.length + psPd.length + 181) (loI o ps psPd) psPd B Q0 Q1 Cl := by
  have s0 := Found.Pnp1929.code_app q o _ _ h
  have r1 := Found.Pnp1929.code_eq q _ (o + 52) _ (by rewrite [Found.Pnp1930.ItemHdAtL_len]; rfl) s0.2
  have s1 := Found.Pnp1929.code_app q (o + 52) _ _ r1
  have r2 := Found.Pnp1929.code_eq q _ (o + 96) _ (by rewrite [Found.Pnp1930.PcLdAtL_len]; rfl) s1.2
  have s2 := Found.Pnp1929.code_app q (o + 96) _ _ r2
  have r3 := Found.Pnp1929.code_eq q _ (loI o ps psPd) _ (by rewrite [Found.Pnp1930.PredChkAtL_len]; rfl) s2.2
  have s3 := Found.Pnp1929.code_app q (loI o ps psPd) _ _ r3
  have r4 := Found.Pnp1929.code_eq q _ (obI o ps psPd Pg) _ (by rewrite [Found.Pnp1929.LeAtL_len]; rfl) s3.2
  have s4 := Found.Pnp1929.code_app q (obI o ps psPd Pg) _ _ r4
  have r5 := Found.Pnp1929.code_eq q _ (obI o ps psPd Pg + D * T) _
    (by unfold Found.Pnp1951.RecsL; rewrite [Found.Pnp1932.famL_len _ _ _ _
      (Found.Pnp1951.recE_len k R T Nn D C0 C1 Ps K0 P1 P2 Hh hD)]; rfl) s4.2
  have s5 := Found.Pnp1929.code_app q (obI o ps psPd Pg + D * T) _ _ r5
  have r6 := Found.Pnp1929.code_eq q _ (e1I o D T ps psPd Pg) _ (by rewrite [Found.Pnp1937.SimPAtL_len]; rfl) s5.2
  exact ⟨Found.Pnp1930.ItemHdAt_of_code q o k R M (o + 52) s0.1,
    Found.Pnp1930.PcLdAt_of_code q (o + 52) k R u (o + 96) s1.1,
    Found.Pnp1930.PredChkAt_of_code q (o + 96) k K L0 (R + 13) (R + 23) u (loI o ps psPd) Nn ps psPd s2.1,
    Found.Pnp1929.LeAt_of_code q (loI o ps psPd) u (L0 + 1) (L0 + 2) Pg.length (obI o ps psPd Pg) Nn s3.1,
    Found.Pnp1951.RecsAt_of_code q (obI o ps psPd Pg) k R T Nn D T C0 C1 Ps K0 P1 P2 Hh hD hN s4.1,
    Found.Pnp1937.SimPAt_of_code q (obI o ps psPd Pg + D * T) S t u v T k K (R + 13) (R + 23) (e1I o D T ps psPd Pg) Nn Pg ps s5.1,
    Found.Pnp1953.OutAllCo_of_code q (e1I o D T ps psPd Pg) k R B T Nn D2 Q0 X1 X2 Y0 Q1 Y2 Cl Z0 Z2 psO psG hD2 r6⟩

end Found.Pnp1954

#print axioms Found.Pnp1954.loI
#print axioms Found.Pnp1954.obI
#print axioms Found.Pnp1954.e1I
#print axioms Found.Pnp1954.ItemP3oL
#print axioms Found.Pnp1954.ItemAtP3o_of_code
