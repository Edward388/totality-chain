/-
  T333 piece Mot88. found/Mot88 -- polynomial rings in r variables over a field, as the tower
  F, F[x_1], F[x_1][x_2], ..., and evaluation at a point of F^r as a ring map (toward the
  Nullstellensatz in several variables).

  fZ is the zero test of a field (by beq). tow F r is the level r of the tower (type, ring and zero
  test, Mot60/Mot61 polRing and polZ). evT r pt evaluates at the point pt = [b_r, ..., b_1]: map the
  coefficients by evT (r-1) and evaluate the resulting one-variable polynomial at b_r (Mot63
  polMap, Mot61 evH, rcomp); missing coordinates count as 0. ev_succ: evT (r+1) (b :: pt) p is the
  Horner value at b of the coefficient list of p mapped by evT r pt.
    * Lvl, fZ, idH, tow, evT; ev_succ.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot87

namespace Found.Mot88

open DetChain (CRing)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU)
open Found.Mot55 (RHom)
open Found.Mot60 (ZTest PolT mk polRing)
open Found.Mot61 (polZ evH ev_trim)
open Found.Mot63 (polMap rcomp)

/-- A level of the tower: a ring with a zero test. -/
structure Lvl : Type 1 where
  T : Type
  K : CRing T
  Z : ZTest K

section
variable {R : Type} (F : Fld R)

/-- The zero test of a field. -/
def fZ : ZTest F.toCRing where
  isZ := fun c => F.beq c F.zero
  sound := fun _ h => F.beq_iff_l _ _ h
  zero := F.beq_iff_r _ _ rfl

/-- The identity ring map. -/
def idH {S : Type} (K : CRing S) : RHom K K where
  f := fun a => a
  add := fun _ _ => rfl
  mul := fun _ _ => rfl
  neg := fun _ => rfl
  zero := rfl
  one := rfl

/-- F[x_1, ..., x_r] as a tower of one-variable polynomial rings. -/
def tow : Nat -> Lvl
  | 0 => ⟨R, F.toCRing, fZ F⟩
  | r + 1 => ⟨PolT (tow r).K (tow r).Z, polRing (tow r).K (tow r).Z, polZ (tow r).K (tow r).Z⟩

/-- Evaluation at a point [b_r, ..., b_1] of F^r. -/
def evT : (r : Nat) -> List R -> RHom (tow F r).K F.toCRing
  | 0, _ => idH F.toCRing
  | r + 1, [] => rcomp (evH F.toCRing (fZ F) F.zero) (polMap (tow F r).K (tow F r).Z F.toCRing (fZ F) (evT r []))
  | r + 1, b :: pt => rcomp (evH F.toCRing (fZ F) b) (polMap (tow F r).K (tow F r).Z F.toCRing (fZ F) (evT r pt))

theorem ev_succ (r : Nat) (b : R) (pt : List R) (p : (tow F (r + 1)).T) :
    (evT F (r + 1) (b :: pt)).f p = evalU F.toCRing b (p.1.map (evT F r pt).f) := by
  show evalU F.toCRing b (mk F.toCRing (fZ F) (p.1.map (evT F r pt).f)).1 = _
  exact ev_trim F.toCRing (fZ F) b _

end

end Found.Mot88

#print axioms Found.Mot88.ev_succ
