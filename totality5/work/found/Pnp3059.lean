/-
  T330 piece 3059. found/Pnp3059 -- chain 3, step C3-7 s4 (TLA9f-4, route R2): multiplication by x in F_p[x]/(g) as a
  TL term. A field element is the coefficient vector a = [a_0, ..., a_{d-1}] (low degree first) and g is monic of
  degree d with lower coefficients g_0..g_{d-1}; ng holds their negatives mod p. Then x a = [0, a_0, ..., a_{d-2}] +
  a_{d-1} ng mod p. lastT a = head of the reversed list, initT a = reverse of the tail of the reversed list
  (den_lastT, den_initT); xmulPT puts them together with zipT, scalT and mapMT (den_xmulPT).
    * lastS, initS, lastT, initT, den_lastT, den_initT, xmulS, xmulPT, den_xmulPT.
  CIC dependence: none.
-/
import found.Pnp3057
namespace Found.Pnp3059
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2989 (revT hdT tlT revS den_rev den_hd den_tl zipS)
open Found.Pnp2992 (zipT den_zip)
open Found.Pnp3055 (mapMT den_mapMT mapMod mapMd mapMod_md)
open Found.Pnp3057 (mulL scalT den_scalT)

/-- the last entry (0 for the empty list). -/
def lastS (a : List Nat) : Nat := lcase 0 (fun x _ => x) (revS a)
/-- all entries but the last. -/
def initS (a : List Nat) : List Nat := revS (lcase [] (fun _ tl => tl) (revS a))

/-- the reference value of x a mod (p, g). -/
def xmulS (p : Nat) (ng a : List Nat) : List Nat := mapMd p (zipS (0 :: initS a) (mulL (lastS a) ng))

section
variable {G : List Ty}

def lastT (a : Tm G (.list .nat)) : Tm G .nat := hdT .zero (revT a)
def initT (a : Tm G (.list .nat)) : Tm G (.list .nat) := revT (tlT (revT a))

theorem den_lastT (a : Tm G (.list .nat)) (r : Env G) : den (lastT a) r = lastS (den a r) :=
  (den_hd .zero (revT a) r).trans (congrArg (lcase (0 : Nat) (fun x _ => x)) (den_rev a r))

theorem den_initT (a : Tm G (.list .nat)) (r : Env G) : den (initT a) r = initS (den a r) :=
  (den_rev (tlT (revT a)) r).trans (congrArg revS ((den_tl (revT a) r).trans
    (congrArg (lcase ([] : List Nat) (fun _ tl => tl)) (den_rev a r))))

/-- x a mod (p, g), with ng the negated lower coefficients of g. -/
def xmulPT (a ng : Tm G (.list .nat)) (p : Tm G .nat) : Tm G (.list .nat) :=
  mapMT (zipT (.cons .zero (initT a)) (scalT ng (lastT a))) p

theorem den_xmulPT (a ng : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G) (hp : Nat.lt 0 (den p r)) :
    den (xmulPT a ng p) r = xmulS (den p r) (den ng r) (den a r) := by
  show den (mapMT (zipT (.cons .zero (initT a)) (scalT ng (lastT a))) p) r = _
  rw [den_mapMT, den_zip, den_scalT, den_lastT, mapMod_md (den p r) hp]
  show mapMd (den p r) (zipS ((0 : Nat) :: den (initT a) r) _) = _
  rw [den_initT]
  rfl

end

end Found.Pnp3059

#print axioms Found.Pnp3059.den_lastT
#print axioms Found.Pnp3059.den_initT
#print axioms Found.Pnp3059.den_xmulPT
