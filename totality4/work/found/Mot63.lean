/-
  T333 piece Mot63. found/Mot63 -- ring maps compose, and a ring map of coefficients lifts to the
  polynomial rings (so evaluation at a point (b_1, ..., b_k) of K[y_1]...[y_k] is one ring map, and
  Mot56 elim applies to several eliminated-over variables).

  rcomp psi phi is the composite ring map. For phi : K -> L, mapping coefficients commutes with
  reading them (coef_map), respects coefficient equality (map_congr) and turns sums and products of
  coefficient lists into sums and products (map_add, map_mul), so l |-> trim (phi l) is a ring map
  K[y] -> L[y] (polMap).
    * rcomp, polMap; coef_map, map_congr, map_add, map_scal, map_mul, trim_map.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot62

namespace Found.Mot63

open DetChain (CRing)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_symm ext_refl ext_trans)
open Found.Mot58 (addR negR scal mulR coef_add add_congr cons_congr mul_congr_l mul_congr_r)
open Found.Mot60 (ZTest PolT mk mk_eq ext_mk polRing)

/-- Composite ring map. -/
def rcomp {R S T : Type} {K : CRing R} {L : CRing S} {M : CRing T} (psi : RHom L M) (phi : RHom K L) : RHom K M where
  f := fun a => psi.f (phi.f a)
  add := fun a b => by
    show psi.f (phi.f (K.add a b)) = M.add (psi.f (phi.f a)) (psi.f (phi.f b))
    rw [phi.add, psi.add]
  mul := fun a b => by
    show psi.f (phi.f (K.mul a b)) = M.mul (psi.f (phi.f a)) (psi.f (phi.f b))
    rw [phi.mul, psi.mul]
  neg := fun a => by
    show psi.f (phi.f (K.neg a)) = M.neg (psi.f (phi.f a))
    rw [phi.neg, psi.neg]
  zero := by
    show psi.f (phi.f K.zero) = M.zero
    rw [phi.zero, psi.zero]
  one := by
    show psi.f (phi.f K.one) = M.one
    rw [phi.one, psi.one]

section
variable {R S : Type} (K : CRing R) (L : CRing S) (phi : RHom K L)

theorem coef_map : forall (l : List R) (i : Nat), coef L (l.map phi.f) i = phi.f (coef K l i)
  | [], _ => phi.zero.symm
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => coef_map l i

theorem map_congr (l l' : List R) (h : Ext K l l') : Ext L (l.map phi.f) (l'.map phi.f) := fun i => by
  rw [coef_map, coef_map, h i]

theorem map_add (p q : List R) : Ext L ((addR K p q).map phi.f) (addR L (p.map phi.f) (q.map phi.f)) := fun i => by
  rw [coef_map, coef_add, coef_add, coef_map, coef_map, phi.add]

theorem map_scal (c : R) : forall l : List R, (scal K c l).map phi.f = scal L (phi.f c) (l.map phi.f)
  | [] => rfl
  | a :: l => by
    show phi.f (K.mul c a) :: (scal K c l).map phi.f = L.mul (phi.f c) (phi.f a) :: scal L (phi.f c) (l.map phi.f)
    rw [phi.mul, map_scal c l]

theorem map_mul (q : List R) : forall p : List R, Ext L ((mulR K p q).map phi.f) (mulR L (p.map phi.f) (q.map phi.f))
  | [] => fun _ => rfl
  | a :: p => by
    show Ext L ((addR K (scal K a q) (K.zero :: mulR K p q)).map phi.f)
      (addR L (scal L (phi.f a) (q.map phi.f)) (L.zero :: mulR L (p.map phi.f) (q.map phi.f)))
    refine ext_trans L _ _ _ (map_add K L phi _ _) (add_congr L _ _ _ _ ?_ ?_)
    · rw [map_scal K L phi a q]
      exact ext_refl L _
    · show Ext L (phi.f K.zero :: (mulR K p q).map phi.f) (L.zero :: mulR L (p.map phi.f) (q.map phi.f))
      exact cons_congr L _ _ _ _ phi.zero (map_mul q p)

end

section
variable {R S : Type} (K : CRing R) (Z : ZTest K) (L : CRing S) (Z' : ZTest L) (phi : RHom K L)

theorem trim_map (l : List R) : Ext L ((mk K Z l).1.map phi.f) (l.map phi.f) :=
  map_congr K L phi _ _ (ext_mk K Z l)

/-- Coefficientwise map of polynomials: a ring map K[y] -> L[y]. -/
def polMap : RHom (polRing K Z) (polRing L Z') where
  f := fun p => mk L Z' (p.1.map phi.f)
  add := fun p q => mk_eq L Z' _ _
    (ext_trans L _ _ _ (trim_map K Z L phi _)
      (ext_trans L _ _ _ (map_add K L phi _ _)
        (ext_symm L _ _ (add_congr L _ _ _ _ (ext_mk L Z' _) (ext_mk L Z' _)))))
  mul := fun p q => mk_eq L Z' _ _
    (ext_trans L _ _ _ (trim_map K Z L phi _)
      (ext_trans L _ _ _ (map_mul K L phi _ _)
        (ext_symm L _ _ (ext_trans L _ _ _ (mul_congr_l L _ _ _ (ext_mk L Z' _))
          (mul_congr_r L _ _ (ext_mk L Z' _) _)))))
  neg := fun p => mk_eq L Z' _ _
    (ext_trans L _ _ _ (trim_map K Z L phi _)
      (fun i => by
        show coef L ((negR K p.1).map phi.f) i = coef L (negR L (mk L Z' (p.1.map phi.f)).1) i
        rw [Found.Mot58.coef_neg L, ext_mk L Z' _ i, coef_map, coef_map, Found.Mot58.coef_neg K, phi.neg]))
  zero := Subtype.ext rfl
  one := mk_eq L Z' _ _
    (ext_trans L _ _ _ (trim_map K Z L phi _) (cons_congr L _ _ _ _ phi.one (ext_refl L [])))

end

end Found.Mot63

#print axioms Found.Mot63.rcomp
#print axioms Found.Mot63.coef_map
#print axioms Found.Mot63.map_congr
#print axioms Found.Mot63.map_add
#print axioms Found.Mot63.map_scal
#print axioms Found.Mot63.map_mul
#print axioms Found.Mot63.trim_map
#print axioms Found.Mot63.polMap
