/-
  T333 piece Mot56. found/Mot56 -- elimination of one variable: the projection of a common zero
  lies on the resultant.

  Let the coefficients of f and g lie in a ring K (for instance polynomials in further variables)
  and let phi : K -> F be a ring map to a field (for instance evaluation at a point b). Mapping the
  coefficients commutes with reading them and with the zero prefixes of the Sylvester rows
  (uc_map, hg_map, hrow_map), so the mapped Sylvester columns are the Sylvester columns of the
  mapped polynomials (cols_map) and, with Mot55 det_map, phi (Res f g) = Res (phi f) (phi g)
  (res_map). If phi f and phi g have a common root a, then phi (Res f g) = 0 (elim): every common
  zero (b, a) of f and g projects to a zero b of the resultant, pi(V(f, g)) in V(Res_x(f, g)).
    * uc_map, zcons_map, hg_map, hrow_map, cols_map, res_map, elim.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot55

namespace Found.Mot56

open DetChain (CRing)
open Found.Mot1 (Fld)
open Found.Mot53 (uc evalU hg hrow col cols res res_root)
open Found.Mot55 (RHom mapCol mapC det_map)

section
variable {R S : Type} (K : CRing R) (L : CRing S) (phi : RHom K L)

theorem uc_map : forall (h : List R) (k : Nat), phi.f (uc K h k) = uc L (h.map phi.f) k
  | [], 0 => phi.zero
  | [], _ + 1 => phi.zero
  | _ :: _, 0 => rfl
  | _ :: h, k + 1 => uc_map h k

theorem zcons_map (h : List R) : (K.zero :: h).map phi.f = L.zero :: h.map phi.f := by
  show phi.f K.zero :: h.map phi.f = L.zero :: h.map phi.f
  rw [phi.zero]

theorem hg_map : forall (r : Nat) (g : List R), (hg K g r).map phi.f = hg L (g.map phi.f) r
  | 0, _ => rfl
  | r + 1, g => by
    show (hg K (K.zero :: g) r).map phi.f = hg L (L.zero :: g.map phi.f) r
    rw [hg_map r (K.zero :: g), zcons_map K L phi g]

theorem hrow_map (g : List R) : forall (n r : Nat) (f : List R),
    (hrow K f g n r).map phi.f = hrow L (f.map phi.f) (g.map phi.f) n r
  | 0, r, _ => hg_map K L phi r g
  | _ + 1, 0, _ => rfl
  | n + 1, r + 1, f => by
    show (hrow K (K.zero :: f) g n r).map phi.f = hrow L (L.zero :: f.map phi.f) (g.map phi.f) n r
    rw [hrow_map g n r (K.zero :: f), zcons_map K L phi f]

theorem cols_map (f g : List R) (n M : Nat) : forall N k,
    DetN.PeqB M (mapC K L phi (cols K f g n k N)) (cols L (f.map phi.f) (g.map phi.f) n k N)
  | 0, _ => True.intro
  | N + 1, k => And.intro (fun r _ => by
      show phi.f (uc K (hrow K f g n r) k) = uc L (hrow L (f.map phi.f) (g.map phi.f) n r) k
      rw [uc_map K L phi, hrow_map K L phi g n r f]) (cols_map f g n M N (k + 1))

theorem res_map (f g : List R) (n N : Nat) :
    phi.f (res K f g n N) = res L (f.map phi.f) (g.map phi.f) n N := by
  show phi.f (DetN.det K N (cols K f g n 0 N)) = DetN.det L N (cols L (f.map phi.f) (g.map phi.f) n 0 N)
  rw [det_map K L phi]
  exact DetN.det_congr L N _ _ (cols_map K L phi f g n N N 0)

end

section
variable {R S : Type} (K : CRing R) (F : Fld S) (phi : RHom K F.toCRing)

/-- A common root of the mapped polynomials is a zero of the mapped resultant. -/
theorem elim (a : S) (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1)
    (ef : evalU F.toCRing a (f.map phi.f) = F.zero) (eg : evalU F.toCRing a (g.map phi.f) = F.zero) :
    phi.f (res K f g n (n + (m + 1))) = F.zero := by
  rw [res_map K F.toCRing phi]
  exact res_root F a (f.map phi.f) (g.map phi.f) n m ((DetN.len_map' phi.f f).trans hf)
    ((DetN.len_map' phi.f g).trans hgl) ef eg

end

end Found.Mot56

#print axioms Found.Mot56.uc_map
#print axioms Found.Mot56.zcons_map
#print axioms Found.Mot56.hg_map
#print axioms Found.Mot56.hrow_map
#print axioms Found.Mot56.cols_map
#print axioms Found.Mot56.res_map
#print axioms Found.Mot56.elim
