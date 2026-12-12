/-
  T333 piece Mot71. found/Mot71 -- the one-variable elimination theorem with polynomial
  coefficients: over an algebraically closed field F, for f, g in F[y][x] and a point b where the
  top coefficient of f does not vanish, f(b, x) and g(b, x) have a common root iff the resultant
  Res_x(f, g), an element of F[y], vanishes at b (the projection of V(f, g) is V(Res) away from
  the zeros of the top coefficient).

  Forward: Mot61 elim_poly. Backward: evaluation at b commutes with the resultant (Mot56 res_map)
  and with reading coefficients (Mot63 coef_map), so Mot70 common_root applies to f(b, x), g(b, x).
    * elim_iff.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot70

namespace Found.Mot71

open Found.Mot1 (Fld)
open Found.Mot53 (evalU res)
open Found.Mot57 (coef)
open Found.Mot60 (ZTest PolT polRing)
open Found.Mot61 (evH elim_poly)

theorem elim_iff {R : Type} (F : Fld R) (Z : ZTest F.toCRing)
    (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (b : R) (f g : List (PolT F.toCRing Z)) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1)
    (hlead : evalU F.toCRing b (coef (polRing F.toCRing Z) f (m + 1)).1 = F.zero -> False) :
    (Exists fun a => evalU F.toCRing a (f.map (evH F.toCRing Z b).f) = F.zero /\
        evalU F.toCRing a (g.map (evH F.toCRing Z b).f) = F.zero) <->
      evalU F.toCRing b (res (polRing F.toCRing Z) f g n (n + (m + 1))).1 = F.zero :=
  ⟨fun ⟨a, ha1, ha2⟩ => elim_poly F Z b a f g n m hf hgl ha1 ha2,
   fun h => by
    have h' : res F.toCRing (f.map (evH F.toCRing Z b).f) (g.map (evH F.toCRing Z b).f) n (n + (m + 1)) = F.zero :=
      (Found.Mot56.res_map (polRing F.toCRing Z) F.toCRing (evH F.toCRing Z b) f g n (n + (m + 1))).symm.trans h
    have hl : (coef F.toCRing (f.map (evH F.toCRing Z b).f) (m + 1) = F.zero -> False) := by
      rw [Found.Mot63.coef_map (polRing F.toCRing Z) F.toCRing (evH F.toCRing Z b) f (m + 1)]
      exact hlead
    exact Found.Mot70.common_root F closed _ _ n m ((DetN.len_map' _ f).trans hf) hl
      ((DetN.len_map' _ g).trans hgl) h'⟩

end Found.Mot71

#print axioms Found.Mot71.elim_iff
