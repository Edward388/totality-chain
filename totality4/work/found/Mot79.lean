/-
  T333 piece Mot79. found/Mot79 -- the resultant system with coefficients in any ring: for a ring
  map phi : K -> F into an algebraically closed field (for K = F[y_1, ..., y_r] this is evaluation
  at a point b), the mapped polynomials f, g_0, ..., g_k have a common root iff every coefficient of
  the resultant system R(t) = Res_x(f, g_0 + t g_1 + ... + t^k g_k) in K[t] maps to 0, provided the
  top coefficient of f does not map to 0. So the projection of the common zeros is cut out by the
  finitely many coefficients of R (elimination of one variable from several equations).

  The coefficientwise map polMap phi (Mot63) sends constants to constants (pm_cH) and X to X
  (pm_X), and commutes with the resultant (Mot56 res_map) and the combination (Mot78 map_comb), so
  polMap phi R is the resultant system of the mapped polynomials (pm_res); Mot78 sys_iff finishes.
    * pm_cH, pm_X, pm_lift1, pm_lift, len_mapped, pm_res, gen_iff.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot78

namespace Found.Mot79

open DetChain (CRing)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU res)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_refl ext_trans ext_symm)
open Found.Mot58 (cons_congr)
open Found.Mot60 (ZTest PolT mk mk_eq ext_mk polRing)
open Found.Mot62 (cH X)
open Found.Mot63 (polMap trim_map coef_map)
open Found.Mot78 (combK map_comb sys_iff)

section
variable {R S : Type} (K : CRing R) (Z : ZTest K) (L : CRing S) (Z' : ZTest L) (phi : RHom K L)

theorem pm_cH (c : R) : (polMap K Z L Z' phi).f ((cH K Z).f c) = (cH L Z').f (phi.f c) :=
  mk_eq L Z' _ _ (trim_map K Z L phi [c])

theorem pm_X : (polMap K Z L Z' phi).f (X K Z) = X L Z' :=
  mk_eq L Z' _ _ (ext_trans L _ _ _ (trim_map K Z L phi [K.zero, K.one])
    (cons_congr L _ _ _ _ phi.zero (cons_congr L _ _ _ _ phi.one (ext_refl L []))))

theorem pm_lift1 : forall f : List R,
    (f.map (cH K Z).f).map (polMap K Z L Z' phi).f = (f.map phi.f).map (cH L Z').f
  | [] => rfl
  | c :: f => by
    show (polMap K Z L Z' phi).f ((cH K Z).f c) :: (f.map (cH K Z).f).map (polMap K Z L Z' phi).f =
      (cH L Z').f (phi.f c) :: (f.map phi.f).map (cH L Z').f
    rw [pm_cH K Z L Z' phi c, pm_lift1 f]

theorem pm_lift : forall gs : List (List R),
    (gs.map (fun g => g.map (cH K Z).f)).map (fun g => g.map (polMap K Z L Z' phi).f) =
      (gs.map (fun g => g.map phi.f)).map (fun g => g.map (cH L Z').f)
  | [] => rfl
  | g :: gs => by
    show (g.map (cH K Z).f).map (polMap K Z L Z' phi).f ::
        (gs.map (fun g => g.map (cH K Z).f)).map (fun g => g.map (polMap K Z L Z' phi).f) =
      (g.map phi.f).map (cH L Z').f :: (gs.map (fun g => g.map phi.f)).map (fun g => g.map (cH L Z').f)
    rw [pm_lift1 K Z L Z' phi g, pm_lift gs]

theorem len_mapped (n : Nat) : forall gs : List (List R), (forall h, h ∈ gs -> h.length = n + 1) ->
    forall h, h ∈ gs.map (fun g => g.map phi.f) -> h.length = n + 1
  | [], _, _, hh => nomatch hh
  | g :: gs, H, h, hh => by
    cases hh with
    | head => exact (DetN.len_map' _ g).trans (H g (List.Mem.head _))
    | tail _ h' => exact len_mapped n gs (fun h2 hm => H h2 (List.Mem.tail _ hm)) h h'

theorem pm_res (f : List R) (gs : List (List R)) (n N : Nat) :
    (polMap K Z L Z' phi).f (res (polRing K Z) (f.map (cH K Z).f)
      (combK (polRing K Z) (X K Z) (gs.map (fun g => g.map (cH K Z).f))) n N) =
    res (polRing L Z') ((f.map phi.f).map (cH L Z').f)
      (combK (polRing L Z') (X L Z') ((gs.map (fun g => g.map phi.f)).map (fun g => g.map (cH L Z').f))) n N := by
  rw [Found.Mot56.res_map (polRing K Z) (polRing L Z') (polMap K Z L Z' phi), pm_lift1 K Z L Z' phi f,
    map_comb (polRing K Z) (polRing L Z') (polMap K Z L Z' phi), pm_X K Z L Z' phi, pm_lift K Z L Z' phi gs]

end

section
variable {R S : Type} (K : CRing R) (Z : ZTest K) (F : Fld S) (phi : RHom K F.toCRing)

/-- Elimination of one variable from several equations with coefficients in any ring. -/
theorem gen_iff (Z' : ZTest F.toCRing) (closed : forall (h : List S) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f : List R) (n m : Nat) (hf : f.length = m + 2) (hc : phi.f (coef K f (m + 1)) = F.zero -> False)
    (g : List R) (gs : List (List R)) (hg : g.length = n + 1) (hgs : forall h, h ∈ gs -> h.length = n + 1) :
    (Exists fun a => evalU F.toCRing a (f.map phi.f) = F.zero /\
        forall h, h ∈ (g :: gs).map (fun g => g.map phi.f) -> evalU F.toCRing a h = F.zero) <->
      Ext F.toCRing ((res (polRing K Z) (f.map (cH K Z).f)
        (combK (polRing K Z) (X K Z) ((g :: gs).map (fun g => g.map (cH K Z).f))) n (n + (m + 1))).1.map phi.f) [] := by
  have hc' : coef F.toCRing (f.map phi.f) (m + 1) = F.zero -> False := by
    rw [coef_map K F.toCRing phi]
    exact hc
  have I := sys_iff F Z' closed (f.map phi.f) n m ((DetN.len_map' _ f).trans hf) hc' (g.map phi.f)
    (gs.map (fun g => g.map phi.f)) ((DetN.len_map' _ g).trans hg) (len_mapped K F.toCRing phi n gs hgs)
  have E := pm_res K Z F.toCRing Z' phi f (g :: gs) n (n + (m + 1))
  have T : Ext F.toCRing ((polMap K Z F.toCRing Z' phi).f (res (polRing K Z) (f.map (cH K Z).f)
        (combK (polRing K Z) (X K Z) ((g :: gs).map (fun g => g.map (cH K Z).f))) n (n + (m + 1)))).1
      ((res (polRing K Z) (f.map (cH K Z).f)
        (combK (polRing K Z) (X K Z) ((g :: gs).map (fun g => g.map (cH K Z).f))) n (n + (m + 1))).1.map phi.f) :=
    ext_mk F.toCRing Z' _
  rw [E] at T
  exact I.trans ⟨fun h => ext_trans F.toCRing _ _ _ (ext_symm F.toCRing _ _ T) h,
    fun h => ext_trans F.toCRing _ _ _ T h⟩

end

end Found.Mot79

#print axioms Found.Mot79.pm_cH
#print axioms Found.Mot79.pm_X
#print axioms Found.Mot79.pm_lift1
#print axioms Found.Mot79.pm_lift
#print axioms Found.Mot79.len_mapped
#print axioms Found.Mot79.pm_res
#print axioms Found.Mot79.gen_iff
