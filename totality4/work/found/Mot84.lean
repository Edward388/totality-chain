/-
  T333 piece Mot84. found/Mot84 -- the projection X x P^1 -> X is closed, in resultant form: for a
  ring map phi : K -> F into an algebraically closed field (for K = F[y_1, ..., y_r], evaluation at
  a point b), with phi f /= 0, the mapped forms f, g_0, ..., g_k have a common zero in P^1 iff
  every coefficient of the resultant system R(t) = Res_x(f, g_0 + t g_1 + ... + t^k g_k) in K[t]
  maps to 0. No condition on the top coefficient is needed, so the image of the common zero set is
  exactly the common zero set of the finitely many coefficients of R (outside the locus phi f = 0).

  Mot83 proj_multi turns the common zero into "Res = 0 for every t", which is the vanishing of the
  F[t]-resultant system (Mot78 evR, Mot74 poly_zero, Mot69 ev_ext), and that system is the image of
  R under polMap phi (Mot79 pm_res, Mot60 ext_mk).
    * all_t_iff, proj_gen.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot83

namespace Found.Mot84

open DetChain (CRing)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU res)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext ext_trans ext_symm)
open Found.Mot60 (ZTest polRing ext_mk)
open Found.Mot62 (cH X)
open Found.Mot63 (polMap)
open Found.Mot69 (ev_ext)
open Found.Mot74 (poly_zero)
open Found.Mot76 (comb)
open Found.Mot78 (combK evR)
open Found.Mot79 (pm_res len_mapped)
open Found.Mot83 (proj_multi)

section
variable {R : Type} (F : Fld R) (Z : ZTest F.toCRing)

/-- Res = 0 for every t iff the F[t]-resultant system vanishes. -/
theorem all_t_iff (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f : List R) (gs : List (List R)) (n N : Nat) :
    (forall t, res F.toCRing f (comb F t gs) n N = F.zero) <->
      Ext F.toCRing (res (polRing F.toCRing Z) (f.map (cH F.toCRing Z).f)
        (combK (polRing F.toCRing Z) (X F.toCRing Z) (gs.map (fun g => g.map (cH F.toCRing Z).f))) n N).1 [] :=
  ⟨fun H => poly_zero F closed _ (fun b => (evR F Z f gs n N b).trans (H b)),
   fun E t => (evR F Z f gs n N t).symm.trans (ev_ext F.toCRing t _ [] E)⟩

end

section
variable {R S : Type} (K : CRing R) (Z : ZTest K) (F : Fld S) (phi : RHom K F.toCRing)

/-- Closedness of the projection along P^1, in resultant form. -/
theorem proj_gen (Z' : ZTest F.toCRing) (closed : forall (h : List S) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f : List R) (n m : Nat) (hf : f.length = m + 2) (hnz : Ext F.toCRing (f.map phi.f) [] -> False)
    (g : List R) (gs : List (List R)) (hg : g.length = n + 1) (hgs : forall h, h ∈ gs -> h.length = n + 1) :
    ((Exists fun a => evalU F.toCRing a (f.map phi.f) = F.zero /\
        forall h, h ∈ (g :: gs).map (fun g => g.map phi.f) -> evalU F.toCRing a h = F.zero) \/
      (coef F.toCRing (f.map phi.f) (m + 1) = F.zero /\
        forall h, h ∈ (g :: gs).map (fun g => g.map phi.f) -> coef F.toCRing h n = F.zero)) <->
      Ext F.toCRing ((res (polRing K Z) (f.map (cH K Z).f)
        (combK (polRing K Z) (X K Z) ((g :: gs).map (fun g => g.map (cH K Z).f))) n (n + (m + 1))).1.map phi.f) [] := by
  have I := (proj_multi F closed (f.map phi.f) n m ((DetN.len_map' _ f).trans hf) hnz (g.map phi.f)
    (gs.map (fun g => g.map phi.f)) ((DetN.len_map' _ g).trans hg) (len_mapped K F.toCRing phi n gs hgs)).trans
    (all_t_iff F Z' closed (f.map phi.f) ((g :: gs).map (fun g => g.map phi.f)) n (n + (m + 1)))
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

end Found.Mot84

#print axioms Found.Mot84.all_t_iff
#print axioms Found.Mot84.proj_gen
