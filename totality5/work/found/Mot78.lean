/-
  T333 piece Mot78. found/Mot78 -- the resultant system as finitely many polynomial equations:
  over an algebraically closed field F, the polynomials f, g_0, ..., g_k in F[x] have a common root
  iff the resultant R(t) = Res_x(f, g_0 + t g_1 + ... + t^k g_k), computed in F[t][x], is the zero
  polynomial of F[t] (all of its finitely many coefficients vanish).

  Lift the coefficients by constants (Mot62 cH) and put t = X; evaluation at t = b (Mot61 evH)
  commutes with the resultant (Mot56 res_map), with sums and scalings (map_addE, Mot63 map_scal,
  map_comb), takes constants back (evcH, map_back, lift_back) and X to b (evX), so R(b) is the
  resultant of Mot77 at t = b (evR). Mot77 multi_iff and Mot74 poly_zero finish (sys_iff).
    * combK; comb_eq, evcH, evX, map_addE, map_comb, map_back, lift_back, evR, sys_iff.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot77

namespace Found.Mot78

open DetChain (CRing add_zero' mul_zero)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU res)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal)
open Found.Mot60 (ZTest PolT polRing)
open Found.Mot61 (evH ev_trim)
open Found.Mot62 (cH X)
open Found.Mot69 (ev_ext)
open Found.Mot74 (poly_zero)
open Found.Mot76 (comb)
open Found.Mot77 (multi_iff)

/-- g_0 + t g_1 + ... + t^k g_k over any commutative ring. -/
def combK {R : Type} (K : CRing R) (t : R) : List (List R) -> List R
  | [] => []
  | g :: gs => addR K g (scal K t (combK K t gs))

theorem comb_eq {R : Type} (F : Fld R) (t : R) : forall gs : List (List R), comb F t gs = combK F.toCRing t gs
  | [] => rfl
  | g :: gs => congrArg (fun c => addR F.toCRing g (scal F.toCRing t c)) (comb_eq F t gs)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

theorem evcH (b c : R) : (evH K Z b).f ((cH K Z).f c) = c := by
  show evalU K b (Found.Mot57.trim Z.isZ [c]) = c
  rw [ev_trim K Z b [c]]
  show K.add c (K.mul b K.zero) = c
  rw [mul_zero, add_zero']

theorem evX (b : R) : (evH K Z b).f (X K Z) = b := by
  show evalU K b (Found.Mot57.trim Z.isZ [K.zero, K.one]) = b
  rw [ev_trim K Z b [K.zero, K.one]]
  show K.add K.zero (K.mul b (K.add K.one (K.mul b K.zero))) = b
  rw [mul_zero, add_zero', K.mul_comm, K.one_mul, K.zero_add]

theorem map_back (b : R) : forall f : List R, (f.map (cH K Z).f).map (evH K Z b).f = f
  | [] => rfl
  | c :: f => by
    show (evH K Z b).f ((cH K Z).f c) :: (f.map (cH K Z).f).map (evH K Z b).f = c :: f
    rw [evcH K Z b c, map_back b f]

theorem lift_back (b : R) : forall gs : List (List R),
    (gs.map (fun g => g.map (cH K Z).f)).map (fun g => g.map (evH K Z b).f) = gs
  | [] => rfl
  | g :: gs => by
    show (g.map (cH K Z).f).map (evH K Z b).f :: (gs.map (fun g => g.map (cH K Z).f)).map (fun g => g.map (evH K Z b).f) = g :: gs
    rw [map_back K Z b g, lift_back b gs]

end

section
variable {R S : Type} (K : CRing R) (L : CRing S) (phi : RHom K L)

theorem map_addE : forall p q : List R, (addR K p q).map phi.f = addR L (p.map phi.f) (q.map phi.f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: p, b :: q => by
    show phi.f (K.add a b) :: (addR K p q).map phi.f = L.add (phi.f a) (phi.f b) :: addR L (p.map phi.f) (q.map phi.f)
    rw [phi.add, map_addE p q]

theorem map_comb (t : R) : forall gs : List (List R),
    (combK K t gs).map phi.f = combK L (phi.f t) (gs.map (fun g => g.map phi.f))
  | [] => rfl
  | g :: gs => by
    show (addR K g (scal K t (combK K t gs))).map phi.f = addR L (g.map phi.f) (scal L (phi.f t) (combK L (phi.f t) (gs.map (fun g => g.map phi.f))))
    rw [map_addE K L phi, Found.Mot63.map_scal K L phi, map_comb t gs]

end

section
variable {R : Type} (F : Fld R) (Z : ZTest F.toCRing)

theorem evR (f : List R) (gs : List (List R)) (n N : Nat) (b : R) :
    evalU F.toCRing b (res (polRing F.toCRing Z) (f.map (cH F.toCRing Z).f)
      (combK (polRing F.toCRing Z) (X F.toCRing Z) (gs.map (fun g => g.map (cH F.toCRing Z).f))) n N).1 =
      res F.toCRing f (comb F b gs) n N := by
  show (evH F.toCRing Z b).f (res (polRing F.toCRing Z) _ _ n N) = _
  rw [Found.Mot56.res_map (polRing F.toCRing Z) F.toCRing (evH F.toCRing Z b), map_back F.toCRing Z b f,
    map_comb (polRing F.toCRing Z) F.toCRing (evH F.toCRing Z b), evX F.toCRing Z b, lift_back F.toCRing Z b gs,
    comb_eq F b gs]

/-- Common root iff the resultant system (finitely many coefficients in F[t]) vanishes. -/
theorem sys_iff (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f : List R) (n m : Nat) (hf : f.length = m + 2) (hc : coef F.toCRing f (m + 1) = F.zero -> False)
    (g : List R) (gs : List (List R)) (hg : g.length = n + 1) (hgs : forall h, h ∈ gs -> h.length = n + 1) :
    (Exists fun a => evalU F.toCRing a f = F.zero /\ forall h, h ∈ g :: gs -> evalU F.toCRing a h = F.zero) <->
      Ext F.toCRing (res (polRing F.toCRing Z) (f.map (cH F.toCRing Z).f)
        (combK (polRing F.toCRing Z) (X F.toCRing Z) ((g :: gs).map (fun g => g.map (cH F.toCRing Z).f)))
        n (n + (m + 1))).1 [] :=
  (multi_iff F closed f n m hf hc g gs hg hgs).trans
    ⟨fun H => poly_zero F closed _ (fun b => (evR F Z f (g :: gs) n _ b).trans (H b)),
     fun E t => (evR F Z f (g :: gs) n _ t).symm.trans (ev_ext F.toCRing t _ [] E)⟩

end

end Found.Mot78

#print axioms Found.Mot78.comb_eq
#print axioms Found.Mot78.evcH
#print axioms Found.Mot78.evX
#print axioms Found.Mot78.map_back
#print axioms Found.Mot78.lift_back
#print axioms Found.Mot78.map_addE
#print axioms Found.Mot78.map_comb
#print axioms Found.Mot78.evR
#print axioms Found.Mot78.sys_iff
