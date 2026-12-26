/-
  T330 piece 2789. found/Pnp2789 -- H67 path (i), piece K6f-21h2: the fill point as one more point record.
  The fill formulas FF and the value formula vF (Pnp2787) are appended to the circuit C2 as gates (addR). Their wires
  form one more record recR = (wires C2.length .. C2.length + |FF| - 1, value wire C2.length + |FF|): the record reads
  the evaluated fill point (read_recR) and its value wire carries the value bit (val_recR). The old records keep
  their wires and values (rec_keep), so the records W ++ [recR] satisfy the record invariants of Pnp2779 on the
  longer circuit whenever ev vF = f (ev FF) (recs_add); their points are ps ++ [fill] (pts_add).
    * addR, recR, rng_congr, eval_addR, read_recR, val_recR, rec_keep, recs_add, map_appA, pts_add.
  CIC dependence: none.
-/
import found.Pnp2787
namespace Found.Pnp2789
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV evalC)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB)
open Found.Pnp2711 (rngC)

def addR (C2 : Circ) (FF : List V) (vF : V) : Circ := C2 ++ (FF ++ [vF])

def recR (C2 : Circ) (FF : List V) : Prod (List Nat) Nat :=
  (rngC C2.length (mapL (evV (fun _ => false)) FF), C2.length + FF.length)

theorem rng_congr : forall (K : Nat) (y y' : List Bool), y.length = y'.length -> rngC K y = rngC K y'
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => Nat.noConfusion h
  | _, _ :: _, [], h => Nat.noConfusion h
  | K, _ :: y, _ :: y', h => by
    show K :: rngC (K + 1) y = K :: rngC (K + 1) y'
    rw [rng_congr (K + 1) y y' (Nat.succ.inj h)]

theorem eval_addR (x : Nat -> Bool) (C2 : Circ) (FF : List V) (vF : V)
    (hR : forall f, List.Mem f (FF ++ [vF]) -> RB C2.length f) :
    evalC x (addR C2 FF vF) = evalC x C2 ++ (mapL (evV (rdV x (evalC x C2))) FF ++ [evV (rdV x (evalC x C2)) vF]) := by
  unfold addR
  rw [Found.Pnp679.evalC_app]
  have hR' : forall f, List.Mem f (FF ++ [vF]) -> RB (evalC x C2).length f := by
    rw [Found.Pnp2697.len_evalC]
    exact hR
  rw [Found.Pnp2696.acc_flat x (evalC x C2) (FF ++ [vF]) hR', Found.Pnp2694.mapL_app]
  rfl

theorem read_recR (x : Nat -> Bool) (C2 : Circ) (FF : List V) (vF : V)
    (hR : forall f, List.Mem f (FF ++ [vF]) -> RB C2.length f) :
    Found.Pnp2712.readW x (evalC x (addR C2 FF vF)) (recR C2 FF).1 = mapL (evV (rdV x (evalC x C2))) FF := by
  rw [eval_addR x C2 FF vF hR]
  unfold Found.Pnp2712.readW recR
  rw [rng_congr C2.length _ (mapL (evV (rdV x (evalC x C2))) FF)
      (by rw [Found.Pnp2694.len_mapL, Found.Pnp2694.len_mapL]),
    <- Found.Pnp2697.len_evalC x C2]
  exact Found.Pnp2711.read_rng x _ (evalC x C2) [evV (rdV x (evalC x C2)) vF]

theorem val_recR (x : Nat -> Bool) (C2 : Circ) (FF : List V) (vF : V)
    (hR : forall f, List.Mem f (FF ++ [vF]) -> RB C2.length f) :
    rdV x (evalC x (addR C2 FF vF)) (.inr (recR C2 FF).2) = evV (rdV x (evalC x C2)) vF := by
  rw [eval_addR x C2 FF vF hR]
  show rdW (evalC x C2 ++ (mapL (evV (rdV x (evalC x C2))) FF ++ [evV (rdV x (evalC x C2)) vF])) (C2.length + FF.length) = _
  rw [<- Found.Pnp2697.len_evalC x C2, Found.Pnp2317.rdW_app_len,
    show FF.length = (mapL (evV (rdV x (evalC x C2))) FF).length from (Found.Pnp2694.len_mapL _ FF).symm,
    Found.Pnp2596.rdW_app_len]

theorem rec_keep (x : Nat -> Bool) (C2 : Circ) (FF : List V) (vF : V)
    (hR : forall f, List.Mem f (FF ++ [vF]) -> RB C2.length f) (p : Prod (List Nat) Nat)
    (hp : (forall w, List.Mem w p.1 -> w < C2.length) /\ p.2 < C2.length) :
    rdV x (evalC x (addR C2 FF vF)) (.inr p.2) = rdV x (evalC x C2) (.inr p.2) /\
    Found.Pnp2712.readW x (evalC x (addR C2 FF vF)) p.1 = Found.Pnp2712.readW x (evalC x C2) p.1 := by
  refine ⟨Found.Pnp2764.pres_app x C2 (FF ++ [vF]) p.2 hp.2, ?_⟩
  rw [eval_addR x C2 FF vF hR]
  exact Found.Pnp2712.read_ext x (evalC x C2) _ p.1 (fun w hw => by rw [Found.Pnp2697.len_evalC]; exact hp.1 w hw)

/-- **The records with the fill record satisfy the invariants.** -/
theorem recs_add (x : Nat -> Bool) (f : List Bool -> Bool) (C2 : Circ) (FF : List V) (vF : V)
    (hR : forall f, List.Mem f (FF ++ [vF]) -> RB C2.length f)
    (hvF : evV (rdV x (evalC x C2)) vF = f (mapL (evV (rdV x (evalC x C2))) FF))
    (W : List (Prod (List Nat) Nat))
    (hWK : forall p, List.Mem p W -> (forall w, List.Mem w p.1 -> w < C2.length) /\ p.2 < C2.length)
    (hv : forall p, List.Mem p W -> rdV x (evalC x C2) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x C2) p.1)) :
    forall p, List.Mem p (W ++ [recR C2 FF]) ->
      rdV x (evalC x (addR C2 FF vF)) (.inr p.2) = f (Found.Pnp2712.readW x (evalC x (addR C2 FF vF)) p.1) := by
  intro p hp
  cases Found.Pnp2691.mem_app_inv p W [recR C2 FF] hp with
  | inl h =>
    obtain ⟨e1, e2⟩ := rec_keep x C2 FF vF hR p (hWK p h)
    rw [e1, e2]
    exact hv p h
  | inr h =>
    have e : p = recR C2 FF := Found.Pnp2783.mem_one p _ h
    rw [e, val_recR x C2 FF vF hR, read_recR x C2 FF vF hR]
    exact hvF

theorem map_appA {A B : Type} (h : A -> B) : forall (l1 l2 : List A), (l1 ++ l2).map h = l1.map h ++ l2.map h
  | [], _ => rfl
  | a :: l1, l2 => congrArg (h a :: ·) (map_appA h l1 l2)

theorem pts_add (x : Nat -> Bool) (C2 : Circ) (FF : List V) (vF : V)
    (hR : forall f, List.Mem f (FF ++ [vF]) -> RB C2.length f) (W : List (Prod (List Nat) Nat))
    (hWK : forall p, List.Mem p W -> (forall w, List.Mem w p.1 -> w < C2.length) /\ p.2 < C2.length) :
    (W ++ [recR C2 FF]).map (fun p => Found.Pnp2712.readW x (evalC x (addR C2 FF vF)) p.1) =
      W.map (fun p => Found.Pnp2712.readW x (evalC x C2) p.1) ++ [mapL (evV (rdV x (evalC x C2))) FF] := by
  rw [map_appA _ W [recR C2 FF]]
  rw [Found.Pnp2712.map_ext_mem _ _ W (fun p hp => (rec_keep x C2 FF vF hR p (hWK p hp)).2)]
  show _ ++ [Found.Pnp2712.readW x (evalC x (addR C2 FF vF)) (recR C2 FF).1] = _
  rw [read_recR x C2 FF vF hR]

end Found.Pnp2789

#print axioms Found.Pnp2789.rng_congr
#print axioms Found.Pnp2789.eval_addR
#print axioms Found.Pnp2789.read_recR
#print axioms Found.Pnp2789.val_recR
#print axioms Found.Pnp2789.rec_keep
#print axioms Found.Pnp2789.recs_add
#print axioms Found.Pnp2789.map_appA
#print axioms Found.Pnp2789.pts_add
