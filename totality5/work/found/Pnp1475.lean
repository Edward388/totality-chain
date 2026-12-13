/-
  T330 piece 1475. found/Pnp1475 -- the local rule does not see padding (route (a)-2, PNP_MAP note 91
  progress 107): a witness item carries its own output cells padded with none cells (Pnp1365.out_F2),
  while the recursive value list (Pnp1472) carries the exact node values. The window configuration of a
  block reads a predecessor value only through nthC of its output cell lists and the pc of the first
  predecessor value (rdC of Pnp743, winCfg of Pnp746), and nthC does not see none cells appended at the
  end (nthC_pad). So predecessor value lists that agree up to such padding (PadVs) give the same rdC
  (rdC_pad), equivalent window configurations (win_pad), the same output cells (outC_pad, outL_pad) and
  the same F2 value (F2_pad).

  PadO, PadV, PadVs; nthC_nN, nthC_pad, pad_refl, rdC_pad, win_pad, outC_pad, outL_pad, F2_pad.
    * PadO, PadVs; nthC_pad, rdC_pad, F2_pad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1474
import found.Pnp1365
import found.Pnp1261
import found.Pnp1262

namespace Found.Pnp1475

open Found.Pnp774 (IIns)
open Found.Pnp20 (Cfg Eqv)
open Found.Pnp1237 (irunW)
open Found.Pnp1262 (run_eqv)
open Found.Pnp731 (nthC)
open Found.Pnp738 (mkL)
open Found.Pnp741 (nthA)
open Found.Pnp743 (Val v0 nthLL rdC gLL)
open Found.Pnp746 (winCfg mkL_congr)
open Found.Pnp749 (fL)
open Found.Pnp753 (fL_congr)
open Found.Pnp750 (skN skL_congr)
open Found.Pnp752 (V2 mapFst gLL_congr)
open Found.Pnp1259 (outC outL)
open Found.Pnp1261 (F2)
open Found.Pnp1346 (appO nN)
open Found.Pnp740 (nthP)

/-- l' is l followed by none cells. -/
def PadO (l l' : List (Option Bool)) : Prop := Exists fun k' => l' = appO l (nN k')

/-- Two values with the same pc whose register output lists agree up to padding. -/
def PadV (v v' : Val) : Prop := v.1 = v'.1 /\ forall r, PadO (nthLL v.2 r) (nthLL v'.2 r)

/-- Two predecessor value lists that agree up to padding at every position. -/
def PadVs (vs vs' : List Val) : Prop := forall i, PadV (nthA v0 vs i) (nthA v0 vs' i)

theorem nthC_nN : forall k' i, nthC (nN k') i = none
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | k' + 1, i + 1 => nthC_nN k' i

theorem nthC_pad (k' : Nat) : forall (l : List (Option Bool)) (i : Nat), nthC (appO l (nN k')) i = nthC l i
  | [], i => nthC_nN k' i
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nthC_pad k' l i

theorem pad_refl (vs : List Val) : PadVs vs vs := fun _ => ⟨rfl, fun _ => ⟨0, (app_nil _).symm⟩⟩
where
  app_nil : forall l : List (Option Bool), appO l (nN 0) = l
    | [] => rfl
    | c :: l => congrArg (List.cons c) (app_nil l)

theorem padO_nth (l l' : List (Option Bool)) (h : PadO l l') (i : Nat) : nthC l' i = nthC l i := by
  obtain ⟨k', e⟩ := h
  rw [e]
  exact nthC_pad k' l i

theorem rdC_pad (c : Cfg) (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vs vs' : List Val) (h : PadVs vs vs')
    (w r i : Nat) : rdC c b H vs w r i = rdC c b H vs' w r i := by
  unfold rdC
  split
  · rfl
  · exact (padO_nth _ _ ((h _).2 r) _).symm

theorem win_pad (c : Cfg) (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vs vs' : List Val) (h : PadVs vs vs')
    (w : Nat) : Eqv (winCfg c b H vs w) (winCfg c b H vs' w) :=
  ⟨(h 0).1, fun r => mkL_congr _ _ _ (fun _ _ => rdC_pad c b H vs vs' h w r _)⟩

theorem outC_pad (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat) (c : Cfg)
    (H : Nat -> List (Prod Nat Nat)) (vs vs' : List Val) (h : PadVs vs vs') (w r i : Nat) :
    outC mw xw p bb sz c H vs w r i = outC mw xw p bb sz c H vs' w r i := by
  unfold outC
  rw [rdC_pad c sz H vs vs' h w r i, (run_eqv mw xw p bb _ _ (win_pad c sz H vs vs' h w)).2 r]

theorem outL_pad (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat) (c : Cfg)
    (H : Nat -> List (Prod Nat Nat)) (vs vs' : List Val) (h : PadVs vs vs') (w r : Nat) :
    outL mw xw p bb sz c H vs w r = outL mw xw p bb sz c H vs' w r := by
  unfold outL
  rw [(run_eqv mw xw p bb _ _ (win_pad c sz H vs vs' h w)).2 r]
  exact fL_congr _ _ _ _ (fun i => outC_pad mw xw p bb sz c H vs vs' h w r i)

/-- F2 sees the predecessor values only up to padding of their output cells. -/
theorem F2_pad (mw : Nat) (xw : List (List Bool)) (p : List IIns) (bb sz : Nat) (c : Cfg) (k : Nat)
    (H : Nat -> List (Prod Nat Nat)) : forall (j : Nat) (vs vs' : List V2), PadVs (mapFst vs) (mapFst vs') ->
      F2 mw xw p bb sz c k H j vs = F2 mw xw p bb sz c k H j vs'
  | 0, _, _, _ => rfl
  | j + 1, vs, vs', h => by
    have e := run_eqv mw xw p bb _ _ (win_pad c sz H (mapFst vs) (mapFst vs') h (j + 1))
    show (((irunW mw xw p bb (winCfg c sz H (mapFst vs) (j + 1))).pc,
        gLL (fun r => outL mw xw p bb sz c H (mapFst vs) (j + 1) r) k),
        skN sz (fun r => (nthP (H (j + 1)) r).1 + ((irunW mw xw p bb (winCfg c sz H (mapFst vs) (j + 1))).regs r).length) k) =
      (((irunW mw xw p bb (winCfg c sz H (mapFst vs') (j + 1))).pc,
        gLL (fun r => outL mw xw p bb sz c H (mapFst vs') (j + 1) r) k),
        skN sz (fun r => (nthP (H (j + 1)) r).1 + ((irunW mw xw p bb (winCfg c sz H (mapFst vs') (j + 1))).regs r).length) k)
    rw [e.1, gLL_congr _ _ k (fun r _ => outL_pad mw xw p bb sz c H (mapFst vs) (mapFst vs') h (j + 1) r)]
    have s : skN sz (fun r => (nthP (H (j + 1)) r).1 + ((irunW mw xw p bb (winCfg c sz H (mapFst vs) (j + 1))).regs r).length) k =
        skN sz (fun r => (nthP (H (j + 1)) r).1 + ((irunW mw xw p bb (winCfg c sz H (mapFst vs') (j + 1))).regs r).length) k :=
      skL_congr _ _ k (fun r _ => by
        have hh : (nthP (H (j + 1)) r).1 + ((irunW mw xw p bb (winCfg c sz H (mapFst vs) (j + 1))).regs r).length =
            (nthP (H (j + 1)) r).1 + ((irunW mw xw p bb (winCfg c sz H (mapFst vs') (j + 1))).regs r).length := by
          rw [e.2 r]
        exact congrArg (fun t => (t - sz, t - (t - sz))) hh)
    rw [s]

end Found.Pnp1475

#print axioms Found.Pnp1475.nthC_nN
#print axioms Found.Pnp1475.nthC_pad
#print axioms Found.Pnp1475.pad_refl
#print axioms Found.Pnp1475.padO_nth
#print axioms Found.Pnp1475.rdC_pad
#print axioms Found.Pnp1475.win_pad
#print axioms Found.Pnp1475.outC_pad
#print axioms Found.Pnp1475.outL_pad
#print axioms Found.Pnp1475.F2_pad
