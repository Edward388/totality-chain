/-
  T330 piece 3332. found/Pnp3332 -- chain 3, step C3-7 s4 (18t-11h-12): window 4's slot compiler compF without the offset.
  compF R ps fac f off places the slots of f from slot off on, so its wires depend on off; a bottom-up fold over the
  formula code cannot see off. compRF compiles f once with relative wires: a wire is ((i, b), rel), and rel = true
  means slot i counted from the start of f. instW off / instS off place a relative wire / slot at off, shW k / shS k
  move relative wires by k. Placing compRF f at off gives compF f off exactly (compF_inst, compL_inst), so compF is
  computed by the fold compRF and one placement at the end.
    * WR, SR, instW, instS, shW, shS, piecesR, pwiresR, compRF, compRL, inst_sh, instS_sh,
      instW_neg, pieces_inst, pwires_inst, compF_inst, compL_inst.
  CIC dependence: none.
-/
import found.Pnp3050
import found.Pnp3088
import found.Pnp456
import found.Pnp2235
import found.Pnp563
namespace Found.Pnp3332
set_option autoImplicit false
open Found.Pnp815 (AF AFL dpA dpL)
open LibAccLayerC (GK LG)
open LibAccTimedSlots (Slot)
open LibAccToLC (tMain tPiece pieces pwires nPieces compF compL)
open LibAccPrimeList (idxOf)
open Found.Pnp456 (map_app')
open Found.Pnp2235 (map_map')
open Found.Pnp563 (map_congr')

/-- a relative wire: ((index, negated), relative to the start of the formula). -/
abbrev WR := (Nat × Bool) × Bool

/-- a relative slot. -/
abbrev SR := Nat × (GK × List WR)

def instW (off : Nat) (w : WR) : Nat × Bool := bif w.2 then (off + w.1.1, w.1.2) else w.1

def instS (off : Nat) (s : SR) : Slot := (s.1, (s.2.1, s.2.2.map (instW off)))

def shW (k : Nat) (w : WR) : WR := bif w.2 then ((k + w.1.1, w.1.2), true) else w

def shS (k : Nat) (s : SR) : SR := (s.1, (s.2.1, s.2.2.map (shW k)))

section
variable (R : Nat) (ps : List Nat) (fac : Nat -> List (Nat × Nat))

def piecesR (h : Nat) (ws : List WR) : List (Nat × Nat) -> List SR
  | [] => []
  | ke :: ks => (tPiece R h (idxOf ke.1 ps), (GK.modK (ke.1 + 1) ke.2, ws)) :: piecesR h ws ks

def pwiresR (s : Nat) : Nat -> List WR
  | 0 => []
  | c + 1 => ((s, false), true) :: pwiresR (s + 1) c

mutual
/-- the slots of f with relative wires, and its output wire. -/
def compRF : AF -> List SR × WR
  | .var i => ([], ((i, false), false))
  | .neg f => ((compRF f).1, (((compRF f).2.1.1, !(compRF f).2.1.2), (compRF f).2.2))
  | .andG l => ((compRL l).1 ++ [(tMain R (dpL l + 1), (GK.andK, (compRL l).2))], (((compRL l).1.length, false), true))
  | .orG l => ((compRL l).1 ++ [(tMain R (dpL l + 1), (GK.orK, (compRL l).2))], (((compRL l).1.length, false), true))
  | .modG m l => ((compRL l).1 ++ (piecesR R ps (dpL l + 1) (compRL l).2 (fac m) ++
      [(tMain R (dpL l + 1), (GK.orK, pwiresR (compRL l).1.length (nPieces (fac m))))]),
      (((compRL l).1.length + nPieces (fac m), false), true))
def compRL : AFL -> List SR × List WR
  | .nil => ([], [])
  | .cons f l => ((compRF f).1 ++ (compRL l).1.map (shS (compRF f).1.length),
      (compRF f).2 :: (compRL l).2.map (shW (compRF f).1.length))
end
end

theorem inst_sh (off k : Nat) : forall w : WR, instW off (shW k w) = instW (off + k) w
  | ((i, b), true) => congrArg (fun j => (j, b)) (Nat.add_assoc off k i).symm
  | ((_, _), false) => rfl

theorem instS_sh (off k : Nat) (s : SR) : instS off (shS k s) = instS (off + k) s :=
  congrArg (fun ws => (s.1, (s.2.1, ws))) ((map_map' (shW k) (instW off) s.2.2).trans (map_congr' _ _ (inst_sh off k) s.2.2))

theorem instW_neg (off : Nat) : forall w : WR, instW off ((w.1.1, !w.1.2), w.2) = ((instW off w).1, !(instW off w).2)
  | ((_, _), true) => rfl
  | ((_, _), false) => rfl

theorem pieces_inst (R : Nat) (ps : List Nat) (h off : Nat) (ws : List WR) : forall ks : List (Nat × Nat),
    (piecesR R ps h ws ks).map (instS off) = pieces R ps h (ws.map (instW off)) ks
  | [] => rfl
  | _ :: ks => congrArg (List.cons _) (pieces_inst R ps h off ws ks)

theorem pwires_inst (off : Nat) : forall (c s : Nat), (pwiresR s c).map (instW off) = pwires (off + s) c
  | 0, _ => rfl
  | c + 1, s => congrArg (List.cons (off + s, false)) (pwires_inst off c (s + 1))

section
variable (R : Nat) (ps : List Nat) (fac : Nat -> List (Nat × Nat))

mutual
/-- **placing the relative slots at off gives window 4's compF.** -/
theorem compF_inst : forall (f : AF) (off : Nat),
    compF R ps fac f off = ((compRF R ps fac f).1.map (instS off), instW off (compRF R ps fac f).2)
  | .var _, _ => rfl
  | .neg f, off => by
    show ((compF R ps fac f off).1, ((compF R ps fac f off).2.1, !(compF R ps fac f off).2.2)) = _
    rw [compF_inst f off]
    exact congrArg (fun w => ((compRF R ps fac f).1.map (instS off), w)) (instW_neg off (compRF R ps fac f).2).symm
  | .andG l, off => by
    show ((compL R ps fac l off).1 ++ [(tMain R (dpL l + 1), (GK.andK, (compL R ps fac l off).2))],
      (off + (compL R ps fac l off).1.length, false)) = _
    rw [compL_inst l off]
    show _ = (((compRL R ps fac l).1 ++ [(tMain R (dpL l + 1), (GK.andK, (compRL R ps fac l).2))]).map (instS off),
      (off + (compRL R ps fac l).1.length, false))
    rw [map_app', Found.Pnp3088.map_len]
    rfl
  | .orG l, off => by
    show ((compL R ps fac l off).1 ++ [(tMain R (dpL l + 1), (GK.orK, (compL R ps fac l off).2))],
      (off + (compL R ps fac l off).1.length, false)) = _
    rw [compL_inst l off]
    show _ = (((compRL R ps fac l).1 ++ [(tMain R (dpL l + 1), (GK.orK, (compRL R ps fac l).2))]).map (instS off),
      (off + (compRL R ps fac l).1.length, false))
    rw [map_app', Found.Pnp3088.map_len]
    rfl
  | .modG m l, off => by
    show ((compL R ps fac l off).1 ++ (pieces R ps (dpL l + 1) (compL R ps fac l off).2 (fac m) ++
      [(tMain R (dpL l + 1), (GK.orK, pwires (off + (compL R ps fac l off).1.length) (nPieces (fac m))))]),
      (off + (compL R ps fac l off).1.length + nPieces (fac m), false)) = _
    rw [compL_inst l off]
    show _ = (((compRL R ps fac l).1 ++ (piecesR R ps (dpL l + 1) (compRL R ps fac l).2 (fac m) ++
      [(tMain R (dpL l + 1), (GK.orK, pwiresR (compRL R ps fac l).1.length (nPieces (fac m))))])).map (instS off),
      (off + ((compRL R ps fac l).1.length + nPieces (fac m)), false))
    rw [map_app', map_app', Found.Pnp3088.map_len, pieces_inst, Nat.add_assoc]
    show _ = (_ ++ (_ ++ [(tMain R (dpL l + 1), (GK.orK, (pwiresR (compRL R ps fac l).1.length (nPieces (fac m))).map (instW off)))]), _)
    rw [pwires_inst]
theorem compL_inst : forall (l : AFL) (off : Nat),
    compL R ps fac l off = ((compRL R ps fac l).1.map (instS off), (compRL R ps fac l).2.map (instW off))
  | .nil, _ => rfl
  | .cons f l, off => by
    show ((compF R ps fac f off).1 ++ (compL R ps fac l (off + (compF R ps fac f off).1.length)).1,
      (compF R ps fac f off).2 :: (compL R ps fac l (off + (compF R ps fac f off).1.length)).2) = _
    rw [compF_inst f off, Found.Pnp3088.map_len, compL_inst l]
    show _ = (((compRF R ps fac f).1 ++ (compRL R ps fac l).1.map (shS (compRF R ps fac f).1.length)).map (instS off),
      instW off (compRF R ps fac f).2 :: ((compRL R ps fac l).2.map (shW (compRF R ps fac f).1.length)).map (instW off))
    rw [map_app', map_map', map_map', map_congr' _ _ (instS_sh off (compRF R ps fac f).1.length),
      map_congr' _ _ (inst_sh off (compRF R ps fac f).1.length)]
end
end

end Found.Pnp3332

#print axioms Found.Pnp3332.inst_sh
#print axioms Found.Pnp3332.instS_sh
#print axioms Found.Pnp3332.instW_neg
#print axioms Found.Pnp3332.pieces_inst
#print axioms Found.Pnp3332.pwires_inst
#print axioms Found.Pnp3332.compF_inst
#print axioms Found.Pnp3332.compL_inst
