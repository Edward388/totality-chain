/-
  lib/acc/AccGatePolL.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, statement S2 of window 5): the
  polynomial of one gate of a layered circuit (AccLayerC) over the layer below, for a layer prime p = k + 1. In the wire
  variables 0 … c-1: modK (k+1) e is modPeI, orK / andK are the Razborov–Smolensky polynomials orRS / andRS with a
  seed tuple, passK is the first wire variable; the wires (with their flags) are then substituted (AccWirePol). At a
  0/1 point of the layer below the balanced residue mod p is the gate value, for every seed at which the gate's
  bad-seed indicator vanishes (no condition for modK and passK).
    rangeFrom, lB_range       the wire variables and their values
    gatePolW, gatePol         gate polynomial in the wire variables / over the layer below
    gateBad                   bad-seed indicator of the gate at the layer-below values
    gate_ok                   bmod (k+1) (evalI (gatePol k g s) (ptL vals)) = bInt (evG vals g)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWirePol
import lib.acc.AccSeedMatch
import lib.acc.AccToLC

namespace LibAccGatePolL
open LibMod LibInt LibZp LibAccMultilin LibAccFermatInd LibAccEsymB LibAccBMod LibAccEvalI LibAccGateI LibAccOrRS
  LibAccAndRS LibAccRSFail LibAccSeedMatch LibAccSubstI LibAccLayerC LibAccWirePol LibAccRSCount

/-- i, i+1, …, i+c-1. -/
def rangeFrom (i : Nat) : Nat → List Nat
  | 0 => []
  | c + 1 => i :: rangeFrom (i + 1) c

theorem lB_shift (f : Nat → Bool) : ∀ (i c : Nat), lB (fun j => f (j + 1)) (rangeFrom i c) = lB f (rangeFrom (i + 1) c)
  | _, 0 => rfl
  | i, c + 1 => by
    show f (i + 1) :: lB (fun j => f (j + 1)) (rangeFrom (i + 1) c) = f (i + 1) :: lB f (rangeFrom (i + 1 + 1) c)
    rw [lB_shift f (i + 1) c]

/-- **The wire variables read the wire values.** -/
theorem lB_range : ∀ wv : List Bool, lB (nthB wv) (rangeFrom 0 wv.length) = wv
  | [] => rfl
  | a :: wv => by
    show nthB (a :: wv) 0 :: lB (nthB (a :: wv)) (rangeFrom 1 wv.length) = a :: wv
    rw [← lB_shift (nthB (a :: wv)) 0 wv.length]
    show a :: lB (nthB wv) (rangeFrom 0 wv.length) = a :: wv
    rw [lB_range wv]

theorem anyT_orL : ∀ l : List Bool, anyT l = orL l
  | [] => rfl
  | b :: l => by show (b || anyT l) = (b || orL l); rw [anyT_orL l]

theorem andT_andL : ∀ l : List Bool, andT l = andL l
  | [] => rfl
  | b :: l => by show (b && andT l) = (b && andL l); rw [andT_andL l]

theorem len_wvals (vals : List Bool) : ∀ ws : List (Nat × Bool), (wvals vals ws).length = ws.length
  | [] => rfl
  | _ :: ws => by show (wvals vals ws).length + 1 = ws.length + 1; rw [len_wvals vals ws]

/-- gate polynomial in the wire variables 0 … c-1 (layer prime k + 1, seed tuple s for OR / AND). -/
def gatePolW (k : Nat) (g : LG) (s : List (List Nat)) : PolI :=
  match g.1 with
  | .andK => andRS k (rangeFrom 0 g.2.length) s
  | .orK => orRS k (rangeFrom 0 g.2.length) s
  | .passK => (match g.2.length with | 0 => [] | _ + 1 => varI 0)
  | .modK _ e => modPeI k e (rangeFrom 0 g.2.length)

/-- gate polynomial over the layer below. -/
def gatePol (k : Nat) (g : LG) (s : List (List Nat)) : PolI := substI (wireQ g.2) (gatePolW k g s)

/-- bad-seed indicator of the gate at the values of the layer below. -/
def gateBad (k : Nat) (g : LG) (vals : List Bool) (s : List (List Nat)) : Nat :=
  match g.1 with
  | .andK => andBad (k + 1) (nthB (wvals vals g.2)) (rangeFrom 0 g.2.length) s
  | .orK => orBad (k + 1) (lB (nthB (wvals vals g.2)) (rangeFrom 0 g.2.length)) s
  | .passK => 0
  | .modK _ _ => 0

section
variable {k : Nat} (hk : 1 ≤ k) (hp : Prime1 k)

include hk hp in
/-- **A gate polynomial gives the gate value mod p at a good seed.** -/
theorem gate_ok (g : LG) (s : List (List Nat)) (vals : List Bool)
    (hmod : ∀ p e, g.1 = GK.modK p e → p = k + 1) (hb : gateBad k g vals s = 0) :
    bmod (k + 1) (evalI (gatePol k g s) (ptL vals)) = bInt (evG vals g) := by
  unfold gatePol
  rw [evalI_wireQ]
  have hl : (wvals vals g.2).length = g.2.length := len_wvals vals g.2
  match g with
  | (.andK, ws) =>
    have h := and_good hk hp (rangeFrom 0 ws.length) s (nthB (wvals vals ws)) hb
    show bmod (k + 1) (evalI (andRS k (rangeFrom 0 ws.length) s) (vB (nthB (wvals vals ws)))) = bInt (andL (wvals vals ws))
    rw [h]
    have hl' : (wvals vals ws).length = ws.length := hl
    rw [← hl', lB_range, andT_andL]
  | (.orK, ws) =>
    have h := or_good hk hp (rangeFrom 0 ws.length) s (nthB (wvals vals ws)) hb
    show bmod (k + 1) (evalI (orRS k (rangeFrom 0 ws.length) s) (vB (nthB (wvals vals ws)))) = bInt (orL (wvals vals ws))
    rw [h]
    have hl' : (wvals vals ws).length = ws.length := hl
    rw [← hl', lB_range, anyT_orL]
  | (.passK, ws) =>
    match ws with
    | [] =>
      show bmod (k + 1) 0 = bInt false
      exact bmod_bInt hk false
    | w :: ws =>
      show bmod (k + 1) (evalI (varI 0) (vB (nthB (wvals vals (w :: ws))))) = bInt (nthB (wvals vals (w :: ws)) 0)
      exact var_val hk 0 _
  | (.modK p e, ws) =>
    have hpk : p = k + 1 := hmod p e rfl
    have h := modPe_val hk hp e (rangeFrom 0 ws.length) (nthB (wvals vals ws))
    show bmod (k + 1) (evalI (modPeI k e (rangeFrom 0 ws.length)) (vB (nthB (wvals vals ws)))) =
      bInt (modB (p ^ e) (cntB (wvals vals ws)))
    rw [h, hpk]
    have hl' : (wvals vals ws).length = ws.length := hl
    rw [← hl', lB_range, LibAccToLC.pp_pow]

end

end LibAccGatePolL

#print axioms LibAccGatePolL.lB_shift
#print axioms LibAccGatePolL.lB_range
#print axioms LibAccGatePolL.anyT_orL
#print axioms LibAccGatePolL.andT_andL
#print axioms LibAccGatePolL.len_wvals
#print axioms LibAccGatePolL.gate_ok
