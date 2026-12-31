/-
  lib/acc/AccLayerC.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, statement S1 of window 5, corrected
  form): layered circuits with negation flags on the wires. A gate reads wires (index into the layer below, flag); the
  wire value is the value below xor the flag; a missing index reads false. Layer 0 is the variable layer
  [x 0, …, x (n-1)]; the output wire reads the top layer (or the variables when there are no layers).
    GK, LG, LCo        gate kinds (andK, orK, passK, modK p e), gates, circuits with an output wire
    nthB, xb, wireV    indexed read (false past the end), xor with a flag, wire value
    evG                andK / orK = AND / OR of the wire values, passK = first wire, modK p e = modB (p^e) of the count
    evLayer, evLayers  one layer, all layers bottom-up;  evLC n C x
    nthB_varL, wireV_flip, len_evLayer, evLayers_app  basic facts
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFermatInd
import lib.acc.AccEsymB

namespace LibAccLayerC
open LibAccFermatInd LibAccEsymB

inductive GK where
  | andK : GK
  | orK : GK
  | passK : GK
  | modK : Nat → Nat → GK

/-- a gate: kind and input wires (index in the layer below, negation flag). -/
abbrev LG := GK × List (Nat × Bool)

/-- a circuit: layers bottom-up and the output wire. -/
abbrev LCo := List (List LG) × (Nat × Bool)

def nthB : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, i + 1 => nthB l i

def xb (a f : Bool) : Bool :=
  match f with
  | false => a
  | true => !a

def wireV (vals : List Bool) (w : Nat × Bool) : Bool := xb (nthB vals w.1) w.2

def wvals (vals : List Bool) : List (Nat × Bool) → List Bool
  | [] => []
  | w :: ws => wireV vals w :: wvals vals ws

def andL : List Bool → Bool
  | [] => true
  | b :: l => (b && andL l)

def orL : List Bool → Bool
  | [] => false
  | b :: l => (b || orL l)

def headB : List Bool → Bool
  | [] => false
  | b :: _ => b

def evG (vals : List Bool) (g : LG) : Bool :=
  match g.1 with
  | .andK => andL (wvals vals g.2)
  | .orK => orL (wvals vals g.2)
  | .passK => headB (wvals vals g.2)
  | .modK p e => modB (p ^ e) (cntB (wvals vals g.2))

def evLayer (vals : List Bool) : List LG → List Bool
  | [] => []
  | g :: gs => evG vals g :: evLayer vals gs

def evLayers (vals : List Bool) : List (List LG) → List Bool
  | [] => vals
  | L :: Ls => evLayers (evLayer vals L) Ls

/-- x i, x (i+1), …, x (i+k-1). -/
def varsFrom (x : Nat → Bool) (i : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => x i :: varsFrom x (i + 1) k

def varL (n : Nat) (x : Nat → Bool) : List Bool := varsFrom x 0 n

def evLC (n : Nat) (C : LCo) (x : Nat → Bool) : Bool := wireV (evLayers (varL n x) C.1) C.2

theorem nthB_varsFrom (x : Nat → Bool) : ∀ (k i j : Nat), j < k → nthB (varsFrom x i k) j = x (i + j)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, i, 0, _ => rfl
  | k + 1, i, j + 1, h => by
    show nthB (varsFrom x (i + 1) k) j = x (i + (j + 1))
    rw [nthB_varsFrom x k (i + 1) j (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm, Nat.add_assoc]

/-- **The variable layer.** -/
theorem nthB_varL (n : Nat) (x : Nat → Bool) (i : Nat) (h : i < n) : nthB (varL n x) i = x i := by
  have e := nthB_varsFrom x n 0 i h
  rw [Nat.zero_add] at e
  exact e

theorem xb_flip (a f : Bool) : xb a (!f) = !(xb a f) := by cases a <;> cases f <;> rfl

theorem xb_xb (a f g : Bool) : xb (xb a f) g = xb a (xb f g) := by cases a <;> cases f <;> cases g <;> rfl

/-- **Flipping the flag negates the wire.** -/
theorem wireV_flip (vals : List Bool) (i : Nat) (f : Bool) : wireV vals (i, !f) = !(wireV vals (i, f)) :=
  xb_flip _ f

theorem len_evLayer (vals : List Bool) : ∀ L : List LG, (evLayer vals L).length = L.length
  | [] => rfl
  | _ :: L => by show (evLayer vals L).length + 1 = L.length + 1; rw [len_evLayer vals L]

def nthL : List LG → Nat → Option LG
  | [], _ => none
  | g :: _, 0 => some g
  | _ :: L, i + 1 => nthL L i

theorem nthB_evLayer (vals : List Bool) : ∀ (L : List LG) (i : Nat) (g : LG), nthL L i = some g →
    nthB (evLayer vals L) i = evG vals g
  | [], _, _, h => nomatch h
  | g' :: _, 0, g, h => by
    have e : g' = g := Option.some.inj h
    rw [← e]; rfl
  | _ :: L, i + 1, g, h => nthB_evLayer vals L i g h

theorem evLayers_app (vals : List Bool) : ∀ (A B : List (List LG)), evLayers vals (A ++ B) = evLayers (evLayers vals A) B
  | [], _ => rfl
  | L :: A, B => evLayers_app (evLayer vals L) A B

theorem evG_pass (vals : List Bool) (w : Nat × Bool) : evG vals (.passK, [w]) = wireV vals w := rfl

end LibAccLayerC

#print axioms LibAccLayerC.nthB_varsFrom
#print axioms LibAccLayerC.nthB_varL
#print axioms LibAccLayerC.xb_xb
#print axioms LibAccLayerC.wireV_flip
#print axioms LibAccLayerC.len_evLayer
#print axioms LibAccLayerC.nthB_evLayer
#print axioms LibAccLayerC.evLayers_app
#print axioms LibAccLayerC.evG_pass

#print axioms LibAccLayerC.xb_flip
