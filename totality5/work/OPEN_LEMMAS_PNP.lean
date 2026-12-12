/-
  T330. Open lemmas of the P vs NP map (PNP_MAP.md). Each open lemma is a definition of a
  proposition; nothing here is proved or assumed (no sorry, no axiom). A lemma moves out
  of this file when a file under work/found proves it with no axioms.
  The main target is O0 (or its negation); the chain O1 -> O0 and the barrier status of
  every method are in PNP_MAP.md.
-/
import found.RootComp
import found.Pnp1
import found.Pnp4
import found.Owf1
import found.Owf4
import found.Pnp173
import found.Owf447

namespace Pnp.Open

open Found.RootComp
open Found.Pnp1

/-- The language SAT on bit strings, for a fixed encoding of CNF formulas. -/
def SatLang (dec : List Bool -> Option CNF) (x : List Bool) : Prop :=
  match dec x with
  | some f => Sat f
  | none => False

/-- O0 (main target): P differs from NP for the machine model M (some language in NP
is not in P). -/
def O0_P_ne_NP (M : Machine) : Prop :=
  Exists fun L : List Bool -> Bool => InNP M L /\ (InP M L -> False)

/-- O0' (the other answer): P equals NP for M. -/
def O0_P_eq_NP (M : Machine) : Prop :=
  forall L : List Bool -> Bool, InNP M L -> InP M L

/-- A family of formulas, one for each input length n, computing L on inputs of length n
(variables 0 .. n-1 read the input). -/
def Computes (L : List Bool -> Bool) (F : Nat -> Fm) : Prop :=
  forall n (a : Nat -> Bool), ev a (F n) = L (read a 0 n)

/-- O1 (non-uniform route): some language in NP has no family of formulas of polynomial
size (NP not in NC1). A step only: O0 needs the circuit version of O1 together with the
tool "P has polynomial-size circuits" (missing, PNP_MAP.md). -/
def O1_formula_lower (M : Machine) : Prop :=
  Exists fun L : List Bool -> Bool => InNP M L /\
    forall F : Nat -> Fm, Computes L F -> forall c k : Nat,
      Exists fun n => pbound c k n < gates (F n)

/- O2 (Shannon-Riordan counting) is proved in found/Pnp193 (theorem o2) and left this file. -/

/-- O3 (tool, Cook-Levin): every language in NP maps to SAT by a length-polynomial map r.
The time bound of r needs a machine model that writes an output string; the model of
RootComp returns one bit; the model with output is found/Pnp3 (OM), and O3o below is the
same lemma there. -/
def O3_cook_levin (M : Machine) (satb : List Bool -> Bool) : Prop :=
  forall L : List Bool -> Bool, InNP M L ->
    Exists fun r : List Bool -> List Bool =>
      (Exists fun c => Exists fun k => forall x, (r x).length <= pbound c k x.length) /\
      forall x, L x = satb (r x)

/-- O0 over the machine model with output (found/Pnp3, Pnp4): some NP language is not in P.
By Pnp4.sep_hard this excludes every NP-hard language from P. -/
def O0o_P_ne_NP (M : Found.Pnp3.OM) : Prop :=
  Exists fun L : List Bool -> Bool => Found.Pnp4.InNPo M L /\ (Found.Pnp3.InPo M L -> False)

/-- O3 over the machine model with output: the SAT language satb is NP-hard. With
Pnp4.hard_in_P and Pnp4.sep_hard: O0o holds iff satb is not in P (for satb in NP). -/
def O3o_cook_levin (M : Found.Pnp3.OM) (satb : List Bool -> Bool) : Prop :=
  Found.Pnp4.Hard M satb

/-- O5 (T332, search-to-decision on a concrete model): if NP is inside P, every function
computed in polynomial time has a polynomial-time inverter. With Owf1.owf_p_ne_np a
one-way function (Owf1.OneWay2) then gives that NP is not inside P. -/
def O5_search_to_decision (M : Found.Pnp3.OM) : Prop := Found.Owf1.S2D M

/-- O5rm: search-to-decision on the register machine (Owf4.S2DRM). Closed: proved as
Found.Pnp86.s2drm (Pnp67-86), so a register-machine one-way function gives NP_RM not inside
P_RM (Found.Pnp86.owf_p_ne_np). Kept here as the statement. -/
def O5rm_search_to_decision : Prop := Found.Owf4.S2DRM

/-- O6 (proof complexity ladder, step 4: Frege). The Tait calculus of found/Pnp132 without a
  depth bound is a Frege system. O6 says some family of unsatisfiable sequent lists H n needs
  refutations whose used subformula occurrences (found/Pnp168.need, found/Pnp173.subsL) grow
  faster than every polynomial in the size of H n. Bounded depth is proved for the pigeonhole
  family (found/Pnp175); the pigeonhole family itself has polynomial Frege refutations
  (Buss 1987), so O6 needs another family. -/
def O6_frege_lower : Prop :=
  exists H : Nat -> List (List Found.Pnp132.Fm),
    (forall n (a : Nat -> Bool), exists G, G ∈ H n /\ Found.Pnp132.evOr a G = false) /\
    forall c : Nat, exists n, forall d : Found.Pnp132.TD (H n) [],
      ((Found.Pnp173.subsL ((H n).map Found.Pnp132.Fm.orL)).length + 2) ^ c <=
        (Found.Pnp173.subsL (Found.Pnp168.need d)).length

/-- O7 (T332, main target): average-case hardness of the time-bounded description threshold
  with bounded advice holds for some decoder (found/Owf343.KtAvgHardB). By found/Owf443 it is
  equivalent to the existence of a one-way function and of a pseudorandom generator in RMN, and
  by found/Owf447.kt_p_ne_np it implies that NP_RM is not inside P_RM (so it is at least as
  hard as O0 on the register machine). -/
def O7_kt_hard : Prop :=
  exists I : List Found.Pnp20.Ins, exists Q : Found.Pnp3.PE, exists q : Found.Pnp3.PE,
    Found.Owf343.KtAvgHardB I Q q

end Pnp.Open
