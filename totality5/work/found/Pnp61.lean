/-
  T330 piece 61. found/Pnp61 -- the proof complexity bridge: NP different from coNP gives
  P different from NP (the easy direction of Cook's program).

  Over a machine model of RootComp (T329) with two laws -- P is closed under complement, and
  P is inside NP -- equality of P and NP makes NP closed under complement. Hence a language in
  NP whose complement is not in NP (NP /= coNP, the statement that no propositional proof
  system is polynomially bounded; Cook--Reckhow 1979) is a language in NP outside P.
  Proved:
    * np_closed_of_eq: if NP is inside P then every NP language has its complement in NP;
    * p_ne_np_of_np_ne_conp: a language in NP with complement outside NP is not in P.
  The laws are hypotheses (fields of a structure), so the bridge holds in every model with
  them. Relativizes (a bridge; PNP_MAP.md). ASCII forms only. CIC dependence: none.
-/
import found.RootComp

namespace Found.Pnp61

open Found.RootComp (Machine InP InNP)

/-- The complement of a language. -/
def compl (L : List Bool -> Bool) : List Bool -> Bool := fun x => !(L x)

/-- coNP: the complement is in NP. -/
def InCoNP (M : Machine) (L : List Bool -> Bool) : Prop := InNP M (compl L)

/-- Two laws of a machine model. -/
structure Laws (M : Machine) : Prop where
  p_compl : forall L, InP M L -> InP M (compl L)
  p_np : forall L, InP M L -> InNP M L

theorem np_closed_of_eq (M : Machine) (hl : Laws M) (heq : forall L, InNP M L -> InP M L)
    (L : List Bool -> Bool) (hL : InNP M L) : InCoNP M L :=
  hl.p_np (compl L) (hl.p_compl L (heq L hL))

theorem p_ne_np_of_np_ne_conp (M : Machine) (hl : Laws M) (L : List Bool -> Bool)
    (_hL : InNP M L) (hc : InCoNP M L -> False) : InP M L -> False :=
  fun hP => hc (hl.p_np (compl L) (hl.p_compl L hP))

/-- The same in global form: NP /= coNP (some NP language with complement outside NP)
gives a language in NP outside P. -/
theorem sep_of_conp (M : Machine) (hl : Laws M)
    (h : Exists fun L : List Bool -> Bool => InNP M L /\ (InCoNP M L -> False)) :
    Exists fun L : List Bool -> Bool => InNP M L /\ (InP M L -> False) :=
  match h with
  | Exists.intro L hL => Exists.intro L (And.intro hL.1 (p_ne_np_of_np_ne_conp M hl L hL.1 hL.2))

end Found.Pnp61

#print axioms Found.Pnp61.np_closed_of_eq
#print axioms Found.Pnp61.p_ne_np_of_np_ne_conp
#print axioms Found.Pnp61.sep_of_conp
