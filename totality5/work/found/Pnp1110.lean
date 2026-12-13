/-
  T330 piece 1110. found/Pnp1110 -- the linear class of the many-string indexed model and the
  PPST argument for it (route (a)-2, step (ix) in the form of PNP_MAP note 88: an input is a list of
  strings, all readable by rdx; as in Pnp784 the polarity bit makes the class closed under
  complement by definition; with Pnp1109 the separation N D != D follows from a simulation of D
  into a class S and a second-level language outside S).

  DLINL: some indexed program halts on the strings xs within a * tot xs + c steps with output bit o
  and L xs = xor s o. dlinL_congr, dlinL_compl; gppst_sepL (any class), ppst_sepL (D = DLINL).
    * DLINL, dlinL_congr, dlinL_compl, gppst_sepL, ppst_sepL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1109
import found.Pnp784

namespace Found.Pnp1110

open Found.Pnp20 (Cfg)
open Found.Owf4 (outBit)
open Found.Pnp774 (IIns irun)
open Found.Pnp778 (emp)
open Found.Pnp784 (xorB xor_not)
open Found.Pnp1109 (tot NL Pi2L gpi2_collapseL)

/-- Linear time on the many-string indexed model, up to a fixed polarity. -/
def DLINL (L : List (List Bool) -> Bool) : Prop :=
  Exists fun p : List IIns => Exists fun a : Nat => Exists fun c : Nat => Exists fun s : Bool =>
    forall xs : List (List Bool), Exists fun N => N <= a * tot xs + c /\
      p.length <= (irun xs p N (Cfg.mk 0 emp)).pc /\
      xorB s (outBit ((irun xs p N (Cfg.mk 0 emp)).regs 16)) = L xs

theorem dlinL_congr (L L' : List (List Bool) -> Bool) (h : DLINL L) (he : forall x, L x = L' x) : DLINL L' :=
  match h with
  | ⟨p, a, c, s, hp⟩ => ⟨p, a, c, s, fun x => match hp x with
    | ⟨N, h1, h2, h3⟩ => ⟨N, h1, h2, h3.trans (he x)⟩⟩

theorem dlinL_compl (L : List (List Bool) -> Bool) (h : DLINL L) : DLINL (fun x => !(L x)) :=
  match h with
  | ⟨p, a, c, s, hp⟩ => ⟨p, a, c, !s, fun x => match hp x with
    | ⟨N, h1, h2, h3⟩ => ⟨N, h1, h2, (xor_not s _).trans (congrArg not h3)⟩⟩

/-- The PPST argument for any class of string-list languages closed under equality and complement. -/
theorem gppst_sepL (D S : (List (List Bool) -> Bool) -> Prop)
    (congr : forall L L', D L -> (forall x, L x = L' x) -> D L')
    (compl : forall L, D L -> D (fun x => !(L x)))
    (sim : forall L, D L -> S L) (hier : Exists fun L => Pi2L D L /\ Not (S L)) :
    Not (forall L, NL D L -> D L) :=
  fun h => match hier with
    | ⟨L, hL, hS⟩ => hS (sim L (gpi2_collapseL D congr compl h L hL))

/-- The many-string indexed linear classes. -/
theorem ppst_sepL (S : (List (List Bool) -> Bool) -> Prop) (sim : forall L, DLINL L -> S L)
    (hier : Exists fun L => Pi2L DLINL L /\ Not (S L)) : Not (forall L, NL DLINL L -> DLINL L) :=
  gppst_sepL DLINL S dlinL_congr dlinL_compl sim hier

end Found.Pnp1110

#print axioms Found.Pnp1110.dlinL_congr
#print axioms Found.Pnp1110.dlinL_compl
#print axioms Found.Pnp1110.gppst_sepL
#print axioms Found.Pnp1110.ppst_sepL
