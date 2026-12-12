/-
  T330 piece 784. found/Pnp784 -- the linear classes of the indexed model and the PPST argument
  for any class (route (a)-2, route R1 of PNP_MAP note 66).

  DLINI L: some indexed program, reading only the string [x], halts within a |x| + c steps with
  output bit o such that L x = xor s o for a fixed polarity bit s (the polarity makes the class
  closed under complement by definition: dlinI_compl; with the three-instruction negation of
  Pnp765 it is the usual class). NLINI is Pnp782.NC DLINI. For any class D closed under
  pointwise equality and complement: if every D language is in S and some Pi_2 D language is not,
  then N D is not inside D (gppst_sep, from Pnp782.gpi2_collapse). For D = DLINI this is the
  separation NLINI != DLINI once the two parts (simulation with a segregator, diagonal simulator)
  are in place (ppst_sepI).
    * xorB, DLINI, dlinI_congr, dlinI_compl, gppst_sep, ppst_sepI.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp778
import found.Pnp782

namespace Found.Pnp784

open Found.Pnp20 (Cfg)
open Found.Owf4 (outBit)
open Found.Pnp774 (IIns irun)
open Found.Pnp778 (emp)
open Found.Pnp782 (NC Pi2C gpi2_collapse)

def xorB : Bool -> Bool -> Bool
  | false, b => b
  | true, b => !b

/-- Linear time on the indexed model, up to a fixed polarity. -/
def DLINI (L : List Bool -> Bool) : Prop :=
  Exists fun p : List IIns => Exists fun a : Nat => Exists fun c : Nat => Exists fun s : Bool =>
    forall x : List Bool, Exists fun N => N <= a * x.length + c /\
      p.length <= (irun [x] p N (Cfg.mk 0 emp)).pc /\
      xorB s (outBit ((irun [x] p N (Cfg.mk 0 emp)).regs 16)) = L x

theorem dlinI_congr (L L' : List Bool -> Bool) (h : DLINI L) (he : forall x, L x = L' x) : DLINI L' :=
  match h with
  | ⟨p, a, c, s, hp⟩ => ⟨p, a, c, s, fun x => match hp x with
    | ⟨N, h1, h2, h3⟩ => ⟨N, h1, h2, h3.trans (he x)⟩⟩

theorem xor_not (s b : Bool) : xorB (!s) b = !(xorB s b) := by
  cases s <;> cases b <;> rfl

theorem dlinI_compl (L : List Bool -> Bool) (h : DLINI L) : DLINI (fun x => !(L x)) :=
  match h with
  | ⟨p, a, c, s, hp⟩ => ⟨p, a, c, !s, fun x => match hp x with
    | ⟨N, h1, h2, h3⟩ => ⟨N, h1, h2, (xor_not s _).trans (congrArg not h3)⟩⟩

/-- The PPST argument for any class closed under equality and complement. -/
theorem gppst_sep (D S : (List Bool -> Bool) -> Prop)
    (congr : forall L L', D L -> (forall x, L x = L' x) -> D L')
    (compl : forall L, D L -> D (fun x => !(L x)))
    (sim : forall L, D L -> S L) (hier : Exists fun L => Pi2C D L /\ Not (S L)) :
    Not (forall L, NC D L -> D L) :=
  fun h => match hier with
    | ⟨L, hL, hS⟩ => hS (sim L (gpi2_collapse D congr compl h L hL))

/-- The indexed linear classes. -/
theorem ppst_sepI (S : (List Bool -> Bool) -> Prop) (sim : forall L, DLINI L -> S L)
    (hier : Exists fun L => Pi2C DLINI L /\ Not (S L)) : Not (forall L, NC DLINI L -> DLINI L) :=
  gppst_sep DLINI S dlinI_congr dlinI_compl sim hier

end Found.Pnp784

#print axioms Found.Pnp784.dlinI_congr
#print axioms Found.Pnp784.xor_not
#print axioms Found.Pnp784.dlinI_compl
#print axioms Found.Pnp784.gppst_sep
#print axioms Found.Pnp784.ppst_sepI
