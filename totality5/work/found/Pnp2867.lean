/-
  T330 piece 2867. found/Pnp2867 -- H67 path (i), locality step LG-1: NAND circuits with oracle gates.
  Chen-Hirahara-Oliveira-Pich-Rajgopal-Santhanam (arXiv 1911.08297 v1, Definition 11, original checked) measure the
  locality of a magnification proof by oracle circuits: q oracle gates of fan-in at most l, the oracle any function.
  Here a gate is a NAND gate (i, j) or an oracle gate on a list of wires; runO O runs the gates with the oracle O on the
  wire values (runO). A NAND circuit is an oracle circuit with no oracle gates and runs the same for every oracle
  (run_lift); counts of oracle gates (nOra) and the fan-in bound (FanLe) are additive over concatenation (nOra_app,
  fan_app), and running a concatenation runs the parts in turn (runO_app).
    * OG, rdL, runO, lift, run_lift, nOra, nOra_lift, nOra_app, FanLe, fan_lift, fan_app, runO_app.
  CIC dependence: none.
-/
import found.Pnp2512
namespace Found.Pnp2867
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN)

/-- A gate: NAND of two wires, or an oracle gate on a list of wires. -/
inductive OG where
  | nand : Nat -> Nat -> OG
  | ora : List Nat -> OG

/-- Read a list of wires. -/
def rdL (vs : List Bool) : List Nat -> List Bool
  | [] => []
  | w :: ws => rdW vs w :: rdL vs ws

/-- Run the gates with oracle O. -/
def runO (O : List Bool -> Bool) : List Bool -> List OG -> List Bool
  | vs, [] => vs
  | vs, OG.nand i j :: C => runO O (vs ++ [!(rdW vs i && rdW vs j)]) C
  | vs, OG.ora ws :: C => runO O (vs ++ [O (rdL vs ws)]) C

def lift : List NG -> List OG
  | [] => []
  | g :: C => OG.nand g.1 g.2 :: lift C

/-- **A NAND circuit runs the same with any oracle.** -/
theorem run_lift (O : List Bool -> Bool) : forall (C : List NG) (vs : List Bool), runO O vs (lift C) = runN vs C
  | [], _ => rfl
  | g :: C, vs => run_lift O C (vs ++ [!(rdW vs g.1 && rdW vs g.2)])

/-- Number of oracle gates. -/
def nOra : List OG -> Nat
  | [] => 0
  | OG.nand _ _ :: C => nOra C
  | OG.ora _ :: C => nOra C + 1

theorem nOra_lift : forall C : List NG, nOra (lift C) = 0
  | [] => rfl
  | _ :: C => nOra_lift C

theorem nOra_app : forall C D : List OG, nOra (C ++ D) = nOra C + nOra D
  | [], D => (Nat.zero_add (nOra D)).symm
  | OG.nand _ _ :: C, D => nOra_app C D
  | OG.ora _ :: C, D => by
    show nOra (C ++ D) + 1 = (nOra C + 1) + nOra D
    rw [nOra_app C D, Nat.add_right_comm]

/-- Every oracle gate has fan-in at most l. -/
def FanLe (l : Nat) : List OG -> Prop
  | [] => True
  | OG.nand _ _ :: C => FanLe l C
  | OG.ora ws :: C => ws.length ≤ l /\ FanLe l C

theorem fan_lift (l : Nat) : forall C : List NG, FanLe l (lift C)
  | [] => True.intro
  | _ :: C => fan_lift l C

theorem fan_app (l : Nat) : forall C D : List OG, FanLe l C -> FanLe l D -> FanLe l (C ++ D)
  | [], _, _, hD => hD
  | OG.nand _ _ :: C, D, hC, hD => fan_app l C D hC hD
  | OG.ora _ :: C, D, hC, hD => And.intro hC.1 (fan_app l C D hC.2 hD)

/-- Running a concatenation runs the parts in turn. -/
theorem runO_app (O : List Bool -> Bool) : forall (C D : List OG) (vs : List Bool), runO O vs (C ++ D) = runO O (runO O vs C) D
  | [], _, _ => rfl
  | OG.nand i j :: C, D, vs => runO_app O C D (vs ++ [!(rdW vs i && rdW vs j)])
  | OG.ora ws :: C, D, vs => runO_app O C D (vs ++ [O (rdL vs ws)])

end Found.Pnp2867

#print axioms Found.Pnp2867.run_lift
#print axioms Found.Pnp2867.nOra_lift
#print axioms Found.Pnp2867.nOra_app
#print axioms Found.Pnp2867.fan_lift
#print axioms Found.Pnp2867.fan_app
#print axioms Found.Pnp2867.runO_app
