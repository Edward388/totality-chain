/-
  T330 piece 2514. found/Pnp2514 -- form (i) of H67 with the gap MCSP of Oliveira-Santhanam 2018 Thm 20(ii).
  Oliveira-Santhanam 2018 (ECCC TR18-139, Thm 20(ii); original checked) is about the promise problem
  (alpha, beta)-MCSP[n^k] with 1/2 < beta < alpha <= 1. Here alpha = 1 and beta = bn/bd: on a table T of length
  N = 2^n, YES means some NAND circuit (Pnp2512) with at most n^k gates has table T (yesG), NO means every such circuit
  agrees with T on fewer than beta N positions (noG). "No near-linear circuits" for a promise problem means no family
  of circuits (Pnp679 model) of size N (lg N + 1)^c answers 1 on YES and 0 on NO at every length (NoNearLinP).
  MagOS k bn bd is the implication of Thm 20(ii) in this form (a hypothesis, never an axiom), and
  H67iOS := MagOS /\ NoNearLinP gives S7, hence H67 (h67ios_s7, h67ios_h67). A promise lower bound gives the lower
  bound for every total language that solves the promise (nnlp_nnl), so H67iOS also gives Pnp2507's form (i) for any
  such language (h67ios_i).
    * agreeN, yesG, noG, SizeInP, NoNearLinP, MagOS, H67iOS, nnlp_nnl, h67ios_s7, h67ios_h67, h67ios_i.
  CIC dependence: none.
-/
import found.Pnp2512
import found.Pnp2507
namespace Found.Pnp2514
set_option autoImplicit false
open Found.Pnp2329 (S7)
open Found.Pnp679 (Circ sizeC evalC rdW)
open Found.Pnp2505 (H67)
open Found.Pnp2507 (lg SizeIn NoNearLin MagThm H67i)
open Found.Pnp2512 (NG WFC tabN)

/-- Number of positions where two tables agree. -/
def agreeN : List Bool -> List Bool -> Nat
  | [], [] => 0
  | [], _ :: _ => 0
  | _ :: _, [] => 0
  | a :: l, b :: m => cond (Found.Pnp2512.beqB a b) 1 0 + agreeN l m

/-- YES instances of (1, beta)-MCSP[n^k]: T has length 2^n and a NAND circuit with at most n^k gates has table T. -/
def yesG (k : Nat) (T : List Bool) : Prop :=
  T.length = 2 ^ lg T.length /\ Exists fun C : List NG => Exists fun o : Nat =>
    C.length <= lg T.length ^ k /\ WFC (lg T.length) 0 C /\ o < lg T.length + C.length /\ tabN (lg T.length) C o = T

/-- NO instances: every NAND circuit with at most n^k gates agrees with T on fewer than (bn/bd) |T| positions. -/
def noG (k bn bd : Nat) (T : List Bool) : Prop :=
  T.length = 2 ^ lg T.length /\ forall (C : List NG) (o : Nat),
    C.length <= lg T.length ^ k -> WFC (lg T.length) 0 C -> o < lg T.length + C.length ->
    agreeN (tabN (lg T.length) C o) T * bd < bn * T.length

/-- Circuits of size at most b N at every length N that solve the promise problem (Y, N). -/
def SizeInP (Y No : List Bool -> Prop) (b : Nat -> Nat) : Prop :=
  forall N : Nat, Exists fun C : Circ => Exists fun o : Nat =>
    sizeC C <= b N /\ forall x : List Bool, x.length = N ->
      (Y x -> rdW (evalC (Found.Pnp191.asg x) C) o = true) /\ (No x -> rdW (evalC (Found.Pnp191.asg x) C) o = false)

def NoNearLinP (Y No : List Bool -> Prop) : Prop :=
  forall c : Nat, Not (SizeInP Y No (fun N => N * (lg N + 1) ^ c))

/-- The magnification implication of Oliveira-Santhanam 2018 Thm 20(ii), alpha = 1, beta = bn/bd, s = n^k. -/
def MagOS (k bn bd : Nat) : Prop := NoNearLinP (yesG k) (noG k bn bd) -> S7

/-- Form (i) with the gap MCSP. -/
def H67iOS (k bn bd : Nat) : Prop := MagOS k bn bd /\ NoNearLinP (yesG k) (noG k bn bd)

theorem nnlp_nnl (Y No : List Bool -> Prop) (P : List Bool -> Bool) (hY : forall x, Y x -> P x = true)
    (hN : forall x, No x -> P x = false) (h : NoNearLinP Y No) : NoNearLin P := fun c hs =>
  h c (fun N => match hs N with
    | ⟨C, o, hsz, hv⟩ => ⟨C, o, hsz, fun x hx =>
        ⟨fun hy => (hv x hx).trans (hY x hy), fun hn => (hv x hx).trans (hN x hn)⟩⟩)

theorem h67ios_s7 (k bn bd : Nat) (h : H67iOS k bn bd) : S7 := h.1 h.2

theorem h67ios_h67 (k bn bd : Nat) (h : H67iOS k bn bd) : H67 := fun _ => h67ios_s7 k bn bd h

/-- **H67iOS gives Pnp2507's form (i) for every total language P that solves the promise.** -/
theorem h67ios_i (k bn bd : Nat) (h : H67iOS k bn bd) (P : List Bool -> Bool)
    (hY : forall x, yesG k x -> P x = true) (hN : forall x, noG k bn bd x -> P x = false) : H67i P :=
  ⟨fun _ => h67ios_s7 k bn bd h, nnlp_nnl _ _ P hY hN h.2⟩

end Found.Pnp2514

#print axioms Found.Pnp2514.nnlp_nnl
#print axioms Found.Pnp2514.h67ios_s7
#print axioms Found.Pnp2514.h67ios_h67
#print axioms Found.Pnp2514.h67ios_i
