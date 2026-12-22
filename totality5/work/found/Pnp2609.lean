/-
  T330 piece 2609. found/Pnp2609 -- H67 path (i), piece K1a: NAND gate lists as circuits of Pnp679.
  The OPS pieces K2-K4 use NAND gate lists (Pnp2512.runN: the wire list starts with the input bits); the circuit
  value machinery of the chain (Pnp968.cvpZ, Pnp2517) uses straight-line programs of formulas (Pnp679.Circ). Here a
  gate list C on n inputs becomes the circuit toC n C = (one wire copying each input) ++ (one wire
  neg (and (var w_i) (var w_j)) per gate): its wire values are exactly runN y C (eval_toC), and its size is
  n + 2 |C| (size_toC), so a wire o of runN y C is the wire o of toC n C.
    * cpyL, rdL, accC_cpy, rdL_shift, rdL_self, ngW, ngC, accC_ng, toC, eval_toC, size_cpy, size_ng, sizeC_app, size_toC,
      len_cpy, len_ngC, len_toC.
  CIC dependence: none.
-/
import found.Pnp2607
import found.Pnp679
namespace Found.Pnp2609
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp191 (asg)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)
open Found.Pnp2512 (NG runN)
open Found.Pnp2598 (app_assoc')

/-- Wires copying the inputs k .. k + n - 1. -/
def cpyL (k : Nat) : Nat -> Circ
  | 0 => []
  | n + 1 => FmV.var (Sum.inl k) :: cpyL (k + 1) n

def rdL (x : Nat -> Bool) (k : Nat) : Nat -> List Bool
  | 0 => []
  | n + 1 => x k :: rdL x (k + 1) n

theorem accC_cpy (x : Nat -> Bool) : forall (n k : Nat) (vs : List Bool), accC x vs (cpyL k n) = vs ++ rdL x k n
  | 0, _, vs => (Found.Pnp2598.app_nil' vs).symm
  | n + 1, k, vs => by
    show accC x (vs ++ [x k]) (cpyL (k + 1) n) = vs ++ (x k :: rdL x (k + 1) n)
    rw [accC_cpy x n (k + 1), app_assoc']; rfl

theorem rdL_shift (b : Bool) (y : List Bool) : forall (m k : Nat), rdL (asg (b :: y)) (k + 1) m = rdL (asg y) k m
  | 0, _ => rfl
  | m + 1, k => by
    show asg (b :: y) (k + 1) :: rdL (asg (b :: y)) (k + 1 + 1) m = asg y k :: rdL (asg y) (k + 1) m
    rw [rdL_shift b y m (k + 1)]; rfl

theorem rdL_self : forall y : List Bool, rdL (asg y) 0 y.length = y
  | [] => rfl
  | b :: y => by
    show b :: rdL (asg (b :: y)) (0 + 1) y.length = b :: y
    rw [rdL_shift, rdL_self y]

/-- The wire of a NAND gate reading wires i and j. -/
def ngW (g : NG) : FmV (Sum Nat Nat) := FmV.neg (FmV.and (FmV.var (Sum.inr g.1)) (FmV.var (Sum.inr g.2)))

def ngC : List NG -> Circ
  | [] => []
  | g :: C => ngW g :: ngC C

theorem accC_ng (x : Nat -> Bool) : forall (C : List NG) (vs : List Bool), accC x vs (ngC C) = runN vs C
  | [], _ => rfl
  | g :: C, vs => by
    show accC x (vs ++ [evV (rdV x vs) (ngW g)]) (ngC C) = runN (vs ++ [!(rdW vs g.1 && rdW vs g.2)]) C
    exact accC_ng x C _

/-- The NAND gate list C on n inputs as a circuit of Pnp679. -/
def toC (n : Nat) (C : List NG) : Circ := cpyL 0 n ++ ngC C

/-- **The wires of toC are exactly the wires of the NAND gate list.** -/
theorem eval_toC (y : List Bool) (C : List NG) : evalC (asg y) (toC y.length C) = runN y C := by
  show accC (asg y) [] (cpyL 0 y.length ++ ngC C) = runN y C
  rw [Found.Pnp679.accC_app, accC_cpy, accC_ng]
  show runN ([] ++ rdL (asg y) 0 y.length) C = runN y C
  rw [rdL_self]; rfl

theorem size_cpy : forall (n k : Nat), sizeC (cpyL k n) = n
  | 0, _ => rfl
  | n + 1, k => by
    show 0 + 1 + sizeC (cpyL (k + 1) n) = n + 1
    rw [size_cpy n (k + 1)]; lib_nat

theorem size_ng : forall C : List NG, sizeC (ngC C) = 2 * C.length
  | [] => rfl
  | g :: C => by
    show 0 + 0 + 1 + 1 + sizeC (ngC C) = 2 * (C.length + 1)
    rw [size_ng C]; lib_nat

theorem sizeC_app : forall (A B : Circ), sizeC (A ++ B) = sizeC A + sizeC B
  | [], B => (Nat.zero_add _).symm
  | g :: A, B => by
    show gatesV g + 1 + sizeC (A ++ B) = gatesV g + 1 + sizeC A + sizeC B
    rw [sizeC_app A B]; lib_nat

/-- **The circuit has size n + 2|C|.** -/
theorem size_toC (n : Nat) (C : List NG) : sizeC (toC n C) = n + 2 * C.length := by
  show sizeC (cpyL 0 n ++ ngC C) = _
  rw [sizeC_app, size_cpy, size_ng]

theorem len_cpy : forall (n k : Nat), (cpyL k n).length = n
  | 0, _ => rfl
  | n + 1, k => by show (cpyL (k + 1) n).length + 1 = n + 1; rw [len_cpy n (k + 1)]

theorem len_ngC : forall C : List NG, (ngC C).length = C.length
  | [] => rfl
  | g :: C => by show (ngC C).length + 1 = C.length + 1; rw [len_ngC C]

theorem len_toC (n : Nat) (C : List NG) : (toC n C).length = n + C.length := by
  show (cpyL 0 n ++ ngC C).length = _
  rw [Found.Pnp2593.len_app', len_cpy, len_ngC]

end Found.Pnp2609

#print axioms Found.Pnp2609.accC_cpy
#print axioms Found.Pnp2609.rdL_shift
#print axioms Found.Pnp2609.rdL_self
#print axioms Found.Pnp2609.accC_ng
#print axioms Found.Pnp2609.eval_toC
#print axioms Found.Pnp2609.size_cpy
#print axioms Found.Pnp2609.size_ng
#print axioms Found.Pnp2609.sizeC_app
#print axioms Found.Pnp2609.size_toC
#print axioms Found.Pnp2609.len_cpy
#print axioms Found.Pnp2609.len_ngC
#print axioms Found.Pnp2609.len_toC
