/-
  T330 piece 2613. found/Pnp2613 -- H67 path (i), piece K1b-2a: padding a circuit description to an exact length.
  The NP verifiers of the chain (Pnp2451.chk, Pnp2449.np_exact) take witnesses of one exact length kk x. A witness
  circuit for Succinct-MCSP is given by its description encD C o (Pnp760); appending wires after the output wire o
  does not change wire o (pad_val), a constant wire costs 4 description bits and an input-copy wire 5 (len_pads), and
  every length m >= 12 is 4a + 5b (four_five). So any description of length at most L - 12 pads to length exactly L
  with the same output (pad_exact).
    * len_unA, lenFa, len_encFa, sumW, len_encCa, len_encD, sumW_app, cstL, varL, pads, sumW_cst, sumW_var, sumW_pads,
      four_five, pad_val, pad_exact.
  CIC dependence: none.
-/
import found.Pnp2611
namespace Found.Pnp2613
set_option autoImplicit false
open Found.Pnp314 (FmV)
open Found.Pnp679 (Circ rdW evalC)
open Found.Pnp760 (unA encFa encCa encD)
open Found.Pnp2593 (len_app')

theorem len_unA (r : List Bool) : forall i, (unA i r).length = i + 1 + r.length
  | 0 => by show r.length + 1 = 0 + 1 + r.length; lib_nat
  | i + 1 => by show (unA i r).length + 1 = i + 1 + 1 + r.length; rw [len_unA r i]; lib_nat

def lenFa (g : FmV (Sum Nat Nat)) : Nat := (encFa g []).length

theorem len_encFa : forall (g : FmV (Sum Nat Nat)) (r : List Bool), (encFa g r).length = lenFa g + r.length
  | .var (.inl i), r => by
    show (unA i r).length + 1 + 1 + 1 = (unA i []).length + 1 + 1 + 1 + r.length
    rw [len_unA, len_unA]; show i + 1 + r.length + 1 + 1 + 1 = i + 1 + 0 + 1 + 1 + 1 + r.length; lib_nat
  | .var (.inr w), r => by
    show (unA w r).length + 1 + 1 + 1 = (unA w []).length + 1 + 1 + 1 + r.length
    rw [len_unA, len_unA]; show w + 1 + r.length + 1 + 1 + 1 = w + 1 + 0 + 1 + 1 + 1 + r.length; lib_nat
  | .cst c, r => by show r.length + 1 + 1 + 1 = 0 + 1 + 1 + 1 + r.length; lib_nat
  | .neg f, r => by
    show (encFa f r).length + 1 + 1 + 1 = (encFa f []).length + 1 + 1 + 1 + r.length
    rw [len_encFa f r]; show lenFa f + r.length + 1 + 1 + 1 = lenFa f + 1 + 1 + 1 + r.length; lib_nat
  | .and f g, r => by
    show (encFa f (encFa g r)).length + 1 + 1 + 1 = (encFa f (encFa g [])).length + 1 + 1 + 1 + r.length
    rw [len_encFa f, len_encFa f, len_encFa g, len_encFa g]; show lenFa f + (lenFa g + r.length) + 1 + 1 + 1 = lenFa f + (lenFa g + 0) + 1 + 1 + 1 + r.length; lib_nat
  | .or f g, r => by
    show (encFa f (encFa g r)).length + 1 + 1 + 1 = (encFa f (encFa g [])).length + 1 + 1 + 1 + r.length
    rw [len_encFa f, len_encFa f, len_encFa g, len_encFa g]; show lenFa f + (lenFa g + r.length) + 1 + 1 + 1 = lenFa f + (lenFa g + 0) + 1 + 1 + 1 + r.length; lib_nat

def sumW : Circ -> Nat
  | [] => 0
  | g :: C => lenFa g + 1 + sumW C

theorem len_encCa : forall (C : Circ) (r : List Bool), (encCa C r).length = sumW C + 1 + r.length
  | [], r => by show r.length + 1 = 0 + 1 + r.length; lib_nat
  | g :: C, r => by
    show (encFa g (encCa C r)).length + 1 = lenFa g + 1 + sumW C + 1 + r.length
    rw [len_encFa, len_encCa C r]; lib_nat

theorem len_encD (C : Circ) (o : Nat) : (encD C o).length = o + 1 + (sumW C + 1) := by
  show (unA o (encCa C [])).length = _
  rw [len_unA, len_encCa]; rfl

theorem sumW_app : forall (A B : Circ), sumW (A ++ B) = sumW A + sumW B
  | [], B => (Nat.zero_add _).symm
  | g :: A, B => by show lenFa g + 1 + sumW (A ++ B) = lenFa g + 1 + sumW A + sumW B; rw [sumW_app A B]; lib_nat

/-- a constant wires (4 bits each) and b input-copy wires (5 bits each). -/
def cstL : Nat -> Circ
  | 0 => []
  | a + 1 => FmV.cst false :: cstL a

def varL : Nat -> Circ
  | 0 => []
  | b + 1 => FmV.var (Sum.inl 0) :: varL b

def pads (a b : Nat) : Circ := cstL a ++ varL b

theorem sumW_cst : forall a, sumW (cstL a) = 4 * a
  | 0 => rfl
  | a + 1 => by show 3 + 1 + sumW (cstL a) = 4 * (a + 1); rw [sumW_cst a]; lib_nat

theorem sumW_var : forall b, sumW (varL b) = 5 * b
  | 0 => rfl
  | b + 1 => by show 4 + 1 + sumW (varL b) = 5 * (b + 1); rw [sumW_var b]; lib_nat

theorem sumW_pads (a b : Nat) : sumW (pads a b) = 4 * a + 5 * b := by
  show sumW (cstL a ++ varL b) = _
  rw [sumW_app, sumW_cst, sumW_var]

theorem four_five : forall m, Exists fun a => Exists fun b => 4 * a + 5 * b = m + 12
  | 0 => ⟨3, 0, rfl⟩
  | 1 => ⟨2, 1, rfl⟩
  | 2 => ⟨1, 2, rfl⟩
  | 3 => ⟨0, 3, rfl⟩
  | m + 4 => by
    obtain ⟨a, b, e⟩ := four_five m
    exact ⟨a + 1, b, by rw [show 4 * (a + 1) + 5 * b = 4 * a + 5 * b + 4 by lib_nat, e]⟩

/-- Wires after the output wire do not change it. -/
theorem pad_val (x : Nat -> Bool) (C P : Circ) (o : Nat) (ho : o < C.length) :
    rdW (evalC x (C ++ P)) o = rdW (evalC x C) o := by
  rw [Found.Pnp679.evalC_app]
  have e := Found.Pnp679.accC_app x (evalC x C) [] P
  have h2 : forall (vs : List Bool) (Q : Circ), Exists fun ws => Found.Pnp679.accC x vs Q = vs ++ ws := fun vs Q => by
    induction Q generalizing vs with
    | nil => exact ⟨[], (Found.Pnp2598.app_nil' vs).symm⟩
    | cons g Q ih =>
      obtain ⟨ws, hw⟩ := ih (vs ++ [Found.Pnp314.evV (Found.Pnp679.rdV x vs) g])
      exact ⟨_ :: ws, by show Found.Pnp679.accC x _ Q = _; rw [hw, Found.Pnp2598.app_assoc']; rfl⟩
  obtain ⟨ws, hw⟩ := h2 (evalC x C) P
  rw [hw]
  apply Found.Pnp679.nthW_app
  have l : (evalC x C).length = C.length := by
    show (Found.Pnp679.accC x [] C).length = C.length
    rw [Found.Pnp679.len_accC]; exact Nat.zero_add _
  rw [l]; exact ho

/-- **Any description of length at most L - 12 pads to length exactly L with the same output wire.** -/
theorem pad_exact (C : Circ) (o L : Nat) (ho : o < C.length) (hL : (encD C o).length + 12 ≤ L) :
    Exists fun C' : Circ => (encD C' o).length = L /\ forall x, rdW (evalC x C') o = rdW (evalC x C) o := by
  obtain ⟨m, em⟩ := Nat.le.dest hL
  obtain ⟨a, b, e⟩ := four_five m
  refine ⟨C ++ pads a b, ?_, fun x => pad_val x C _ o ho⟩
  rw [len_encD, sumW_app, sumW_pads, e, <- em, len_encD]; lib_nat

end Found.Pnp2613

#print axioms Found.Pnp2613.len_unA
#print axioms Found.Pnp2613.len_encFa
#print axioms Found.Pnp2613.len_encCa
#print axioms Found.Pnp2613.len_encD
#print axioms Found.Pnp2613.sumW_app
#print axioms Found.Pnp2613.sumW_cst
#print axioms Found.Pnp2613.sumW_var
#print axioms Found.Pnp2613.sumW_pads
#print axioms Found.Pnp2613.four_five
#print axioms Found.Pnp2613.pad_val
#print axioms Found.Pnp2613.pad_exact
