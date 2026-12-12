/-
  T330 piece 754. found/Pnp754 -- side facts for the register-program circuits (route (a)-3, step
  (a3-3): the pieces that P_RM is in P/poly needs besides the circuit itself).

  A program whose instructions use registers below R (Pnp398.RegOK) is ProgOK for R (regok_prog).
  The registers of the start configuration hold at most R |l| bits (regSz_inpR). The input-layer
  formulas have no gates (gates_inF, gates_shF). A circuit's wires depend on the input bits only
  pointwise (accC_congr), so it computes the same on asg l and nthd l (asg_nthd). The number of
  wires is fixed by the circuit (len_evalC).
    * regok_prog, regSz_le, regSz_inpR, gates_rvF, gates_inF, gates_shF, evV_congr, accC_congr,
      asg_nthd, len_evalC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp751
import found.Pnp748
import found.Pnp398

namespace Found.Pnp754

open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins nthI)
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC len_accC)
open Found.Pnp191 (asg)
open Found.Pnp43 (TMk)
open Found.Pnp54 (regSz)
open Found.Pnp57 (ProgOK)
open Found.Pnp59 (inpR)
open Found.Pnp398 (insReg RegOK)
open Found.Pnp725 (rvF)
open Found.Pnp727 (inF)
open Found.Pnp730 (shF)

theorem regok_prog (D : List Ins) (R : Nat) (h : RegOK D R) : ProgOK D R :=
  And.intro (fun pc _ _ hn => h pc _ hn) (fun pc _ _ _ _ hn => h pc _ hn)

theorem regSz_le (x : Nat -> List Bool) (n : Nat) (hx : forall i, (x i).length <= n) : forall R, regSz x R <= R * n
  | 0 => Nat.le_of_eq (Nat.zero_mul n).symm
  | R + 1 => by
    show regSz x R + (x R).length <= (R + 1) * n
    rw [Nat.succ_mul]
    exact Nat.add_le_add (regSz_le x n hx R) (hx R)

theorem regSz_inpR (l : List Bool) (R : Nat) : regSz (inpR l) R <= R * l.length :=
  regSz_le (inpR l) l.length (Found.Pnp736.len_inpR l) R

theorem gates_rvF (n d : Nat) : gatesV (rvF n d) = 0 := by
  show gatesV (match Nat.blt d n with
    | true => (FmV.var (Sum.inl (Found.Pnp725.subR n d)) : FmV (Sum Nat Nat))
    | false => FmV.cst false) = 0
  cases Nat.blt d n with
  | true => rfl
  | false => rfl

theorem gates_inF (M : TMk) (R : Nat) (q : List Bool) (n : Nat) : forall j b, gatesV (inF M R q n j b) = 0
  | 0, _ => rfl
  | d + 1, b => by
    show gatesV (match Nat.beq b (Found.Pnp727.specB M R) with
      | true => rvF n d
      | false => .cst (Found.Pnp727.lay0 M R q (Found.Pnp727.zl n) (d + 1) b)) = 0
    cases Nat.beq b (Found.Pnp727.specB M R) with
    | true => exact gates_rvF n d
    | false => rfl

theorem gates_shF (M : TMk) (q : List Bool) (g : Nat -> Nat -> FmV (Sum Nat Nat)) (hg : forall j b, gatesV (g j b) = 0) :
    forall h j b, gatesV (shF M q h g j b) = 0
  | 0, j, b => hg j b
  | _ + 1, 0, _ => rfl
  | h + 1, j + 1, b => gates_shF M q g hg h j b

theorem evV_congr (a a' : Sum Nat Nat -> Bool) (h : forall v, a v = a' v) : forall F : FmV (Sum Nat Nat), evV a F = evV a' F
  | .var v => h v
  | .cst _ => rfl
  | .neg f => congrArg not (evV_congr a a' h f)
  | .and f g => by
    show (evV a f && evV a g) = (evV a' f && evV a' g)
    rw [evV_congr a a' h f, evV_congr a a' h g]
  | .or f g => by
    show (evV a f || evV a g) = (evV a' f || evV a' g)
    rw [evV_congr a a' h f, evV_congr a a' h g]

theorem accC_congr (x x' : Nat -> Bool) (h : forall i, x i = x' i) : forall (vs : List Bool) (C : Circ), accC x vs C = accC x' vs C
  | _, [] => rfl
  | vs, g :: C => by
    show accC x (vs ++ [evV (rdV x vs) g]) C = accC x' (vs ++ [evV (rdV x' vs) g]) C
    have e : evV (rdV x vs) g = evV (rdV x' vs) g := evV_congr _ _ (fun v => by
      cases v with
      | inl i => exact h i
      | inr w => rfl) g
    rw [e]
    exact accC_congr x x' h _ C

theorem asg_nthd : forall (l : List Bool) (i : Nat), asg l i = nthd l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => asg_nthd l i

theorem len_evalC (x : Nat -> Bool) (C : Circ) : (evalC x C).length = C.length := by
  show (accC x [] C).length = C.length
  rw [len_accC]
  exact Nat.zero_add _

end Found.Pnp754

#print axioms Found.Pnp754.regok_prog
#print axioms Found.Pnp754.regSz_le
#print axioms Found.Pnp754.regSz_inpR
#print axioms Found.Pnp754.gates_rvF
#print axioms Found.Pnp754.gates_inF
#print axioms Found.Pnp754.gates_shF
#print axioms Found.Pnp754.evV_congr
#print axioms Found.Pnp754.accC_congr
#print axioms Found.Pnp754.asg_nthd
#print axioms Found.Pnp754.len_evalC
