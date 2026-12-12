/-
  T330 piece 736. found/Pnp736 -- a register program run as a circuit (route (a)-3, step (a3-2):
  the circuit for inputs of length n computes the track machine's layout after T steps).

  Take the track machine M0 = mach D R |D| (Pnp56) with its fixed-width form M = machF M0
  (Pnp733), home h = T + 1 and width Wc T n = T + 1 + (T + 1 + n + 1). The circuit
  genC (shF h (inF n)) (Pnp715, Pnp730) depends only on n = |l|; on the input bits of l its wire for
  cell j, bit b of time T carries the layout of M0 after T steps from the start configuration with
  home h (rm_circuit). The head stays inside (Pnp709.inside_far, widened by inside_mono) and the
  last cell is blank because it lies past the input (start_far).
    * Wc; inside_mono, sel_ff, inpR_or, rv_ge, len_inpR, start_far, rm_circuit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp733
import found.Pnp730
import found.Pnp709
import found.Pnp294

namespace Found.Pnp736

open Found.Pnp7 (nthd)
open Found.Pnp12 (sel)
open Found.Pnp20 (Ins selR)
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (rdW rdV evalC)
open Found.Pnp43 (TMk K rule)
open Found.Pnp44 (TCk tmRun lay Inside)
open Found.Pnp56 (mach code code_len)
open Found.Pnp58 (startT stB)
open Found.Pnp59 (inpR)
open Found.Pnp712 (shT shT_add)
open Found.Pnp715 (genC tmk_circuit)
open Found.Pnp727 (inF)
open Found.Pnp730 (shF reads_shF reads_inF inS_val)
open Found.Pnp733 (machF machF_next runF nxt_len)

def Wc (T n : Nat) : Nat := T + 1 + (T + 1 + n + 1)

theorem inside_mono (M : TMk) (W W' T : Nat) (c : TCk) (h : Inside M W T c) (hw : W <= W') : Inside M W' T c :=
  fun t ht => match h t ht with
    | ⟨p, e, lt⟩ => ⟨p, e, Nat.lt_of_lt_of_le lt hw⟩

theorem sel_ff : forall (b : Bool), sel b false false = false
  | true => rfl
  | false => rfl

theorem inpR_or (l : List Bool) (i : Nat) : inpR l i = l \/ inpR l i = [] := by
  show selR (Nat.beq i 13) l [] = l \/ selR (Nat.beq i 13) l [] = []
  cases Nat.beq i 13 with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

theorem rv_ge (u : List Bool) (d : Nat) (hu : u.length <= d) :
    Found.Pnp58.has (Found.Pnp52.rv u) d = false /\ nthd (Found.Pnp52.rv u) d = false := by
  have q : (Found.Pnp52.rv u).length <= d := by rw [Found.Pnp52.rv_len]; exact hu
  exact And.intro (Found.Pnp294.has_ge _ d q) (Found.Pnp294.nthd_ge _ d q)

theorem len_inpR (l : List Bool) (i : Nat) : (inpR l i).length <= l.length := by
  cases inpR_or l i with
  | inl h => rw [h]; exact Nat.le_refl _
  | inr h => rw [h]; exact Nat.zero_le _

/-- Cells past the input are blank on every track. -/
theorem start_far (R : Nat) (l : List Bool) (e : Nat) (he : l.length <= e + 1) :
    forall i, startT R (inpR l) (e + 2) i = false
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    show sel (Nat.blt m R) (Found.Pnp58.has (Found.Pnp52.rv (inpR l m)) (e + 1))
      (nthd (Found.Pnp52.rv (inpR l (Found.Pnp58.dropR m R))) (e + 1)) = false
    rw [(rv_ge (inpR l m) (e + 1) (Nat.le_trans (len_inpR l m) he)).1,
      (rv_ge (inpR l (Found.Pnp58.dropR m R)) (e + 1) (Nat.le_trans (len_inpR l _) he)).2]
    exact sel_ff _

/-- The circuit for inputs of length |l| computes the run of the register program on l. -/
theorem rm_circuit (D : List Ins) (R : Nat) (l : List Bool) (T j b : Nat) (hj : j <= Wc T l.length)
    (hb : b < K (machF (mach D R D.length))) :
    rdW (evalC (nthd l) (genC (shF (machF (mach D R D.length)) (code D.length 0) (T + 1)
        (inF (machF (mach D R D.length)) R (code D.length 0) l.length))
        (rule (machF (mach D R D.length))) (K (machF (mach D R D.length))) (Wc T l.length) T))
      (0 + T * ((Wc T l.length + 1) * K (machF (mach D R D.length))) + j * K (machF (mach D R D.length)) + b) =
    lay (mach D R D.length) (tmRun (mach D R D.length) T
      (TCk.mk (shT (T + 1) (startT R (inpR l))) (T + 1) (code D.length 0))) j b := by
  have hq : (code D.length 0).length = (mach D R D.length).m := code_len D.length 0
  have hr := runF (mach D R D.length) (nxt_len D R D.length)
    (TCk.mk (shT (T + 1) (startT R (inpR l))) (T + 1) (code D.length 0)) hq T
  have hin : Inside (machF (mach D R D.length)) (Wc T l.length) T
      (TCk.mk (shT (T + 1) (startT R (inpR l))) (T + 1) (code D.length 0)) :=
    inside_mono _ _ _ T _ (Found.Pnp709.inside_far _ _ T rfl)
      (by
        show T + 1 + T + 2 <= T + 1 + (T + 1 + l.length + 1)
        rw [Nat.add_assoc (T + 1) T 2]
        exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_right (T + 1) l.length) 1 |>
          fun q => Nat.le_trans (Nat.le_of_eq (Nat.add_assoc T 1 1)) q) (T + 1))
  have htW : forall i, i < (machF (mach D R D.length)).k + 1 ->
      (TCk.mk (shT (T + 1) (startT R (inpR l))) (T + 1) (code D.length 0)).tape (Wc T l.length) i = false := by
    intro i _
    show shT (T + 1) (startT R (inpR l)) (T + 1 + (T + 1 + l.length + 1)) i = false
    rw [shT_add, Nat.add_right_comm T 1 l.length]
    exact start_far R l (T + l.length) (Nat.le_trans (Nat.le_add_left l.length T) (Nat.le_succ _)) i
  rw [tmk_circuit (machF (mach D R D.length)) (Wc T l.length) T _
    (reads_shF _ _ _ (reads_inF _ R _ l.length) (T + 1)) (nthd l) _
    (fun j b => inS_val (machF (mach D R D.length)) R (code D.length 0) l (rdV (nthd l) []) (fun _ => rfl) (T + 1) j b)
    hin htW hq (machF_next _) j b hj hb, hr.1]
  rfl

end Found.Pnp736

#print axioms Found.Pnp736.inside_mono
#print axioms Found.Pnp736.sel_ff
#print axioms Found.Pnp736.inpR_or
#print axioms Found.Pnp736.rv_ge
#print axioms Found.Pnp736.len_inpR
#print axioms Found.Pnp736.start_far
#print axioms Found.Pnp736.rm_circuit
