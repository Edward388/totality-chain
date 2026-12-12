/-
  T330 piece 745. found/Pnp745 -- the output wire of the register-program circuit (route (a)-3,
  step (a3-2)).

  Append one wire to the circuit of Pnp736: the output formula topF (Pnp742) over the time-T layout
  wires of cells T + 2, ..., Wc - 1, reading track a' + 1 (present) and track v' + 1 (value). Its
  value is topBit of the tape of the track machine after T steps (out_wire), as long as a', v' are
  tracks of the machine. The range version topF_valR needs the wires only on the cells it reads.
    * ixT, nO; rdW_last, topF_valR, bit_lt, nO_add, out_wire.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp736
import found.Pnp742

namespace Found.Pnp745

open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins)
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC evalC_app)
open Found.Pnp43 (TMk Tape K rule)
open Found.Pnp44 (TCk tmRun lay)
open Found.Pnp56 (mach code)
open Found.Pnp58 (startT)
open Found.Pnp59 (inpR)
open Found.Pnp712 (shT)
open Found.Pnp715 (genC)
open Found.Pnp727 (inF)
open Found.Pnp730 (shF)
open Found.Pnp733 (machF)
open Found.Pnp736 (Wc rm_circuit)
open Found.Pnp739 (topBit)
open Found.Pnp742 (topF lay_track)

theorem rdW_last : forall (vs : List Bool) (v : Bool), rdW (vs ++ [v]) vs.length = v
  | [], _ => rfl
  | _ :: vs, v => rdW_last vs v

theorem topF_valR (a : Sum Nat Nat -> Bool) (t : Tape) (ix : Nat -> Nat -> Nat) (bA bV A V : Nat) :
    forall p n, (forall j, p <= j -> j <= p + n -> a (.inr (ix j bA)) = t j A) ->
      (forall j, p <= j -> j < p + n -> a (.inr (ix j bV)) = t j V) ->
      evV a (topF ix bA bV p n) = topBit t A V p n
  | _, 0, _, _ => rfl
  | p, n + 1, hA, hV => by
    have hp : p <= p + (n + 1) := Nat.le_add_right p (n + 1)
    have hp1 : p + 1 <= p + (n + 1) := Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) p
    have e : p + 1 + n = p + (n + 1) := Found.Pnp47.shift p n
    show ((a (.inr (ix p bA)) && !(a (.inr (ix (p + 1) bA))) && a (.inr (ix p bV))) ||
      evV a (topF ix bA bV (p + 1) n)) = ((t p A && !(t (p + 1) A) && t p V) || topBit t A V (p + 1) n)
    rw [hA p (Nat.le_refl p) hp, hA (p + 1) (Nat.le_succ p) hp1,
      hV p (Nat.le_refl p) (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) hp1),
      topF_valR a t ix bA bV A V (p + 1) n
        (fun j h1 h2 => hA j (Nat.le_trans (Nat.le_succ p) h1) (by rw [<- e]; exact h2))
        (fun j h1 h2 => hV j (Nat.le_trans (Nat.le_succ p) h1) (by rw [<- e]; exact h2))]

theorem bit_lt (M : TMk) (a : Nat) (ha : a < M.k) : M.m + a + 2 < K M := by
  show M.m + a + 2 < M.m + 2 + M.k
  rw [Nat.add_right_comm M.m a 2]
  exact Nat.add_lt_add_left ha _

/-- The cells T + 2, ..., Wc - 1. -/
def nO (T n : Nat) : Nat := T + 1 + n

theorem nO_add (T n : Nat) : T + 1 + 1 + nO T n = Wc T n := by
  show T + 1 + 1 + (T + 1 + n) = T + 1 + (T + 1 + n + 1)
  rw [Nat.add_assoc (T + 1) 1 (T + 1 + n), Nat.add_comm 1 (T + 1 + n)]

/-- The layout wire of cell j, bit b at time T. -/
def ixT (M : TMk) (W T : Nat) (j b : Nat) : Nat := 0 + T * ((W + 1) * K M) + j * K M + b

/-- The appended output wire reads topBit of the tape after T steps. -/
theorem out_wire (D : List Ins) (R : Nat) (l : List Bool) (T a v : Nat)
    (ha : a < (mach D R D.length).k) (hv : v < (mach D R D.length).k) :
    rdW (accC (nthd l) (evalC (nthd l) (genC (shF (machF (mach D R D.length)) (code D.length 0) (T + 1)
        (inF (machF (mach D R D.length)) R (code D.length 0) l.length))
        (rule (machF (mach D R D.length))) (K (machF (mach D R D.length))) (Wc T l.length) T))
        [topF (ixT (machF (mach D R D.length)) (Wc T l.length) T) ((mach D R D.length).m + a + 2)
          ((mach D R D.length).m + v + 2) (T + 1 + 1) (nO T l.length)])
      (evalC (nthd l) (genC (shF (machF (mach D R D.length)) (code D.length 0) (T + 1)
        (inF (machF (mach D R D.length)) R (code D.length 0) l.length))
        (rule (machF (mach D R D.length))) (K (machF (mach D R D.length))) (Wc T l.length) T)).length =
    topBit (tmRun (mach D R D.length) T (TCk.mk (shT (T + 1) (startT R (inpR l))) (T + 1) (code D.length 0))).tape
      (a + 1) (v + 1) (T + 1 + 1) (nO T l.length) := by
  show rdW (_ ++ [_]) _ = _
  rw [rdW_last]
  refine topF_valR _ _ _ _ _ _ _ (T + 1 + 1) (nO T l.length) (fun j _ h2 => ?_) (fun j _ h2 => ?_)
  · rw [nO_add] at h2
    show rdW _ (ixT _ _ T j _) = _
    rw [<- lay_track]
    exact rm_circuit D R l T j _ h2 (bit_lt _ a ha)
  · rw [nO_add] at h2
    show rdW _ (ixT _ _ T j _) = _
    rw [<- lay_track]
    exact rm_circuit D R l T j _ (Nat.le_of_lt h2) (bit_lt _ v hv)

end Found.Pnp745

#print axioms Found.Pnp745.rdW_last
#print axioms Found.Pnp745.topF_valR
#print axioms Found.Pnp745.bit_lt
#print axioms Found.Pnp745.nO_add
#print axioms Found.Pnp745.out_wire
