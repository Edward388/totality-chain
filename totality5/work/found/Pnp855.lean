/-
  T330 piece 855. found/Pnp855 -- reading the output field of a log record (route (a)-2, route
  R1: the local pc check branches on the output of the step, read from the two bits after the pc
  field).

  OutAt: a read at o of the first output bit (0 goes to Z, 1 to O); from Z two INC blocks and a
  jump to eN; from O one INC block, a read of the second bit at O + 7 (0 to F, 1 to T1), and from
  each of F and T1 one INC block and a jump to eF or eT. If string k is the log string
  encLog w lg T, s < T and the position is at s (w + 2) + w, the run reaches the exit chosen by the
  output of record s (outX) with the position at (s + 1)(w + 2); steps plus 6 ones (y i) are at
  most 21 + 6 ones (x i) (out_run).
    * outX, OutAt; str_out0, str_out1, cost_two, out_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp837
import found.Pnp807

namespace Found.Pnp855

open Found.Pnp774 (IIns inthI binV strAt bitAt)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog encO2)
open Found.Pnp805 (nthS strAt_nthS)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp804 (IIncChain)
open Found.Pnp819 (ones iinc_chainA)
open Found.Pnp796 (bitAt_log)
open Found.Pnp807 (bitAt_out0 bitAt_out1)

def outX (eN eF eT : Nat) : Option Bool -> Nat
  | none => eN
  | some false => eF
  | some true => eT

structure OutAt (q : List IIns) (o k i t Z O F T1 eN eF eT : Nat) : Prop where
  rd0 : inthI q o = some (.rdx k i o Z O)
  cz : IIncChain q Z i t 2
  jz : inthI q (Z + 7 * 2) = some (.base (.jmp eN))
  co : IIncChain q O i t 1
  rd1 : inthI q (O + 7 * 1) = some (.rdx k i (O + 7 * 1) F T1)
  cf : IIncChain q F i t 1
  jf : inthI q (F + 7 * 1) = some (.base (.jmp eF))
  ct : IIncChain q T1 i t 1
  jt : inthI q (T1 + 7 * 1) = some (.base (.jmp eT))

theorem str_out0 (xs : List (List Bool)) (k w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T))
    (hs : s < T) : strAt xs k (s * (w + 2) + w) = bitAt (encO2 (lg s).out) 0 := by
  rw [strAt_nthS xs k _ hk, bitAt_log w lg s w T hs (Nat.lt_of_lt_of_le (Nat.lt_succ_self w) (Nat.le_succ _)),
    bitAt_out0]

theorem str_out1 (xs : List (List Bool)) (k w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T))
    (hs : s < T) : strAt xs k (s * (w + 2) + (w + 1)) = bitAt (encO2 (lg s).out) 1 := by
  rw [strAt_nthS xs k _ hk, bitAt_log w lg s (w + 1) T hs (Nat.lt_succ_self _), bitAt_out1]

theorem cost_two (N1 N2 a b c : Nat) (h1 : N1 + b <= 9 * 1 + a) (h2 : N2 + c <= 9 * 1 + b) :
    1 + N1 + 1 + N2 + 1 + c <= 21 + a := by
  have s := Nat.add_le_add h1 h2
  have e1 : N1 + b + (N2 + c) = N1 + N2 + c + b := by lib_nat
  have e2 : 9 * 1 + a + (9 * 1 + b) = 18 + a + b := by lib_nat
  rw [e1, e2] at s
  have s' := Nat.add_le_add_right (Found.Pnp834.le_cancel_r _ _ _ s) 3
  have e3 : N1 + N2 + c + 3 = 1 + N1 + 1 + N2 + 1 + c := by lib_nat
  have e4 : 18 + a + 3 = 21 + a := by lib_nat
  rw [e3, e4] at s'
  exact s'

theorem out_run (xs : List (List Bool)) (q : List IIns) (o k i t Z O F T1 eN eF eT : Nat) (h : OutAt q o k i t Z O F T1 eN eF eT)
    (hit : Nat.beq i t = false) (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T))
    (hs : s < T) (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2) + w) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 21 + 6 * ones (x i) /\
      IRuns xs q N o x (outX eN eF eT (lg s).out) y /\ binV (y i) = (s + 1) * (w + 2) /\ y t = [] /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> y r = x r := by
  have hb0 := str_out0 xs k w lg T s hk hs
  have hb1 := str_out1 xs k w lg T s hk hs
  have R0 := irun1_rdx xs q o k i o Z O h.rd0 x
  rw [hx, hb0] at R0
  have pos2 : s * (w + 2) + w + 2 = (s + 1) * (w + 2) := by lib_nat
  cases e : (lg s).out with
  | none =>
    rw [e] at R0
    obtain ⟨N1, y, b1, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 2 Z (x i) x h.cz rfl ht
    have R2 := irun1_jmp xs q (Z + 7 * 2) eN h.jz y
    refine ⟨1 + N1 + 1, y, ?_, iruns_seq xs q _ 1 o (Z + 7 * 2) eN x y y (iruns_seq xs q 1 _ o Z _ x x y R0 R1) R2, ?_, t1, k1⟩
    · have e2 : 1 + N1 + 1 + 6 * ones (y i) = N1 + 6 * ones (y i) + 2 := by lib_nat
      rw [e2]
      have e3 : 21 + 6 * ones (x i) = 9 * 2 + 6 * ones (x i) + 3 := by lib_nat
      rw [e3]
      exact Nat.le_trans (Nat.add_le_add_right b1 2) (Nat.add_le_add_left (Nat.le_succ 2) _)
    · rw [i1, hx]; exact pos2
  | some b =>
    rw [e] at R0 hb1
    obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := iinc_chainA xs q i t hit 1 O (x i) x h.co rfl ht
    have R2 := irun1_rdx xs q (O + 7 * 1) k i (O + 7 * 1) F T1 h.rd1 y1
    rw [i1, hx, Nat.add_assoc, hb1] at R2
    cases b with
    | false =>
      obtain ⟨N2, y, b2, R3, i3, t3, k3⟩ := iinc_chainA xs q i t hit 1 F (y1 i) y1 h.cf rfl t1
      have R4 := irun1_jmp xs q (F + 7 * 1) eF h.jf y
      refine ⟨1 + N1 + 1 + N2 + 1, y, ?_, ?_, ?_, t3, ?_⟩
      · exact cost_two N1 N2 _ _ _ b1 b2
      · exact iruns_seq xs q _ 1 o (F + 7 * 1) eF x y y
          (iruns_seq xs q _ _ o F _ x y1 y (iruns_seq xs q _ 1 o (O + 7 * 1) F x y1 y1
            (iruns_seq xs q 1 _ o O _ x x y1 R0 R1) R2) R3) R4
      · rw [i3, i1, hx, Nat.add_assoc]; exact pos2
      · intro r ri rt; rw [k3 r ri rt]; exact k1 r ri rt
    | true =>
      obtain ⟨N2, y, b2, R3, i3, t3, k3⟩ := iinc_chainA xs q i t hit 1 T1 (y1 i) y1 h.ct rfl t1
      have R4 := irun1_jmp xs q (T1 + 7 * 1) eT h.jt y
      refine ⟨1 + N1 + 1 + N2 + 1, y, ?_, ?_, ?_, t3, ?_⟩
      · exact cost_two N1 N2 _ _ _ b1 b2
      · exact iruns_seq xs q _ 1 o (T1 + 7 * 1) eT x y y
          (iruns_seq xs q _ _ o T1 _ x y1 y (iruns_seq xs q _ 1 o (O + 7 * 1) T1 x y1 y1
            (iruns_seq xs q 1 _ o O _ x x y1 R0 R1) R2) R3) R4
      · rw [i3, i1, hx, Nat.add_assoc]; exact pos2
      · intro r ri rt; rw [k3 r ri rt]; exact k1 r ri rt

end Found.Pnp855

#print axioms Found.Pnp855.str_out0
#print axioms Found.Pnp855.str_out1
#print axioms Found.Pnp855.cost_two
#print axioms Found.Pnp855.out_run
