/-
  T330 piece 1124. found/Pnp1124 -- the diagonal simulator as one run (route (a)-2, PNP_MAP note 90:
  a program with a jump at o0 to the setup stage at oS (Pnp1118), whose end oS + 234 is the entry o
  of a stage with the step bound B (the universal check, Pnp1122), and the output block of Pnp1112
  at its two exits; started at o0 with empty registers on strings whose string 0 is the code of a
  normal-form program with header w K a (c' + 1), it reaches the exit Ex with output bit false
  when the condition C of the stage holds and with output bit true when C fails, within
  1 + sB + B + (M + B + 3) steps).

  JAt, SimAt, sB; sim_gen.
    * JAt, SimAt, sB; sim_gen.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1119
import found.Pnp1112

namespace Found.Pnp1124

open Found.Pnp774 (IIns)
open Found.Pnp774 (inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp843 (costF)
open Found.Pnp778 (emp)
open Found.Pnp987 (StartOk)
open Found.Pnp951 (LInv)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1112 (OutAt out_acc out_rej)
open Found.Pnp1118 (SetupAt setup_run)

structure JAt (q : List IIns) (o e : Nat) : Prop where
  j : inthI q o = some (.base (.jmp e))

structure SimAt (q : List IIns) (o0 oS o Bad o3 Ex : Nat) : Prop where
  en : JAt q o0 oS
  st : SetupAt q oS
  eo : oS + 21 + 85 + 21 + 85 + 22 = o
  out : OutAt q Bad o3 Ex

/-- The step bound of the setup stage. -/
def sB (w K a c L : Nat) : Nat :=
  (27 + costF [w, K, 1, 1, 1] + 27 + costF [a, c, 2, 2, 2]) +
    (a * (24 * L + 4) + (27 + costF [w, K, 1, 1, 1] + 27 + costF [a, c, 2, 2, 2]) + 1 + (3 * c + 1) +
      (7 * (c + a * L) + 2))

theorem sim_gen (xs : List (List Bool)) (q : List IIns) (o0 oS o Bad o3 Ex : Nat) (h : SimAt q o0 oS o Bad o3 Ex)
    (w K a c' : Nat) (P : List IIns) (s : List Bool)
    (hk : nthS xs 0 = some (encP (.rdx w K 1 1 1 :: .rdx a (c' + 1) 2 2 2 :: P) s))
    (Post : (Nat -> List Bool) -> Prop) (C : Prop) (B M : Nat)
    (hM : sB w K a (c' + 1) (encP (.rdx w K 1 1 1 :: .rdx a (c' + 1) 2 2 2 :: P) s).length <= M)
    (hU : forall x0 : Nat -> List Bool,
      StartOk w (c' + a * (encP (.rdx w K 1 1 1 :: .rdx a (c' + 1) 2 2 2 :: P) s).length + 1) x0 ->
      x0 35 = [] -> x0 9 = [] -> x0 40 = trs K ->
      StageSpecB xs q o o3 Bad
        (fun x => (LInv 30 31 32 2 33 34 w x0 0 x /\
            x 34 = trs (c' + a * (encP (.rdx w K 1 1 1 :: .rdx a (c' + 1) 2 2 2 :: P) s).length + 1)) /\
          forall r, (x r).length <= M) Post C B) :
    (C -> Exists fun N => Exists fun y => N <= 1 + M + B + (M + B + 3) /\ IRuns xs q N o0 emp Ex y /\
      Found.Owf4.outBit (y 16) = false) /\
    ((C -> False) -> Exists fun N => Exists fun y => N <= 1 + M + B + (M + B + 3) /\ IRuns xs q N o0 emp Ex y /\
      Found.Owf4.outBit (y 16) = true) := by
  have R0 := Found.Pnp801.irun1_jmp xs q o0 oS h.en.j emp
  obtain ⟨Ns, y, bs, Rs, y2, y40, y19, y34, yN, y9, y30, y31, y32, y33, y35⟩ :=
    setup_run xs q oS h.st w K a (c' + 1) P s hk
  have bs' : Ns <= M := Nat.le_trans bs hM
  have e1 : c' + 1 + a * (encP (.rdx w K 1 1 1 :: .rdx a (c' + 1) 2 2 2 :: P) s).length =
      c' + a * (encP (.rdx w K 1 1 1 :: .rdx a (c' + 1) 2 2 2 :: P) s).length + 1 := Nat.succ_add _ _
  rw [e1] at y19 y34
  obtain ⟨st, li⟩ := Found.Pnp1119.start_of_setup w _ y y2 y19 y34 yN y30 y31 y32 y33
  have pre : (LInv 30 31 32 2 33 34 w y 0 y /\
      y 34 = trs (c' + a * (encP (.rdx w K 1 1 1 :: .rdx a (c' + 1) 2 2 2 :: P) s).length + 1)) /\
      forall r, (y r).length <= M := ⟨li, fun r => by
        have := Found.Pnp1016.iruns_len xs q Ns oS _ emp y Rs r
        have h0 : (y r).length <= 0 + Ns := this
        rw [Nat.zero_add] at h0
        exact Nat.le_trans h0 bs'⟩
  have RS : IRuns xs q (1 + Ns) o0 emp o y := by
    have := iruns_seq xs q 1 Ns o0 oS (oS + 21 + 85 + 21 + 85 + 22) emp emp y R0 Rs
    rw [h.eo] at this
    exact this
  have hS := hU y st y35 y9 y40
  have len16 : forall (N o' : Nat) (y' : Nat -> List Bool), N <= B -> IRuns xs q N o y o' y' -> (y' 16).length <= M + B :=
      fun N o' y' hN R => by
    have := Found.Pnp1016.iruns_len xs q N o o' y y' R 16
    exact Nat.le_trans this (Nat.add_le_add (pre.2 16) hN)
  constructor
  · intro hC
    obtain ⟨N, y', bN, R, _⟩ := hS.1 y pre hC
    obtain ⟨z, Rz, oz, _⟩ := out_rej xs q Bad o3 Ex h.out y'
    refine ⟨1 + Ns + N + ((y' 16).length + 1 + 1), z, ?_,
      iruns_seq xs q _ _ o0 o3 Ex emp y' z (iruns_seq xs q _ N o0 o o3 emp y y' RS R) Rz, oz⟩
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left bs' 1) bN)
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (len16 N _ y' bN R) 1) 1)
        (Nat.add_le_add_left (Nat.le_succ 2) (M + B)))
  · intro hC
    obtain ⟨N, y', bN, R⟩ := hS.2 y pre hC
    obtain ⟨z, Rz, oz, _⟩ := out_acc xs q Bad o3 Ex h.out y'
    refine ⟨1 + Ns + N + ((y' 16).length + 1 + 1 + 1), z, ?_,
      iruns_seq xs q _ _ o0 Bad Ex emp y' z (iruns_seq xs q _ N o0 o Bad emp y y' RS R) Rz, oz⟩
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left bs' 1) bN)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (len16 N _ y' bN R) 1) 1) 1)

end Found.Pnp1124

#print axioms Found.Pnp1124.sim_gen
