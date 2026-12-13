/-
  T330 piece 1066. found/Pnp1066 -- the accepting pc stage within a step bound (route (a)-2, route
  R1, the time count (viii): the pc stage of Pnp937 is the loop of Pnp885 over the T records on
  the register map of Pnp936; with the bounded loop of Pnp1064 it takes at most Q T + 1 steps when
  every record's step costs at most Q - 2 and the program position starts with at most J bits).

  pc_accB: pc_acc with the bound.
    * pc_accB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp937
import found.Pnp1064
import found.Pnp1030

namespace Found.Pnp1066

open Found.Pnp774 (IIns binV)
open Found.Pnp786 (Ev nextPc)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp879 (Avoid)
open Found.Pnp885 (LoopAt Valid loop_run)
open Found.Pnp888 (loop_no)
open Found.Pnp927 (cs20 ne_beq f20)
open Found.Pnp933 (UPre fresh_hi)
open Found.Pnp936 (um_sregs)

open Found.Pnp937 (PcStart)
open Found.Pnp1056 (bB)
open Found.Pnp1061 (lB)

section
variable (xs : List (List Bool)) (q : List IIns) (o Done : Nat)
  (k f Z O0 F T1 eF eT X1 yes no E1 : Nat)
  (k2 E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT : Nat)
  (X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 : Nat)
  (h : LoopAt q o 18 Done k 1 2 3 4 5 6 7 f Z O0 F T1 8 eF eT X1 26 27 0 yes no E1
      k2 9 10 11 12 E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr' PdF PdT cs20 X
      gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2)
  (w : Nat) (lg : Nat -> Ev) (T : Nat) (hk : nthS xs k = some (encLog w lg T))
  (P : List IIns) (sP : List Bool) (hk2 : nthS xs k2 = some (encP P sP))

include h hk hk2 in
theorem pc_accB (hV : Valid lg P w T) (h0 : (lg 0).pc = 0) (x : Nat -> List Bool) (hS : PcStart w T x) (Q J : Nat)
    (hQ : forall s, s < T -> forall (p1 : List IIns) (ins : IIns) (p2 : List IIns) (mm : Nat), P = p1 ++ ins :: p2 ->
      (lg s).pc = p1.length -> w = (lg s).pc + mm ->
      26 * (lg s).pc + 15 * mm + 31 + (J + bB p1 ins (lg s).out) + 2 <= Q /\ lB p1 ins (lg s).out <= J)
    (hJ : (x 9).length <= J) :
    Exists fun N => Exists fun y => N <= Q * T + 1 /\ IRuns xs q N o x Done y /\ UPre w T 0 y /\ forall r, 27 < r -> y r = x r := by
  obtain ⟨a18, a6, a1, a2, a7, a3, a4, a5, a8, a27, a0, a11, a12, az, a26, a13, a14, a19⟩ := hS
  obtain ⟨N, y, bN, _, R, _, _, yc, yW, yt, y1, y2, y3, yR, _, ya, yn, ym, yz, _, yk⟩ := Found.Pnp1064.loop_runB xs q o 18 Done
    k 1 2 3 4 5 6 7 f Z O0 F T1 8 eF eT X1 26 27 0 yes no E1 k2 9 10 11 12 E0 X0 A B Pp Pq Pj Pr A' B' Pd' Pp' Pj' Pr'
    PdF PdT cs20 X gaP gbP gcP gaR gbR gcR gaJ gbJ gcJ P1F P1T E2 h um_sregs w lg T hk P sP hk2 hV
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩ Q J hQ T 0 x
    (Nat.zero_add T) a18 (by rw [a6]; exact (Nat.zero_mul (w + 2)).symm) a1 a2 a7 a3 a4 a5 a8 a27 a0 a11 a12 az
    ⟨0, a26, fun _ => h0.symm⟩ hJ
  have o6 : Found.Pnp819.ones (x 6) = 0 :=
    Nat.le_antisymm (Found.Pnp1030.ones_le (x 6) 0 (by rw [a6]; exact Nat.zero_lt_one)) (Nat.zero_le _)
  rw [o6] at bN
  have kp : forall g, Nat.ble (g + 1) 20 = true -> (Avoid g [1, 2, 3, 4, 5, 6, 7, 8, 26, 27, 0] /\ Avoid g [9, 10, 7, 0, 11, 12, 8, 26] /\
      Nat.beq g 18 = false) -> y g = x g := fun g hg av =>
    yk g av.1 av.2.1 (f20 g hg 5) av.2.2
  refine ⟨N, y, Nat.le_trans (Nat.le_add_right N _) (by rw [Nat.mul_zero, Nat.zero_add] at bN; exact bN), R, ⟨yc, yW, y1, y2, y3, yt, yR, yn, ym, ?_, yz, ?_, ?_, ya⟩, ?_⟩
  · rw [kp 14 rfl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, rfl⟩]; exact a14
  · rw [kp 13 rfl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, rfl⟩]; exact a13
  · rw [kp 19 rfl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩, rfl⟩]; exact a19
  · intro r hr
    have ne : forall c, c < 28 -> Nat.beq r c = false := fun c hc => ne_beq r c (fun e => by
      rw [e] at hr
      exact Nat.lt_irrefl c (Nat.lt_of_lt_of_le hc hr))
    have l : forall c, Nat.ble (c + 1) 28 = true -> c < 28 := fun c hc => Nat.le_of_ble_eq_true hc
    exact yk r ⟨ne 1 (l 1 rfl), ne 2 (l 2 rfl), ne 3 (l 3 rfl), ne 4 (l 4 rfl), ne 5 (l 5 rfl), ne 6 (l 6 rfl),
      ne 7 (l 7 rfl), ne 8 (l 8 rfl), ne 26 (l 26 rfl), ne 27 (l 27 rfl), ne 0 (l 0 rfl), True.intro⟩
      ⟨ne 9 (l 9 rfl), ne 10 (l 10 rfl), ne 7 (l 7 rfl), ne 0 (l 0 rfl), ne 11 (l 11 rfl), ne 12 (l 12 rfl),
        ne 8 (l 8 rfl), ne 26 (l 26 rfl), True.intro⟩
      (fresh_hi r (Nat.lt_trans (Nat.le_of_ble_eq_true rfl) hr)) (ne 18 (l 18 rfl))

end

end Found.Pnp1066

#print axioms Found.Pnp1066.pc_accB
