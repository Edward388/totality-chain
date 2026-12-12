/-
  T330 piece 987. found/Pnp987 -- from the start state to the start of the pc stage (route (a)-2,
  route R1: the format and range stages of Pnp985 run on fixed registers 30 to 35 with w in
  register 2 and T in register 19, so every register the pc stage of Pnp937 reads keeps its start
  value; a copy of register 19 into register 18 then gives exactly PcStart).

  NilR r: r is one of the registers PcStart wants empty (and 18). StartOk w T x0: x0 has w ones in
  2, T ones in 19, and every NilR register empty. frpc_spec: format, glue, range and the copy
  form one StageSpec from LInv x0 0 with T in register 34 to PcStart w T with every register above 35
  at its start value, with the condition of Pnp982.
    * memN, NilR, StartOk; nil_reg, bgt, frpc_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp985
import found.Pnp937

namespace Found.Pnp987

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp948 (Dst)
open Found.Pnp951 (KDst LInv)
open Found.Pnp957 (FmtStageAt decL)
open Found.Pnp961 (InP)
open Found.Pnp967 (RStageAt)
open Found.Pnp970 (StageSpec)
open Found.Pnp973 (FmtC)
open Found.Pnp981 (GlueAt)
open Found.Pnp985 (FFr fr_specF)
open Found.Pnp937 (PcStart)

def memN (r : Nat) : List Nat -> Bool
  | [] => false
  | a :: l => Nat.beq r a || memN r l

def NilR (r : Nat) : Bool := memN r [0, 1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 18, 20, 21, 22, 23, 24, 26, 27]

def StartOk (w T : Nat) (x0 : Nat -> List Bool) : Prop :=
  x0 2 = trs w /\ x0 19 = trs T /\ forall r, NilR r = true -> x0 r = []

theorem nil_reg (x0 y z : Nat -> List Bool) (hN : forall r, NilR r = true -> x0 r = [])
    (hf : FFr 30 35 33 31 32 34 19 x0 y)
    (hd : forall r, Nat.beq r 19 = false -> Nat.beq r 18 = false -> Nat.beq r 1 = false -> z r = y r)
    (r : Nat) (h1 : Nat.beq r 30 = false) (h2 : Nat.beq r 35 = false) (h3 : Nat.beq r 33 = false)
    (h4 : Nat.beq r 31 = false) (h5 : Nat.beq r 32 = false) (h6 : Nat.beq r 34 = false) (h7 : Nat.beq r 19 = false)
    (h8 : Nat.beq r 18 = false) (h9 : Nat.beq r 1 = false) (hr : NilR r = true) : z r = [] := by
  rw [hd r h7 h8 h9, hf r h1 h2 h3 h4 h5 h6 h7]; exact hN r hr

theorem bgt (r c : Nat) (hr : 35 < r) (hc : c <= 35) : Nat.beq r c = false :=
  Found.Pnp927.ne_beq r c (fun e => Nat.lt_irrefl 35 (Nat.lt_of_lt_of_le (e ▸ hr) hc))

theorem frpc_spec (xs : List (List Bool)) (q : List IIns) (o Dn k Bad G k2 Done E X A B Pp Pq Pj Pr R D : Nat)
    (hF : FmtStageAt q o 34 Dn k 30 31 32 2 33 Bad G) (hG : GlueAt q G 30 19 34 33)
    (hR : RStageAt q (G + 9) 34 Done k 30 k2 35 33 31 32 2 E X A B Pp Pq Pj Pr R D Bad)
    (hD : DupAt q Done 19 18 1)
    (w T : Nat) (s : List Bool) (hs : nthS xs k = some s) (P : List IIns) (sP : List Bool)
    (hk2 : nthS xs k2 = some (encP P sP)) (hPw : P.length <= w) (x0 : Nat -> List Bool) (h0 : StartOk w T x0) :
    StageSpec xs q o (Done + 7) Bad (fun x => LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs T)
      (fun y => PcStart w T y /\ forall r, 35 < r -> y r = x0 r)
      (FmtC xs k w T s /\ forall u, u < T -> InP (decL w s) P w u) := by
  have DD : Dst 30 31 32 2 33 := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have KD : KDst 34 30 31 32 2 33 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have S := fr_specF xs q o 34 Dn k 30 31 32 2 33 Bad G 19 k2 35 Done E X A B Pp Pq Pj Pr R D hF DD KD hG hR
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl w T s hs P sP hk2 hPw x0 h0.2.1
  refine ⟨fun x hx hc => ?_, S.2⟩
  obtain ⟨N1, y, R1, ⟨_, _, _, ya⟩, yT, yf⟩ := S.1 x hx hc
  have hN := h0.2.2
  have y18 : y 18 = [] := by rw [yf 18 rfl rfl rfl rfl rfl rfl rfl]; exact hN 18 rfl
  have y1 : y 1 = [] := by rw [yf 1 rfl rfl rfl rfl rfl rfl rfl]; exact hN 1 rfl
  obtain ⟨z, R2, z19, z18, z1, zk⟩ := dup_run xs q Done 19 18 1 hD rfl rfl rfl T y yT y1
  have g := nil_reg x0 y z hN yf zk
  refine ⟨_, z, iruns_seq xs q N1 _ o Done (Done + 7) x y z R1 R2, ?_, fun r hr => ?_⟩
  rotate_left
  · have l : forall c, c <= 35 -> Nat.beq r c = false := fun c hc => bgt r c hr hc
    rw [zk r (l 19 (Nat.le_add_right 19 16)) (l 18 (Nat.le_add_right 18 17)) (l 1 (Nat.le_add_right 1 34))]
    exact yf r (l 30 (Nat.le_add_right 30 5)) (l 35 (Nat.le_refl 35)) (l 33 (Nat.le_add_right 33 2)) (l 31 (Nat.le_add_right 31 4))
      (l 32 (Nat.le_add_right 32 3)) (l 34 (Nat.le_add_right 34 1)) (l 19 (Nat.le_add_right 19 16))
  refine ⟨by rw [z18, y18]; exact Found.Pnp785.app_nil' _, ?_, z1, ?_, g 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    g 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, g 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    g 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, g 8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    g 27 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, g 0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    g 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, g 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, fun m hm => ?_,
    g 26 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, g 13 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    g 14 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, z19⟩
  · rw [g 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]; rfl
  · rw [zk 2 rfl rfl rfl]; exact ya
  · match m, hm with
    | 0, _ => exact g 20 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | 1, _ => exact g 21 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | 2, _ => exact g 22 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | 3, _ => exact g 23 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | 4, _ => exact g 24 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    | k + 5, hk => exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) hk) (Nat.lt_irrefl 5)

end Found.Pnp987

#print axioms Found.Pnp987.nil_reg
#print axioms Found.Pnp987.bgt
#print axioms Found.Pnp987.frpc_spec
