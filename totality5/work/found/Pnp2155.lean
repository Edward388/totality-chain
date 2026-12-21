/-
  T330 piece 2155. found/Pnp2155 -- the supplies of the front test (route (a)-2, concrete checker H10 step
  (v), part (E6) F6). The front test starts with every register empty and its branches read constant
  supplies. With the register numbers of the front test fixed (1: onesL W, 2: onesL W, 3: onesL s,
  4: onesL (N + 3), 5: the bits of N + 1, 6: the bits of the pointer pj, 7: the count nJ in unary;
  8, 9, 35 and the block 11 .. 14 are scratch), SetupAt pushes the six constants (PushesAt, Pnp1343),
  reads the count field at address 0 (FldAtS, Pnp1337) onto 8, clears the position register 13, and turns
  8 into unary on 7 (BUAt, Pnp1323). setup_run: from the empty state it ends at e with the seven supplies
  set and every other register empty. rA_ones: pushing ones gives ones.

  rA_ones, SetupAt, setup_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2154

namespace Found.Pnp2155

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1337 (FldAtS fldS_run)
open Found.Pnp1343 (PushesAt pushes_run)
open Found.Pnp1323 (BUAt Dist4 bu_run)
open Found.Pnp2125 (split)
open Found.Pnp2149 (in4)
open Found.Pnp2151 (aB aB_spec)

theorem rA_ones : forall (n m : Nat), rA (onesL n) (onesL m) = onesL (n + m)
  | 0, m => by rw [Nat.zero_add]; rfl
  | n + 1, m => by
    show rA (onesL n) (onesL (m + 1)) = onesL (n + 1 + m)
    rw [rA_ones n (m + 1), Nat.add_succ, Nat.succ_add]

theorem rA_ones0 (n : Nat) : rA (onesL n) [] = onesL n := rA_ones n 0

structure SetupAt (q : List IIns) (o o1 o2 o3 o4 o5 o6 o7 e k W s N : Nat) (pj : List Bool) : Prop where
  p1 : PushesAt q o 1 (onesL W)
  e1 : o1 = o + (onesL W).length
  p2 : PushesAt q o1 2 (onesL W)
  e2 : o2 = o1 + (onesL W).length
  p3 : PushesAt q o2 3 (onesL s)
  e3 : o3 = o2 + (onesL s).length
  p4 : PushesAt q o3 4 (onesL (N + 3))
  e4 : o4 = o3 + (onesL (N + 3)).length
  p5 : PushesAt q o4 5 (aB (N + 1))
  e5 : o5 = o4 + (aB (N + 1)).length
  p6 : PushesAt q o5 6 (aB (binV pj))
  e6 : o6 = o5 + (aB (binV pj)).length
  rd : FldAtS q o6 k 1 10 8
  cl : Found.Pnp861.ClrAt q (o6 + 25) 13 o7
  bu : BUAt q o7 8 9 7 35 e

/-- The state after the supplies: given values on 1 .. 7, empty elsewhere. -/
def SupS (W s N nJ : Nat) (pj : List Bool) (y : Nat -> List Bool) : Prop :=
  y 1 = onesL W /\ y 2 = onesL W /\ y 3 = onesL s /\ y 4 = onesL (N + 3) /\ binV (y 5) = N + 1 /\
  binV (y 6) = binV pj /\ y 7 = onesL nJ /\
  forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
    Nat.beq i 5 = false -> Nat.beq i 6 = false -> Nat.beq i 7 = false -> y i = []

theorem setup_run (xs : List (List Bool)) (q : List IIns) (o o1 o2 o3 o4 o5 o6 o7 e k W s N : Nat) (pj : List Bool)
    (he : SetupAt q o o1 o2 o3 o4 o5 o6 o7 e k W s N pj) :
    Exists fun Nn => Exists fun y => IRuns xs q Nn o (fun _ => []) e y /\
      SupS W s N (binV (Found.Pnp1430.fN xs k 0 W 0)) pj y := by
  obtain ⟨y1, R1, v1, f1⟩ := pushes_run xs q 1 (onesL W) o (fun _ => []) he.p1
  rw [<- he.e1] at R1
  obtain ⟨y2, R2, v2, f2⟩ := pushes_run xs q 2 (onesL W) o1 y1 he.p2
  rw [<- he.e2] at R2
  obtain ⟨y3, R3, v3, f3⟩ := pushes_run xs q 3 (onesL s) o2 y2 he.p3
  rw [<- he.e3] at R3
  obtain ⟨y4, R4, v4, f4⟩ := pushes_run xs q 4 (onesL (N + 3)) o3 y3 he.p4
  rw [<- he.e4] at R4
  obtain ⟨y5, R5, v5, f5⟩ := pushes_run xs q 5 (aB (N + 1)) o4 y4 he.p5
  rw [<- he.e5] at R5
  obtain ⟨y6, R6, v6, f6⟩ := pushes_run xs q 6 (aB (binV pj)) o5 y5 he.p6
  rw [<- he.e6] at R6
  -- y6: registers 1 .. 6 set, everything else empty
  have g6 : forall i, Nat.beq i 1 = false -> Nat.beq i 2 = false -> Nat.beq i 3 = false -> Nat.beq i 4 = false ->
      Nat.beq i 5 = false -> Nat.beq i 6 = false -> y6 i = [] := fun i a b c d f g => by
    rw [f6 i g, f5 i f, f4 i d, f3 i c, f2 i b, f1 i a]
  have s1 : y6 1 = onesL W := by
    rw [f6 1 rfl, f5 1 rfl, f4 1 rfl, f3 1 rfl, f2 1 rfl, v1]; exact rA_ones0 W
  have s2 : y6 2 = onesL W := by rw [f6 2 rfl, f5 2 rfl, f4 2 rfl, f3 2 rfl, v2, f1 2 rfl]; exact rA_ones0 W
  have s3 : y6 3 = onesL s := by rw [f6 3 rfl, f5 3 rfl, f4 3 rfl, v3, f2 3 rfl, f1 3 rfl]; exact rA_ones0 s
  have s4 : y6 4 = onesL (N + 3) := by rw [f6 4 rfl, f5 4 rfl, v4, f3 4 rfl, f2 4 rfl, f1 4 rfl]; exact rA_ones0 (N + 3)
  have s5 : binV (y6 5) = N + 1 := by rw [f6 5 rfl, v5, f4 5 rfl, f3 5 rfl, f2 5 rfl, f1 5 rfl]; exact aB_spec (N + 1)
  have s6 : binV (y6 6) = binV pj := by rw [v6, f5 6 rfl, f4 6 rfl, f3 6 rfl, f2 6 rfl, f1 6 rfl]; exact aB_spec (binV pj)
  obtain ⟨N7, y7, _, R7, w7, a1, a2, v3', a4, d7, k7, _⟩ := fldS_run xs q o6 k 1 10 8 he.rd
    (in4 10 8 rfl rfl rfl rfl) rfl (in4 10 1 rfl rfl rfl rfl) W [] [] y6 s1 (g6 11 rfl rfl rfl rfl rfl rfl)
    (g6 12 rfl rfl rfl rfl rfl rfl) (g6 13 rfl rfl rfl rfl rfl rfl) (g6 14 rfl rfl rfl rfl rfl rfl) (g6 8 rfl rfl rfl rfl rfl rfl)
  obtain ⟨y8, R8, c8, k8⟩ := Found.Pnp861.clr_run xs q (o6 + 25) 13 o7 he.cl (y7 13) y7 rfl
  have h8 : y8 8 = rdL xs k 0 W [] := by rw [k8 8 rfl, d7]; rfl
  obtain ⟨N9, y9, _, R9, z8, z9, u7, z35, k9⟩ := bu_run xs q o7 8 9 7 35 e he.bu ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (rdL xs k 0 W []) y8 h8 (by rw [k8 9 rfl, k7 9 (in4 10 9 rfl rfl rfl rfl) rfl rfl]; exact g6 9 rfl rfl rfl rfl rfl rfl)
    (by rw [k8 7 rfl, k7 7 (in4 10 7 rfl rfl rfl rfl) rfl rfl]; exact g6 7 rfl rfl rfl rfl rfl rfl)
    (by rw [k8 35 rfl, k7 35 (in4 10 35 rfl rfl rfl rfl) rfl rfl]; exact g6 35 rfl rfl rfl rfl rfl rfl)
  have R := iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q _ _ _ _ _ _ _ _ R3
    (iruns_seq xs q _ _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 (iruns_seq xs q _ _ _ _ _ _ _ _ R6
    (iruns_seq xs q _ _ _ _ _ _ _ _ R7 (iruns_seq xs q _ _ _ _ _ _ _ _ R8 R9)))))))
  -- registers outside 7, 8, 9, 35 after the count: as after the clear
  have b9 : forall i, Nat.beq i 7 = false -> Nat.beq i 8 = false -> Nat.beq i 9 = false -> Nat.beq i 35 = false -> y9 i = y8 i :=
    fun i a b c d => k9 i b c a d
  have b8 : forall i, Nat.beq i 13 = false -> Nat.beq i 8 = false -> Nat.beq i 1 = false ->
      (forall j, 1 <= j -> j <= 4 -> Nat.beq i (10 + j) = false) -> y8 i = y6 i := fun i a b c d => by
    rw [k8 i a, k7 i d b c]
  refine ⟨_, y9, R, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b9 1 rfl rfl rfl rfl, k8 1 rfl, w7]
  · rw [b9 2 rfl rfl rfl rfl, b8 2 rfl rfl rfl (in4 10 2 rfl rfl rfl rfl)]; exact s2
  · rw [b9 3 rfl rfl rfl rfl, b8 3 rfl rfl rfl (in4 10 3 rfl rfl rfl rfl)]; exact s3
  · rw [b9 4 rfl rfl rfl rfl, b8 4 rfl rfl rfl (in4 10 4 rfl rfl rfl rfl)]; exact s4
  · rw [b9 5 rfl rfl rfl rfl, b8 5 rfl rfl rfl (in4 10 5 rfl rfl rfl rfl)]; exact s5
  · rw [b9 6 rfl rfl rfl rfl, b8 6 rfl rfl rfl (in4 10 6 rfl rfl rfl rfl)]; exact s6
  · rw [u7]
    show onesL (binV (rdL xs k 0 W [])) = onesL (binV (rdL xs k (0 + 0 * W) W []))
    rw [Nat.zero_mul]
  · intro i c1 c2 c3 c4 c5 c6 c7
    refine split i 8 (fun e => by rw [e]; exact z8) (fun d8 => ?_)
    refine split i 9 (fun e => by rw [e]; exact z9) (fun d9 => ?_)
    refine split i 35 (fun e => by rw [e]; exact z35) (fun d35 => ?_)
    rw [b9 i c7 d8 d9 d35]
    refine split i 13 (fun e => by rw [e]; exact c8) (fun d13 => ?_)
    refine split i 11 (fun e => by rw [e, k8 11 rfl]; exact a1) (fun d11 => ?_)
    refine split i 12 (fun e => by rw [e, k8 12 rfl]; exact a2) (fun d12 => ?_)
    refine split i 14 (fun e => by rw [e, k8 14 rfl]; exact a4) (fun d14 => ?_)
    rw [b8 i d13 d8 c1 (in4 10 i d11 d12 d13 d14)]
    exact g6 i c1 c2 c3 c4 c5 c6

end Found.Pnp2155

#print axioms Found.Pnp2155.rA_ones
#print axioms Found.Pnp2155.rA_ones0
#print axioms Found.Pnp2155.setup_run
