/-
  T330 piece 2401. found/Pnp2401 -- the back part of the universal verifier (cell 3, step (S0')).

  back_run: uB (Pnp2400) started at o on 13 = enc z w' with the registers of Lz empty ends at o + 1108 with output
  bit backR z w': takeR z (Pnp2394), then codeR (Pnp2387), then the replay core vOut (Pnp2370) on the next standard
  input z ++ [1] with certificate and record read from w'. Each reject exit lands on push 16 false. The run takes at
  most bB z w' = 12 S + 13 n + 11 + (10 n + 4) + (n + 2)(39 n + 30) + 50 (S + 1) + 24 (n+1)^2 V + 68 (n+1) V + 204 V + 1
  steps, with S = |enc z w'|, n = |z| and V = 4|w'| + 2n + 5.
    * Lz, backR, bB, bb_ok, bb_take, bb_code, back_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2400
import lib.Semi

namespace Found.Pnp2401

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp4 (enc)
open Found.Pnp238 (encP)
open Found.Pnp2338 (rcode)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2345 (jmp_after)
open Found.Pnp2346 (memN)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2360 (app_nil2)
open Found.Pnp2372 (nrm)
open Found.Pnp2376 (splitE splitE_enc)
open Found.Pnp2377 (push_step)
open Found.Pnp2387 (codeR code_sound)
open Found.Pnp2394 (takeR take_run)
open Found.Pnp2400 (uB takeR_len encP_le uv_le cb_mono)

def Lz : List Nat := [16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 61, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78]

def backR (z w' : List Bool) : Bool :=
  match takeR z with
  | none => false
  | some c => match codeR c with
    | none => false
    | some (p, _) => Found.Pnp2370.vOut p (enc (z ++ [true]) (splitE w').1) (nrm (splitE w').2)

def bB (z w' : List Bool) : Nat :=
  12 * (enc z w').length + 13 * z.length + 11 + (10 * z.length + 4) + (z.length + 2) * (39 * z.length + 30) +
    50 * ((enc z w').length + 1) + (24 * (z.length + 1) * (z.length + 1) * (4 * w'.length + 2 * z.length + 5) +
    68 * (z.length + 1) * (4 * w'.length + 2 * z.length + 5) + 204 * (4 * w'.length + 2 * z.length + 5)) + 1

theorem bb_ok (N M1 M2 M3 M4 N5 S n A A' C C' : Nat) (h1 : M1 <= N + (12 * S + 13 * n + 11))
    (h2 : M2 <= M1 + 10 * n + 4) (h3 : M3 <= M2 + A) (hA : A <= A') (h4 : M4 <= M3 + 50 * (S + 1)) (h5 : N5 <= C)
    (hC : C <= C') :
    M4 + N5 + 1 <= N + (12 * S + 13 * n + 11 + (10 * n + 4) + A' + 50 * (S + 1) + C' + 1) := by
  have x2 : M2 <= N + (12 * S + 13 * n + 11) + 10 * n + 4 :=
    Nat.le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
  have x3 := Nat.le_trans h3 (Nat.add_le_add x2 hA)
  have x4 := Nat.le_trans h4 (Nat.add_le_add_right x3 (50 * (S + 1)))
  have x5 := Nat.add_le_add_right (Nat.add_le_add x4 (Nat.le_trans h5 hC)) 1
  have e : N + (12 * S + 13 * n + 11 + (10 * n + 4) + A' + 50 * (S + 1) + C' + 1) =
      N + (12 * S + 13 * n + 11) + 10 * n + 4 + A' + 50 * (S + 1) + C' + 1 := by lib_nat
  rw [e]
  exact x5

theorem bb_take (N M1 M2 S n A' C' : Nat) (h1 : M1 <= N + (12 * S + 13 * n + 11)) (h2 : M2 <= M1 + 10 * n + 4) :
    M2 + 1 <= N + (12 * S + 13 * n + 11 + (10 * n + 4) + A' + 50 * (S + 1) + C' + 1) := by
  have x2 : M2 <= N + (12 * S + 13 * n + 11) + 10 * n + 4 :=
    Nat.le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
  have e : N + (12 * S + 13 * n + 11 + (10 * n + 4) + A' + 50 * (S + 1) + C' + 1) =
      N + (12 * S + 13 * n + 11) + 10 * n + 4 + 1 + (A' + 50 * (S + 1) + C') := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right x2 1) (Nat.le_add_right _ _)

theorem bb_code (N M1 M2 M3 S n A A' C' : Nat) (h1 : M1 <= N + (12 * S + 13 * n + 11)) (h2 : M2 <= M1 + 10 * n + 4)
    (h3 : M3 <= M2 + A) (hA : A <= A') :
    M3 + 1 <= N + (12 * S + 13 * n + 11 + (10 * n + 4) + A' + 50 * (S + 1) + C' + 1) := by
  have x2 : M2 <= N + (12 * S + 13 * n + 11) + 10 * n + 4 :=
    Nat.le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _)
  have x3 := Nat.le_trans h3 (Nat.add_le_add x2 hA)
  have e : N + (12 * S + 13 * n + 11 + (10 * n + 4) + A' + 50 * (S + 1) + C' + 1) =
      N + (12 * S + 13 * n + 11) + 10 * n + 4 + A' + 1 + (50 * (S + 1) + C') := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right x3 1) (Nat.le_add_right _ _)

set_option maxRecDepth 20000 in
theorem back_run (prog : List Ins) (o : Nat) (hf : Frag prog o uB) (z w' : List Bool) (N o0 : Nat)
    (x0 x : Nat -> List Bool) (h : Runs prog N o0 x0 o x) (h13 : x 13 = enc z w')
    (hz : forall i, memN i Lz = true -> x i = []) :
    Exists fun M => Exists fun y => M <= N + bB z w' /\ Runs prog M o0 x0 (o + 1108) y /\
      Found.Owf4.outBit (y 16) = backR z w' := by
  have fpre : Frag prog o Found.Pnp2393.preP := frag_pre prog o _ _ hf
  have ftk : Frag prog (o + 45) (Found.Pnp2394.takeP 1062) := frag_mid prog o Found.Pnp2393.preP _ _ hf
  have fcd : Frag prog (o + 61) (Found.Pnp2389.codeP 1046) :=
    frag_mid prog o (Found.Pnp2393.preP ++ (Found.Pnp2394.takeP 1062).map (shift 45)) _ _ hf
  have finp : Frag prog (o + 182) Found.Pnp2378.inP :=
    frag_mid prog o (Found.Pnp2393.preP ++ ((Found.Pnp2394.takeP 1062).map (shift 45) ++
      (Found.Pnp2389.codeP 1046).map (shift 61))) _ _ hf
  have fcore : Frag prog (o + 242) Found.Pnp2370.coreP :=
    frag_mid prog o (Found.Pnp2393.preP ++ ((Found.Pnp2394.takeP 1062).map (shift 45) ++
      ((Found.Pnp2389.codeP 1046).map (shift 61) ++ Found.Pnp2378.inP.map (shift 182)))) _ _ hf
  obtain ⟨M1, y1, b1, r1, a13, a70, a73, a61, a62, a71, a72, a74, a75, a76, g1⟩ :=
    Found.Pnp2393.pre_run prog o fpre (enc z w') N o0 x0 x h h13 (hz 61 rfl) (hz 62 rfl) (hz 70 rfl) (hz 71 rfl)
      (hz 72 rfl) (hz 73 rfl) (hz 74 rfl) (hz 75 rfl) (hz 76 rfl)
  rw [splitE_enc] at b1 a73
  have tk := take_run prog (o + 45) 1062 ftk z M1 o0 x0 y1 r1 a73 (by rw [g1 46 rfl, hz 46 rfl])
    (by rw [g1 77 rfl, hz 77 rfl]) (by rw [g1 78 rfl, hz 78 rfl])
  show Exists fun M => Exists fun y => M <= N + bB z w' /\ Runs prog M o0 x0 (o + 1108) y /\
    Found.Owf4.outBit (y 16) = (match takeR z with
      | none => false
      | some c => match codeR c with
        | none => false
        | some (p, _) => Found.Pnp2370.vOut p (enc (z ++ [true]) (splitE w').1) (nrm (splitE w').2))
  cases ht : takeR z with
  | none =>
    rw [ht] at tk
    obtain ⟨M2, y2, b2, r2⟩ := tk
    obtain ⟨y3, r3, c16, _⟩ := push_step prog M2 o0 x0 (o + 45 + 1062) y2 r2 16 false (hf 1107 _ rfl)
    refine Exists.intro (M2 + 1) (Exists.intro y3 (And.intro ?_ (And.intro r3 ?_)))
    · exact bb_take N M1 M2 (enc z w').length z.length _ _ b1 b2
    · rw [c16]
      rfl
  | some c =>
    rw [ht] at tk
    obtain ⟨M2, y2, b2, r2, c46, c77, c78, g2⟩ := tk
    have cd := Found.Pnp2389.code_run prog (o + 61) 1046 fcd M2 o0 x0 y2 r2
      (by rw [g2 47 rfl, g1 47 rfl, hz 47 rfl]) (by rw [g2 48 rfl, g1 48 rfl, hz 48 rfl])
      (by rw [g2 50 rfl, g1 50 rfl, hz 50 rfl]) (by rw [g2 51 rfl, g1 51 rfl, hz 51 rfl])
      (by rw [g2 52 rfl, g1 52 rfl, hz 52 rfl])
    rw [c46] at cd
    have hcz : (c.length + 2) * (39 * c.length + 30) <= (z.length + 2) * (39 * z.length + 30) :=
      Nat.mul_le_mul (Nat.add_le_add_right (takeR_len z c ht) 2)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 39 (takeR_len z c ht)) 30)
    show Exists fun M => Exists fun y => M <= N + bB z w' /\ Runs prog M o0 x0 (o + 1108) y /\
      Found.Owf4.outBit (y 16) = (match codeR c with
        | none => false
        | some (p, _) => Found.Pnp2370.vOut p (enc (z ++ [true]) (splitE w').1) (nrm (splitE w').2))
    cases hc : codeR c with
    | none =>
      rw [hc] at cd
      show Exists fun M => Exists fun y => M <= N + bB z w' /\ Runs prog M o0 x0 (o + 1108) y /\
          Found.Owf4.outBit (y 16) = false
      obtain ⟨y3, ⟨M3, b3, r3⟩⟩ := cd
      obtain ⟨y4, r4, d16, _⟩ := push_step prog M3 o0 x0 (o + 61 + 1046) y3 r3 16 false (hf 1107 _ rfl)
      refine Exists.intro (M3 + 1) (Exists.intro y4 (And.intro ?_ (And.intro r4 ?_)))
      · exact bb_code N M1 M2 M3 (enc z w').length z.length _ _ _ b1 b2 b3 hcz
      · rw [d16]
        rfl
    | some v =>
      cases v with
      | mk p r =>
      rw [hc] at cd
      show Exists fun M => Exists fun y => M <= N + bB z w' /\ Runs prog M o0 x0 (o + 1108) y /\
          Found.Owf4.outBit (y 16) = 
          Found.Pnp2370.vOut p (enc (z ++ [true]) (splitE w').1) (nrm (splitE w').2)
      obtain ⟨y3, ⟨M3, b3, r3⟩, e46, e20, e47, e48, e50, e51, e52, g3⟩ := cd
      have s13 : y3 13 = enc z w' := by rw [g3 13 rfl, g2 13 rfl, a13]
      obtain ⟨M4, y4, b4, r4, f35, f36, f13, f40, f41, f42, f43, f44, f45, g4⟩ :=
        Found.Pnp2378.inp_run prog (o + 182) finp z w' M3 o0 x0 y3 r3 s13
          (by rw [g3 35 rfl, g2 35 rfl, g1 35 rfl, hz 35 rfl]) (by rw [g3 36 rfl, g2 36 rfl, g1 36 rfl, hz 36 rfl])
          (by rw [g3 40 rfl, g2 40 rfl, g1 40 rfl, hz 40 rfl]) (by rw [g3 41 rfl, g2 41 rfl, g1 41 rfl, hz 41 rfl])
          (by rw [g3 42 rfl, g2 42 rfl, g1 42 rfl, hz 42 rfl]) (by rw [g3 43 rfl, g2 43 rfl, g1 43 rfl, hz 43 rfl])
          (by rw [g3 44 rfl, g2 44 rfl, g1 44 rfl, hz 44 rfl]) (by rw [g3 45 rfl, g2 45 rfl, g1 45 rfl, hz 45 rfl])
      have q : forall i, memN i [20, 46, 47, 48, 50, 51, 52] = false -> memN i [46, 73, 77, 78] = false ->
          memN i [13, 61, 62, 70, 71, 72, 73, 74, 75, 76] = false ->
          memN i [13, 35, 36, 40, 41, 42, 43, 44, 45] = false -> memN i Lz = true -> y4 i = [] := by
        intro i p1 p2 p3 p4 p5
        rw [g4 i p4, g3 i p1, g2 i p2, g1 i p3, hz i p5]
      have hI : Found.Pnp2353.Inv p 0 [] [] 0 y4 :=
        Found.Pnp2353.Inv.mk (by rw [g4 20 rfl, e20, g2 20 rfl, g1 20 rfl, hz 20 rfl, app_nil2])
          (q 21 rfl rfl rfl rfl rfl) (q 22 rfl rfl rfl rfl rfl) (q 23 rfl rfl rfl rfl rfl) (q 24 rfl rfl rfl rfl rfl)
          (q 25 rfl rfl rfl rfl rfl) (q 26 rfl rfl rfl rfl rfl) (q 27 rfl rfl rfl rfl rfl) (q 28 rfl rfl rfl rfl rfl)
          (q 29 rfl rfl rfl rfl rfl) (q 30 rfl rfl rfl rfl rfl) (q 31 rfl rfl rfl rfl rfl) (q 32 rfl rfl rfl rfl rfl)
          (q 33 rfl rfl rfl rfl rfl) (q 34 rfl rfl rfl rfl rfl)
      have hw := (code_sound c r p hc).2
      obtain ⟨N5, y5, b5, r5, o5⟩ := Found.Pnp2370.core_run prog (o + 242) fcore p hw (nrm (splitE w').2) y4 hI f36
        (q 37 rfl rfl rfl rfl rfl) (q 38 rfl rfl rfl rfl rfl) (q 16 rfl rfl rfl rfl rfl)
      have r6 := jmp_after prog _ o0 x0 _ y5 (runs_seq prog M4 N5 o0 (o + 242) (o + 242 + 864) x0 y4 y5 r4 r5)
        (o + 1108) (hf 1106 _ rfl)
      refine Exists.intro (M4 + N5 + 1) (Exists.intro y5 (And.intro ?_ (And.intro r6 ?_)))
      · have hE : (encP p).length <= z.length := Nat.le_trans (encP_le c r p hc) (takeR_len z c ht)
        rw [f35] at b5
        have hC := Nat.le_trans (Found.Pnp2395.core_le p (nrm (splitE w').2) _)
          (cb_mono _ z.length _ _ hE (uv_le z w'))
        exact bb_ok N M1 M2 M3 M4 N5 (enc z w').length z.length _ _ _ _ b1 b2 b3 hcz b4 b5 hC
      · rw [o5, f35]

end Found.Pnp2401

#print axioms Found.Pnp2401.bb_ok
#print axioms Found.Pnp2401.bb_take
#print axioms Found.Pnp2401.bb_code
#print axioms Found.Pnp2401.back_run
