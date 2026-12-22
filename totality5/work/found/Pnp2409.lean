/-
  T330 piece 2409. found/Pnp2409 -- the end test of the lazy diagonal as one program (cell 3, step (S0')).

  For an input z with header z0 = 1^m 0 c (m = |c|, Pnp2394.takeR), Rof k c = n0 + n0^(k+1) + 2 with n0 = 2|c| + 1
  = |z0|, and endB k z says 2^(Rof k c) <= |z| (by Pnp2408.pow_half, 1 <= halfIt (Rof k c) |z|); without a header it
  is false. eP k (100 + 26(k+1) instructions) is preP (Pnp2393), MVALL 61 -> 81 (keeps |z| in unary), takeP
  (Pnp2394; no header goes to the reject end), dcP (n0 in unary), powP (k+1) (n0^(k+1)), two MVALLs and two pushes
  (82 = 1^(Rof k c)) and hlP (Pnp2408). e_run: on inpR (enc z w'), eP k reaches its end with outBit 16 = endB k z
  within eB k z w' steps.
    * tr_app, xE, headE, eFront, tailE, eT, eP, eFront_len, eP_len, Rof, endB, eB, e_arith, e_fail, e_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2408
import lib.Semi

namespace Found.Pnp2409

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len revApp_tr)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13 inpR_other frag_self)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2377 (mv_step push_step)
open Found.Pnp2391 (powP powB pow_run)
open Found.Pnp2393 (preP pre_run)
open Found.Pnp2394 (takeP takeR take_run)
open Found.Pnp2376 (splitE splitE_enc)
open Found.Pnp2398 (len_appG len_mapG pow_len frag_mid2)
open Found.Pnp2402 (runs0)
open Found.Pnp2408 (halfIt hlP hl_loop dcP dc_run)

theorem tr_app : forall (a b : Nat), tr a ++ tr b = tr (a + b)
  | 0, b => by
    show tr b = tr (0 + b)
    rw [Nat.zero_add]
  | a + 1, b => by
    show true :: (tr a ++ tr b) = tr (a + 1 + b)
    rw [tr_app a b]
    have e : a + 1 + b = (a + b) + 1 := by lib_nat
    rw [e]
    rfl

def xE (k : Nat) : Nat := 49 + 26 * (k + 1)

def headE (k : Nat) : List Ins :=
  preP ++ ((mvallP 61 81).map (shift 45) ++ ((takeP (xE k)).map (shift 50) ++ (dcP.map (shift 66) ++ [])))

def eFront (k : Nat) : List Ins := headE k ++ ((powP (k + 1)).map (shift 71) ++ [])

def tailE : List Ins :=
  mvallP 62 82 ++ ((mvallP 61 82).map (shift 5) ++ ([Ins.push 82 true, Ins.push 82 true] ++
    (hlP.map (shift 12) ++ [Ins.jmp 29, Ins.push 16 false])))

def eT (k : Nat) : Nat := 71 + 26 * (k + 1)

def eP (k : Nat) : List Ins := eFront k ++ (tailE.map (shift (eT k)) ++ [])

theorem headE_len (k : Nat) : (headE k).length = 71 := rfl

theorem eFront_len (k : Nat) : (eFront k).length = eT k := by
  show (headE k ++ ((powP (k + 1)).map (shift 71) ++ [])).length = 71 + 26 * (k + 1)
  rw [len_appG, len_appG, len_mapG, pow_len, headE_len]
  rfl

theorem eP_len (k : Nat) : (eP k).length = eT k + 29 := by
  show (eFront k ++ (tailE.map (shift (eT k)) ++ [])).length = eT k + 29
  rw [len_appG, len_appG, len_mapG, eFront_len]
  rfl

def Rof (k : Nat) (c : List Bool) : Nat := 2 * c.length + 1 + 1 * (2 * c.length + 1) ^ (k + 1) + 2

def endB (k : Nat) (z : List Bool) : Bool :=
  match takeR z with
  | none => false
  | some c => Nat.ble 1 (halfIt (Rof k c) z.length)

def eB (k : Nat) (z w' : List Bool) : Nat :=
  match takeR z with
  | none => 12 * (enc z w').length + 13 * z.length + 11 + (3 * z.length + 1) + (10 * z.length + 4) + 1
  | some c => 12 * (enc z w').length + 13 * z.length + 11 + (3 * z.length + 1) + (10 * z.length + 4) +
      (4 * c.length + 2) + powB (k + 1) 1 (2 * c.length + 1) + (3 * (1 * (2 * c.length + 1) ^ (k + 1)) + 1) +
      (3 * (2 * c.length + 1) + 1) + 2 + (7 * z.length + 5 * Rof k c + 3) + 1

theorem e_arith (M1 M3 M4 M5 M6 A1 n L P b n0 R : Nat) (h1 : M1 <= 0 + A1)
    (h3 : M3 <= M1 + (3 * n + 1) + 10 * n + 4) (h4 : M4 <= M3 + (4 * L + 2)) (h5 : M5 <= M4 + P)
    (h6 : M6 <= M5 + (3 * b + 1) + (3 * n0 + 1) + 1 + 1 + (7 * n + 5 * R + 3)) :
    M6 + 1 <= A1 + (3 * n + 1) + (10 * n + 4) + (4 * L + 2) + P + (3 * b + 1) + (3 * n0 + 1) + 2 +
      (7 * n + 5 * R + 3) + 1 := by
  rw [Nat.zero_add] at h1
  have a3 : M3 <= A1 + (3 * n + 1) + 10 * n + 4 :=
    Nat.le_trans h3 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _) _)
  have a4 := Nat.le_trans h4 (Nat.add_le_add_right a3 _)
  have a5 := Nat.le_trans h5 (Nat.add_le_add_right a4 _)
  have a6 := Nat.le_trans h6 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right a5 _) _) _) _) _)
  have e : A1 + (3 * n + 1) + 10 * n + 4 + (4 * L + 2) + P + (3 * b + 1) + (3 * n0 + 1) + 1 + 1 +
      (7 * n + 5 * R + 3) = A1 + (3 * n + 1) + (10 * n + 4) + (4 * L + 2) + P + (3 * b + 1) + (3 * n0 + 1) + 2 +
      (7 * n + 5 * R + 3) := by lib_nat
  rw [e] at a6
  exact Nat.add_le_add_right a6 1

theorem e_fail (M1 M3 A1 n : Nat) (h1 : M1 <= 0 + A1) (h3 : M3 <= M1 + (3 * n + 1) + 10 * n + 4) :
    M3 + 1 <= A1 + (3 * n + 1) + (10 * n + 4) + 1 := by
  rw [Nat.zero_add] at h1
  have a3 : M3 <= A1 + (3 * n + 1) + 10 * n + 4 :=
    Nat.le_trans h3 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _) _)
  have e : A1 + (3 * n + 1) + 10 * n + 4 = A1 + (3 * n + 1) + (10 * n + 4) := by lib_nat
  rw [e] at a3
  exact Nat.add_le_add_right a3 1

set_option maxRecDepth 20000 in
theorem e_run (k : Nat) (z w' : List Bool) :
    Exists fun N => Exists fun y => Runs (eP k) N 0 (inpR (enc z w')) (eP k).length y /\
      Found.Owf4.outBit (y 16) = endB k z /\ N <= eB k z w' := by
  have hf0 := frag_self (eP k)
  have fF : Frag (eP k) 0 (eFront k) := frag_pre (eP k) 0 _ _ hf0
  have fH : Frag (eP k) 0 (headE k) := frag_pre (eP k) 0 _ _ fF
  have fpre : Frag (eP k) 0 preP := frag_pre (eP k) 0 _ _ fH
  have fm1 : Frag (eP k) (0 + 45) (mvallP 61 81) := frag_mid2 (eP k) 0 45 preP (mvallP 61 81) _ fH rfl
  have ft : Frag (eP k) (0 + 50) (takeP (xE k)) :=
    frag_mid2 (eP k) 0 50 (preP ++ (mvallP 61 81).map (shift 45)) (takeP (xE k)) (dcP.map (shift 66) ++ []) fH rfl
  have fd : Frag (eP k) (0 + 66) dcP :=
    frag_mid2 (eP k) 0 66 (preP ++ ((mvallP 61 81).map (shift 45) ++ (takeP (xE k)).map (shift 50))) dcP [] fH rfl
  have fP : Frag (eP k) (0 + 71) (powP (k + 1)) := frag_mid2 (eP k) 0 71 (headE k) (powP (k + 1)) [] fF rfl
  have fT0 := frag_mid2 (eP k) 0 (eT k) (eFront k) tailE [] hf0 (eFront_len k)
  rw [Nat.zero_add] at fT0
  have fT : Frag (eP k) (eT k) tailE := fT0
  have sz : (splitE (enc z w')).1 = z := by rw [splitE_enc]
  obtain ⟨M1, y1, b1, r1, a13, a70, a73, a61, a62, a71, a72, a74, a75, a76, g1⟩ :=
    pre_run (eP k) 0 fpre (enc z w') 0 0 (inpR (enc z w')) (inpR (enc z w')) (runs0 _ 0 _) (inpR_13 _)
      (inpR_other _ 61 rfl) (inpR_other _ 62 rfl) (inpR_other _ 70 rfl) (inpR_other _ 71 rfl) (inpR_other _ 72 rfl)
      (inpR_other _ 73 rfl) (inpR_other _ 74 rfl) (inpR_other _ 75 rfl) (inpR_other _ 76 rfl)
  rw [sz] at a73 a61 b1
  obtain ⟨y2, r2, c61, c81, g2⟩ := mv_step (eP k) M1 0 _ (0 + 45) y1 r1 61 81 fm1 rfl
  rw [a61, tr_len] at r2
  have e81 : y2 81 = tr z.length := by
    rw [c81, a61, g1 81 rfl, inpR_other _ 81 rfl, revApp_tr]
    exact Found.Pnp2360.app_nil2 _
  have t73 : y2 73 = z := by rw [g2 73 rfl rfl, a73]
  have emp2 : forall j, memN j [13, 61, 62, 70, 71, 72, 73, 74, 75, 76] = false -> Nat.beq j 61 = false ->
      Nat.beq j 81 = false -> y2 j = [] := by
    intro j hm p q
    rw [g2 j p q, g1 j hm]
    exact inpR_other _ j (Found.Pnp2346.memN_false j 13 _ hm).1
  have tk := take_run (eP k) (0 + 50) (xE k) ft z _ 0 _ y2 r2 t73 (emp2 46 rfl rfl rfl) (emp2 77 rfl rfl rfl)
    (emp2 78 rfl rfl rfl)
  show Exists fun N => Exists fun y => Runs (eP k) N 0 (inpR (enc z w')) (eP k).length y /\
      Found.Owf4.outBit (y 16) = (match takeR z with
        | none => false
        | some c => Nat.ble 1 (halfIt (Rof k c) z.length)) /\
      N <= (match takeR z with
        | none => 12 * (enc z w').length + 13 * z.length + 11 + (3 * z.length + 1) + (10 * z.length + 4) + 1
        | some c => 12 * (enc z w').length + 13 * z.length + 11 + (3 * z.length + 1) + (10 * z.length + 4) +
            (4 * c.length + 2) + powB (k + 1) 1 (2 * c.length + 1) + (3 * (1 * (2 * c.length + 1) ^ (k + 1)) + 1) +
            (3 * (2 * c.length + 1) + 1) + 2 + (7 * z.length + 5 * Rof k c + 3) + 1)
  rw [eP_len]
  cases hc : takeR z with
  | none =>
    rw [hc] at tk
    obtain ⟨M3, y3, b3, r3⟩ := tk
    have ep : 0 + 50 + xE k = eT k + 28 := by
      show 0 + 50 + (49 + 26 * (k + 1)) = 71 + 26 * (k + 1) + 28
      lib_nat
    rw [ep] at r3
    obtain ⟨y4, r4, c16, _⟩ := push_step (eP k) M3 0 _ (eT k + 28) y3 r3 16 false (fT 28 _ rfl)
    refine Exists.intro _ (Exists.intro y4 (And.intro r4 (And.intro ?_ ?_)))
    · rw [c16]
      rfl
    · exact e_fail M1 M3 _ z.length b1 b3
  | some c =>
    rw [hc] at tk
    obtain ⟨M3, y3, b3, r3, d46, d77, d78, g3⟩ := tk
    obtain ⟨M4, y4, b4, r4, f46, f61, g4⟩ := dc_run (eP k) (0 + 66) fd 0 _ c 0 M3 y3 r3 d46
      (by rw [g3 61 rfl, c61]; rfl)
    rw [Nat.add_zero] at f61
    have p60 : y4 60 = [] := by rw [g4 60 rfl rfl, g3 60 rfl]; exact emp2 60 rfl rfl rfl
    have p62 : y4 62 = tr 1 := by rw [g4 62 rfl rfl, g3 62 rfl, g2 62 rfl rfl, a62]
    have p63 : y4 63 = [] := by rw [g4 63 rfl rfl, g3 63 rfl]; exact emp2 63 rfl rfl rfl
    have p64 : y4 64 = [] := by rw [g4 64 rfl rfl, g3 64 rfl]; exact emp2 64 rfl rfl rfl
    obtain ⟨M5, y5, b5, r5, h60, h61, h62, h63, h64, g5⟩ :=
      pow_run (2 * c.length + 1) 0 _ (eP k) (k + 1) (0 + 71) fP 1 M4 y4 r4 p60 f61 p62 p63 p64
    have r5' : Runs (eP k) M5 0 (inpR (enc z w')) (eT k) y5 := r5
    obtain ⟨y6, r6, k62, k82, g6⟩ := mv_step (eP k) M5 0 _ (eT k) y5 r5' 62 82 (frag_pre (eP k) (eT k) _ _ fT) rfl
    have fm3 : Frag (eP k) (eT k + 5) (mvallP 61 82) := frag_mid (eP k) (eT k) (mvallP 62 82) (mvallP 61 82) _ fT
    obtain ⟨y7, r7, l61, l82, g7⟩ := mv_step (eP k) _ 0 _ (eT k + 5) y6 r6 61 82 fm3 rfl
    obtain ⟨y8, r8, m82, g8⟩ := push_step (eP k) _ 0 _ (eT k + 5 + 5) y7 r7 82 true (fT 10 _ rfl)
    obtain ⟨y9, r9, n82, g9⟩ := push_step (eP k) _ 0 _ (eT k + 5 + 5 + 1) y8 r8 82 true (fT 11 _ rfl)
    have fh : Frag (eP k) (eT k + 12) hlP :=
      frag_mid (eP k) (eT k) (mvallP 62 82 ++ ((mvallP 61 82).map (shift 5) ++ [Ins.push 82 true, Ins.push 82 true]))
        hlP [Ins.jmp 29, Ins.push 16 false] fT
    have y5_82 : y5 82 = [] := by
      rw [g5 82 rfl, g4 82 rfl rfl, g3 82 rfl]
      exact emp2 82 rfl rfl rfl
    have q82 : y9 82 = tr (Rof k c) := by
      rw [n82, m82, l82, g6 61 rfl rfl, h61, k82, h62, y5_82, revApp_tr, revApp_tr,
        Found.Pnp2360.app_nil2, tr_app]
      rfl
    have q81 : y9 81 = tr z.length := by
      rw [g9 81 rfl, g8 81 rfl, g7 81 rfl rfl, g6 81 rfl rfl, g5 81 rfl, g4 81 rfl rfl, g3 81 rfl, e81]
    have q83 : y9 83 = [] := by
      rw [g9 83 rfl, g8 83 rfl, g7 83 rfl rfl, g6 83 rfl rfl, g5 83 rfl, g4 83 rfl rfl, g3 83 rfl]
      exact emp2 83 rfl rfl rfl
    obtain ⟨M10, y10, b10, r10, o16, _⟩ := hl_loop (eP k) (eT k + 12) fh 0 _ (Rof k c) z.length _ y9 r9 q82 q81 q83
    have r11 := Found.Pnp2345.jmp_after (eP k) _ 0 _ (eT k + 12 + 15) y10 r10 (eT k + 29) (fT 27 _ rfl)
    refine Exists.intro _ (Exists.intro y10 (And.intro r11 (And.intro ?_ ?_)))
    · rw [o16]
      rfl
    · rw [h62, tr_len, g6 61 rfl rfl, h61, tr_len] at b10
      exact e_arith M1 M3 M4 M5 M10 _ z.length c.length (powB (k + 1) 1 (2 * c.length + 1))
        (1 * (2 * c.length + 1) ^ (k + 1)) (2 * c.length + 1) (Rof k c) b1 b3 b4 b5 b10

end Found.Pnp2409

#print axioms Found.Pnp2409.tr_app
#print axioms Found.Pnp2409.headE_len
#print axioms Found.Pnp2409.eFront_len
#print axioms Found.Pnp2409.eP_len
#print axioms Found.Pnp2409.e_arith
#print axioms Found.Pnp2409.e_fail
#print axioms Found.Pnp2409.e_run
