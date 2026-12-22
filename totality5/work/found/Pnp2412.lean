/-
  T330 piece 2412. found/Pnp2412 -- the head of the end-case scan (cell 3, step (S0')).

  Z0 c = 1^|c| 0 c is the header part z0 of an input z with takeR z = some c. scHead xF (119 instructions) is preP,
  CLR 61, takeP (a z without header goes to xF), DUP 46 -> 97, push 97 0, DUP 46 -> 98, a loop that puts |c| ones
  on 97 (97 = z0), DBL 97 -> 99, push 91 1 twice, MVALL 99 -> 91 (91 = dbl z0 ++ 11, the prefix of enc z0 W) and
  dcP (61 = 1^|z0|). sh_run: started on a register file whose only nonempty register is 13 = enc z w', with
  takeR z = some c, scHead ends at o + 119 with 91 = dbl (Z0 c) ++ 11, 61 = 1^(2|c|+1), 62 = 1^1, every register
  of TS untouched, 94 and 95 empty (in particular 60, 63-66, 90, 92, 93, 96 and all registers from 100 on are still empty), within
  shB z w' c steps. memN_sub, memN_hi: membership tools for these frames.
    * subB, memN_sub, lt100, memN_hi, TS, tr_cons, tlP, tl_run, Z0, scHead, shB, sh_arith, orf, len_dbl, sh_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2411
import lib.Semi

namespace Found.Pnp2412

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len revApp_tr)
open Found.Pnp4 (enc dbl)
open Found.Pnp77 (clr)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2360 (dupP dup_run app_nil2)
open Found.Pnp2375 (dblP dbl_run)
open Found.Pnp2376 (splitE splitE_enc)
open Found.Pnp2377 (mv_step push_step)
open Found.Pnp2393 (preP pre_run)
open Found.Pnp2394 (takeP takeR take_run)
open Found.Pnp2408 (dcP dc_run)

def subB (L T : List Nat) : Bool :=
  match L with
  | [] => true
  | a :: L => memN a T && subB L T

theorem memN_sub (r : Nat) (T : List Nat) (hT : memN r T = false) : forall L : List Nat, subB L T = true ->
    memN r L = false
  | [], _ => rfl
  | a :: L, h => by
    have ha : memN a T = true := Found.Pnp2367.and_l _ _ h
    show (Nat.beq r a || memN r L) = false
    cases hb : Nat.beq r a with
    | true =>
      rw [Found.Pnp2406.beq_true r a hb, ha] at hT
      cases hT
    | false => exact memN_sub r T hT L (Found.Pnp2367.and_r _ _ h)

def lt100 : List Nat -> Bool
  | [] => true
  | a :: L => Nat.ble (a + 1) 100 && lt100 L

theorem memN_hi (i : Nat) (hi : 100 <= i) : forall L : List Nat, lt100 L = true -> memN i L = false
  | [], _ => rfl
  | a :: L, h => by
    show (Nat.beq i a || memN i L) = false
    rw [Found.Pnp2406.beq_gt i a (Nat.lt_of_lt_of_le (Found.Pnp2367.ble_le _ _ (Found.Pnp2367.and_l _ _ h)) hi),
      memN_hi i hi L (Found.Pnp2367.and_r _ _ h)]
    rfl

def TS : List Nat := [13, 46, 61, 62, 70, 71, 72, 73, 74, 75, 76, 77, 78, 91, 94, 95, 97, 98, 99]

theorem tr_cons : forall (n : Nat) (x : List Bool), tr n ++ true :: x = true :: (tr n ++ x)
  | 0, _ => rfl
  | n + 1, x => by
    show true :: (tr n ++ true :: x) = true :: (true :: (tr n ++ x))
    rw [tr_cons n x]

def tlP : List Ins := [Ins.pop 98 3 1 1, Ins.push 97 true, Ins.jmp 0]

theorem tl_run (prog : List Ins) (o : Nat) (hf : Frag prog o tlP) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (l x : List Bool) (N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y -> y 98 = l -> y 97 = x ->
    Exists fun M => Exists fun z => M <= N + (3 * l.length + 1) /\ Runs prog M o0 x0 (o + 3) z /\ z 98 = [] /\
      z 97 = tr l.length ++ x /\ (forall j, Nat.beq j 97 = false -> Nat.beq j 98 = false -> z j = y j)
  | [], x, N, y, h, y98, y97 => by
    have r := runs_seq _ _ _ _ _ _ _ _ _ h
      (Found.Pnp70.run1_pop_nil prog o 98 (o + 3) (o + 1) (o + 1) (hf 0 _ rfl) y y98)
    exact Exists.intro _ (Exists.intro y (And.intro (Nat.le_refl _) (And.intro r (And.intro y98
      (And.intro y97 (fun _ _ _ => rfl))))))
  | b :: l, x, N, y, h, y98, y97 => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 o y h 98 (o + 3) (o + 1) (o + 1) (hf 0 _ rfl) b l y98
    have e1 : Found.Pnp70.bsel b (o + 1) (o + 1) = o + 1 := by cases b <;> rfl
    rw [e1] at r1
    have r2 := Found.Pnp2345.push_after prog _ o0 x0 (o + 1) _ r1 97 true (hf 1 _ rfl)
    have r3 := Found.Pnp2345.jmp_after prog _ o0 x0 (o + 1 + 1) _ r2 o (hf 2 _ rfl)
    obtain ⟨M, z, bz, rz, z98, z97, fz⟩ := tl_run prog o hf o0 x0 l (true :: x) _ _ r3
      (by rw [upd_other _ 97 98 _ rfl, upd_same]) (by rw [upd_same, upd_other _ 98 97 _ rfl, y97])
    refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro z98 (And.intro ?_ ?_)))))
    · have e : N + 1 + 1 + 1 + (3 * l.length + 1) = N + (3 * (b :: l).length + 1) := by
        show N + 1 + 1 + 1 + (3 * l.length + 1) = N + (3 * (l.length + 1) + 1)
        lib_nat
      rw [← e]
      exact bz
    · rw [z97]
      show tr l.length ++ true :: x = true :: (tr l.length ++ x)
      exact tr_cons l.length x
    · intro j a c
      rw [fz j a c, upd_other _ 97 j _ a, upd_other _ 98 j _ c]

def Z0 (c : List Bool) : List Bool := tr c.length ++ (false :: c)

def scHead (xF : Nat) : List Ins :=
  preP ++ ((clr 61).map (shift 45) ++ ((takeP xF).map (shift 46) ++ ((dupP 46 97 94 95).map (shift 62) ++
    ([Ins.push 97 false] ++ ((dupP 46 98 94 95).map (shift 80) ++ (tlP.map (shift 97) ++ ((dblP 97 99).map (shift 100) ++
    ([Ins.push 91 true, Ins.push 91 true] ++ ((mvallP 99 91).map (shift 109) ++ (dcP.map (shift 114) ++ []))))))))))

def shB (z w' c : List Bool) : Nat :=
  12 * (enc z w').length + 13 * z.length + 11 + (z.length + 1) + (10 * z.length + 4) + (10 * c.length + 3) + 1 +
    (10 * c.length + 3) + (3 * c.length + 1) + (4 * (Z0 c).length + 1) + 1 + 1 + (3 * (2 * (Z0 c).length) + 1) +
    (4 * c.length + 2)

theorem sh_arith (N N1 M2 M3 M4 M5 M6 A1 n L Q : Nat) (h1 : N1 <= N + A1) (h2 : M2 <= N1 + (n + 1) + 10 * n + 4)
    (h3 : M3 <= M2 + (10 * L + 3) + 1 + (10 * L + 3)) (h4 : M4 <= M3 + (3 * L + 1)) (h5 : M5 <= M4 + 4 * Q + 1)
    (h6 : M6 <= M5 + 1 + 1 + (3 * (2 * Q) + 1) + (4 * L + 2)) :
    M6 <= N + (A1 + (n + 1) + (10 * n + 4) + (10 * L + 3) + 1 + (10 * L + 3) + (3 * L + 1) + (4 * Q + 1) + 1 + 1 +
      (3 * (2 * Q) + 1) + (4 * L + 2)) := by
  have a2 := Nat.le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _) _)
  have a3 := Nat.le_trans h3 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right a2 _) _) _)
  have a4 := Nat.le_trans h4 (Nat.add_le_add_right a3 _)
  have a5 := Nat.le_trans h5 (Nat.add_le_add_right (Nat.add_le_add_right a4 _) _)
  have a6 := Nat.le_trans h6 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right a5 _) _) _) _)
  have e : N + A1 + (n + 1) + 10 * n + 4 + (10 * L + 3) + 1 + (10 * L + 3) + (3 * L + 1) + 4 * Q + 1 + 1 + 1 +
      (3 * (2 * Q) + 1) + (4 * L + 2) = N + (A1 + (n + 1) + (10 * n + 4) + (10 * L + 3) + 1 + (10 * L + 3) +
      (3 * L + 1) + (4 * Q + 1) + 1 + 1 + (3 * (2 * Q) + 1) + (4 * L + 2)) := by lib_nat
  rw [e] at a6
  exact a6

theorem orf (b : Bool) : (b || false) = b := by cases b <;> rfl

theorem len_dbl : forall l : List Bool, (dbl l).length = 2 * l.length
  | [] => rfl
  | _ :: l => by
    show (dbl l).length + 1 + 1 = 2 * (l.length + 1)
    rw [len_dbl l]
    lib_nat

set_option maxRecDepth 20000 in
theorem sh_run (prog : List Ins) (o xF : Nat) (hf : Frag prog o (scHead xF)) (z w' c : List Bool)
    (hc : takeR z = some c) (N o0 : Nat) (x0 y : Nat -> List Bool) (h : Runs prog N o0 x0 o y)
    (y13 : y 13 = enc z w') (hy : forall i, Nat.beq i 13 = false -> y i = []) :
    Exists fun M => Exists fun q => M <= N + shB z w' c /\ Runs prog M o0 x0 (o + 119) q /\
      q 91 = dbl (Z0 c) ++ tr 2 /\ q 61 = tr (2 * c.length + 1) /\ q 62 = tr 1 /\ q 94 = [] /\ q 95 = [] /\
      (forall j, memN j TS = false -> q j = y j) := by
  have fpre : Frag prog o preP := frag_pre prog o _ _ hf
  have fc : Frag prog (o + 45) (clr 61) := frag_mid prog o preP (clr 61) _ hf
  have ft : Frag prog (o + 46) (takeP xF) := frag_mid prog o (preP ++ (clr 61).map (shift 45)) (takeP xF) _ hf
  have fd1 : Frag prog (o + 62) (dupP 46 97 94 95) :=
    frag_mid prog o (preP ++ ((clr 61).map (shift 45) ++ (takeP xF).map (shift 46))) (dupP 46 97 94 95) _ hf
  have fd2 : Frag prog (o + 80) (dupP 46 98 94 95) :=
    frag_mid prog o (preP ++ ((clr 61).map (shift 45) ++ ((takeP xF).map (shift 46) ++ ((dupP 46 97 94 95).map (shift 62) ++
      [Ins.push 97 false])))) (dupP 46 98 94 95) _ hf
  have ftl : Frag prog (o + 97) tlP :=
    frag_mid prog o (preP ++ ((clr 61).map (shift 45) ++ ((takeP xF).map (shift 46) ++ ((dupP 46 97 94 95).map (shift 62) ++
      ([Ins.push 97 false] ++ (dupP 46 98 94 95).map (shift 80)))))) tlP _ hf
  have fdb : Frag prog (o + 100) (dblP 97 99) :=
    frag_mid prog o (preP ++ ((clr 61).map (shift 45) ++ ((takeP xF).map (shift 46) ++ ((dupP 46 97 94 95).map (shift 62) ++
      ([Ins.push 97 false] ++ ((dupP 46 98 94 95).map (shift 80) ++ tlP.map (shift 97))))))) (dblP 97 99) _ hf
  have fmv : Frag prog (o + 109) (mvallP 99 91) :=
    frag_mid prog o (preP ++ ((clr 61).map (shift 45) ++ ((takeP xF).map (shift 46) ++ ((dupP 46 97 94 95).map (shift 62) ++
      ([Ins.push 97 false] ++ ((dupP 46 98 94 95).map (shift 80) ++ (tlP.map (shift 97) ++ ((dblP 97 99).map (shift 100) ++
      [Ins.push 91 true, Ins.push 91 true])))))))) (mvallP 99 91) _ hf
  have fdc : Frag prog (o + 114) dcP :=
    frag_mid prog o (preP ++ ((clr 61).map (shift 45) ++ ((takeP xF).map (shift 46) ++ ((dupP 46 97 94 95).map (shift 62) ++
      ([Ins.push 97 false] ++ ((dupP 46 98 94 95).map (shift 80) ++ (tlP.map (shift 97) ++ ((dblP 97 99).map (shift 100) ++
      ([Ins.push 91 true, Ins.push 91 true] ++ (mvallP 99 91).map (shift 109)))))))))) dcP [] hf
  obtain ⟨M1, y1, b1, r1, _, _, a73, a61, a62, _, _, _, _, _, g1⟩ :=
    pre_run prog o fpre (enc z w') N o0 x0 y h y13 (hy 61 rfl) (hy 62 rfl) (hy 70 rfl) (hy 71 rfl) (hy 72 rfl)
      (hy 73 rfl) (hy 74 rfl) (hy 75 rfl) (hy 76 rfl)
  rw [splitE_enc] at a73 a61 b1
  have r2 := Found.Pnp2349.clr_after prog M1 o0 x0 (o + 45) y1 r1 61 fc
  rw [a61, tr_len] at r2
  have u1 : forall j, memN j [13, 61, 62, 70, 71, 72, 73, 74, 75, 76] = false -> y1 j = [] := by
    intro j hj
    rw [g1 j hj]
    exact hy j (memN_false j 13 _ hj).1
  have tk := take_run prog (o + 46) xF ft z _ o0 x0 _ r2 (by rw [upd_other _ 61 73 _ rfl, a73])
    (by rw [upd_other _ 61 46 _ rfl]; exact u1 46 rfl) (by rw [upd_other _ 61 77 _ rfl]; exact u1 77 rfl)
    (by rw [upd_other _ 61 78 _ rfl]; exact u1 78 rfl)
  rw [hc] at tk
  obtain ⟨M3, y3, b3, r3, d46, _, _, g3⟩ := tk
  have u3 : forall j, memN j [13, 61, 62, 70, 71, 72, 73, 74, 75, 76] = false -> memN j [46, 73, 77, 78] = false ->
      y3 j = [] := by
    intro j h1 h2
    rw [g3 j h2, upd_other _ 61 j _ (memN_false j 61 _ (memN_false j 13 _ h1).2).1]
    exact u1 j h1
  obtain ⟨y4, r4, e46, e97, e94, e95, g4⟩ := dup_run prog (o + 62) 46 97 94 95 fd1 rfl rfl rfl rfl rfl rfl y3
    (u3 94 rfl rfl) (u3 95 rfl rfl)
  have r4' := runs_seq _ _ _ _ _ _ _ _ _ r3 r4
  rw [d46] at r4'
  rw [d46, u3 97 rfl rfl, app_nil2] at e97
  obtain ⟨y5, r5, f97, g5⟩ := push_step prog _ o0 x0 (o + 62 + 17) y4 r4' 97 false (hf 79 _ rfl)
  have v46 : y5 46 = c := by rw [g5 46 rfl, e46, d46]
  have v98 : y5 98 = [] := by rw [g5 98 rfl, g4 98 rfl]; exact u3 98 rfl rfl
  obtain ⟨y6, r6, h46, h98, h94, h95, g6⟩ := dup_run prog (o + 80) 46 98 94 95 fd2 rfl rfl rfl rfl rfl rfl y5
    (by rw [g5 94 rfl, e94]) (by rw [g5 95 rfl, e95])
  have r6' := runs_seq _ _ _ _ _ _ _ _ _ r5 r6
  rw [v46] at r6'
  rw [v46, v98, app_nil2] at h98
  have w97 : y6 97 = false :: c := by rw [g6 97 rfl, f97, e97]
  obtain ⟨M7, y7, b7, r7, i98, i97, g7⟩ := tl_run prog (o + 97) ftl o0 x0 c (false :: c) _ y6 r6' h98 w97
  have z99 : y7 99 = [] := by
    rw [g7 99 rfl rfl, g6 99 rfl, g5 99 rfl, g4 99 rfl]
    exact u3 99 rfl rfl
  obtain ⟨M8, y8, b8, r8, j97, j99, g8⟩ := dbl_run prog (o + 100) 97 99 fdb rfl rfl (Z0 c) M7 o0 x0 y7 r7 i97
  rw [z99] at j99
  obtain ⟨y9, r9, k91, g9⟩ := push_step prog M8 o0 x0 (o + 100 + 7) y8 r8 91 true (hf 107 _ rfl)
  obtain ⟨y10, r10, l91, g10⟩ := push_step prog _ o0 x0 (o + 100 + 7 + 1) y9 r9 91 true (hf 108 _ rfl)
  have v91 : y8 91 = [] := by
    rw [g8 91 rfl rfl, g7 91 rfl rfl, g6 91 rfl, g5 91 rfl, g4 91 rfl]
    exact u3 91 rfl rfl
  obtain ⟨y11, r11, m99, m91, g11⟩ := mv_step prog _ o0 x0 (o + 109) y10 r10 99 91 fmv rfl
  have v11 : y11 91 = dbl (Z0 c) ++ tr 2 := by
    rw [m91, l91, g10 99 rfl, g9 99 rfl, j99, k91, v91, Found.Pnp2352.rev_rev]
    rfl
  have v46b : y11 46 = c := by
    rw [g11 46 rfl rfl, g10 46 rfl, g9 46 rfl, g8 46 rfl rfl, g7 46 rfl rfl, h46, v46]
  have v61 : y11 61 = tr 0 := by
    rw [g11 61 rfl rfl, g10 61 rfl, g9 61 rfl, g8 61 rfl rfl, g7 61 rfl rfl, g6 61 rfl, g5 61 rfl, g4 61 rfl,
      g3 61 rfl, upd_same]
    rfl
  obtain ⟨M12, y12, b12, r12, _, n61, g12⟩ := dc_run prog (o + 114) fdc o0 x0 c 0 _ y11 r11 v46b v61
  rw [Nat.add_zero] at n61
  refine Exists.intro M12 (Exists.intro y12 (And.intro ?_ (And.intro r12 (And.intro ?_ (And.intro n61
    (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
  · have bz : (y10 99).length = 2 * (Z0 c).length := by
      rw [g10 99 rfl, g9 99 rfl, j99, Found.Pnp2389.len_rev, len_dbl]
      rfl
    rw [bz] at b12
    exact sh_arith N M1 M3 _ M7 M8 M12 _ z.length c.length (Z0 c).length b1 b3 (Nat.le_refl _) b7 b8 b12
  · rw [g12 91 rfl rfl, v11]
  · rw [g12 62 rfl rfl, g11 62 rfl rfl, g10 62 rfl, g9 62 rfl, g8 62 rfl rfl, g7 62 rfl rfl, g6 62 rfl, g5 62 rfl,
      g4 62 rfl, g3 62 rfl, upd_other _ 61 62 _ rfl, a62]
  · rw [g12 94 rfl rfl, g11 94 rfl rfl, g10 94 rfl, g9 94 rfl, g8 94 rfl rfl, g7 94 rfl rfl, h94]
  · rw [g12 95 rfl rfl, g11 95 rfl rfl, g10 95 rfl, g9 95 rfl, g8 95 rfl rfl, g7 95 rfl rfl, h95]
  · intro j hj
    have s1 := memN_sub j TS hj
    have b46 : Nat.beq j 46 = false := (orf _).symm.trans (s1 [46] rfl)
    have b61 : Nat.beq j 61 = false := (orf _).symm.trans (s1 [61] rfl)
    have b91 : Nat.beq j 91 = false := (orf _).symm.trans (s1 [91] rfl)
    have b97 : Nat.beq j 97 = false := (orf _).symm.trans (s1 [97] rfl)
    have b98 : Nat.beq j 98 = false := (orf _).symm.trans (s1 [98] rfl)
    have b99 : Nat.beq j 99 = false := (orf _).symm.trans (s1 [99] rfl)
    rw [g12 j b46 b61, g11 j b99 b91, g10 j b91, g9 j b91, g8 j b97 b99, g7 j b97 b98, g6 j (s1 _ rfl), g5 j b97,
      g4 j (s1 _ rfl), g3 j (s1 _ rfl), upd_other _ 61 j _ b61, g1 j (s1 _ rfl)]

end Found.Pnp2412

#print axioms Found.Pnp2412.memN_sub
#print axioms Found.Pnp2412.memN_hi
#print axioms Found.Pnp2412.tr_cons
#print axioms Found.Pnp2412.tl_run
#print axioms Found.Pnp2412.sh_arith
#print axioms Found.Pnp2412.orf
#print axioms Found.Pnp2412.len_dbl
#print axioms Found.Pnp2412.sh_run
