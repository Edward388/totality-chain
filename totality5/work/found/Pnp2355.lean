/-
  T330 piece 2355. found/Pnp2355 -- one round of the replay verifier on a jump instruction and at the end of the
  program (cell 3, step (S0')).

  jent: the block jT (Pnp2353, offsets 213--215) reads the record entry of a jump step and jumps to SETPC 23.
  round_jmp: on a jump instruction the round reads the entry, sets the counter to the target and restores the
  invariant with the stack unchanged. round_end: at pc = |p| (no instruction) the round reads the end mark of the
  program code, reads the entry and restores the invariant with the same counter and stack. Both match stkStep and
  nextPc of Pnp2300 and stay within 16 |encP p| + 8 r + 50 steps.
    * jent, len_jmp, bnd_j, bnd_e, round_jmp, round_end.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2354
import lib.Semi

namespace Found.Pnp2355

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp70 (run1_pop_cons)
open Found.Pnp23 (tr tr_len)
open Found.Pnp238 (unC encI encP)
open Found.Pnp650 (len_app)
open Found.Pnp2300 (nextPc stkStep)
open Found.Pnp2338 (ent)
open Found.Pnp2342 (cat skN skN_le frag_mid)
open Found.Pnp2344 (runs_pt)
open Found.Pnp2345 (read_jmp read_end jmp_after)
open Found.Pnp2346 (memN memN_false agree rt)
open Found.Pnp2347 (preP fetch_pre frag_pre runs_N mvall_after)
open Found.Pnp2349 (entX entS entS_le ent_after entX_same)
open Found.Pnp2352 (enc_end nth_end rev_rev)
open Found.Pnp2353 (B1 B2 B3 B4 B5 B6 B7 B8 B9 jT rndP Inv regs Keep rev_unC len_rev len_cat Out out_of)
open Found.Pnp2354 (fld setU Res)

set_option maxRecDepth 8000 in
theorem jent (prog : List Ins) (o xL xR : Nat) (hf : Frag prog o (rndP xL xR)) (N : Nat) (x : Nat -> List Bool)
    (Y : Nat -> List Bool) (h : Runs prog N o x (o + 213) Y) (e : Option Bool) (w : List Bool) (hy : Y 30 = ent e ++ w) :
    Runs prog (N + entS e + 1) o x (o + 167) (upd Y 30 w) := by
  have q : Runs prog (N + entS e) o x (o + 215) (upd Y 30 w) := by
    cases e with
    | none =>
      exact runs_seq _ _ _ _ _ _ _ _ _ h (run1_pop_cons prog (o + 213) 30 (o + 208) (o + 215) (o + 214) (hf 213 _ rfl) Y false w hy)
    | some b =>
      have s0 := run1_pop_cons prog (o + 213) 30 (o + 208) (o + 215) (o + 214) (hf 213 _ rfl) Y true (b :: w) hy
      have s1 := run1_pop_cons prog (o + 214) 30 (o + 208) (o + 215) (o + 215) (hf 214 _ rfl) _ b w (Found.Pnp20.upd_same Y 30 _)
      have s := runs_seq _ _ _ _ _ _ _ _ _ h (runs_seq _ 1 1 _ _ _ _ _ _ s0 s1)
      have ag : forall i, upd (upd Y 30 (b :: w)) 30 w i = upd Y 30 w i :=
        agree _ _ [30] (And.intro rfl trivial) (fun i hi => by
          have m := memN_false i 30 _ hi
          unfold upd
          rw [m.1]
          rfl)
      cases b with
      | false => exact runs_pt prog _ o x _ _ _ s ag
      | true => exact runs_pt prog _ o x _ _ _ s ag
  exact jmp_after prog _ o x _ _ q (o + 167) (hf 215 _ rfl)

theorem len_jmp (l : Nat) : (encI (.jmp l)).length = l + 3 := by
  show (tr l ++ [false]).length + 1 + 1 = l + 3
  rw [len_app, tr_len]
  rfl

theorem bnd_j (P S C K R L N3 M : Nat) (hS : S <= 3 * C + 2 * P + 1) (hP : P <= C) (hM : M <= 2)
    (hN3 : N3 <= P + 3 * L + (L + 1) + 0 + 0 + 7) :
    7 * P + 2 + S + (4 * L + 8) + M + 1 + N3 + (3 * ((L + 3) + C) + 1) + 1 <= 16 * (C + ((L + 3) + K)) + 8 * R + 50 := by
  have b2 : S <= 3 * C + 2 * C + 1 := Nat.le_trans hS (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hP) _) 1)
  have b3 : N3 <= C + 3 * L + (L + 1) + 0 + 0 + 7 := by
    have e2 : P + 3 * L + (L + 1) + 0 + 0 + 7 = P + (3 * L + (L + 1) + 7) := by lib_nat
    have e3 : C + 3 * L + (L + 1) + 0 + 0 + 7 = C + (3 * L + (L + 1) + 7) := by lib_nat
    rw [e2] at hN3
    rw [e3]
    exact Nat.le_trans hN3 (Nat.add_le_add_right hP _)
  have a1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hP) 2) b2) (4 * L + 8)) hM) 1) b3)
    (3 * ((L + 3) + C) + 1)) 1
  refine Nat.le_trans a1 ?_
  have e1 : 16 * (C + ((L + 3) + K)) + 8 * R + 50 =
      (7 * C + 2 + (3 * C + 2 * C + 1) + (4 * L + 8) + 2 + 1 + (C + 3 * L + (L + 1) + 0 + 0 + 7) + (3 * ((L + 3) + C) + 1) + 1) +
      (5 * L + 16 * K + 8 * R + 65) := by lib_nat
  rw [e1]
  exact Nat.le_add_right _ _

theorem bnd_e (P S C R M : Nat) (hS : S <= 3 * C + 2 * P + 1) (hP : P <= C) (hM : M <= 2) :
    7 * P + 2 + S + 5 + M + (3 * (C + 2) + 1) + 1 <= 16 * (C + 2) + 8 * R + 50 := by
  have b2 : S <= 3 * C + 2 * C + 1 := Nat.le_trans hS (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hP) _) 1)
  have a1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hP) 2) b2) 5) hM) (3 * (C + 2) + 1)) 1
  refine Nat.le_trans a1 ?_
  have e1 : 16 * (C + 2) + 8 * R + 50 = (7 * C + 2 + (3 * C + 2 * C + 1) + 5 + 2 + (3 * (C + 2) + 1) + 1) + (C + 8 * R + 64) := by
    lib_nat
  rw [e1]
  exact Nat.le_add_right _ _


set_option maxRecDepth 8000 in
theorem round_jmp (prog : List Ins) (o xL xR : Nat) (hf : Frag prog o (rndP xL xR)) (p : List Ins) (pc r l : Nat)
    (hi : nthI p pc = some (.jmp l)) (e : Option Bool) (w s : List Bool) (x : Nat -> List Bool)
    (hI : Inv p pc (ent e ++ w) s r x) :
    Exists fun N => Exists fun y => N <= 16 * (encP p).length + 8 * r + 50 /\
      Res prog p (nextPc (nthI p pc) pc e) r w x N o xL xR y (stkStep r (nthI p pc) s e) := by
  cases Found.Pnp2352.enc_mid p pc _ hi with
  | intro p1 hp1 =>
  cases hp1 with
  | intro c hc =>
  have h20 : x 20 = cat p1 ++ (encI (.jmp l) ++ c) := hI.h20.trans hc.2
  have h27 : x 27 = tr p1.length := by rw [hI.h27, hc.1]
  have s1 := fetch_pre prog o (frag_pre prog o _ _ hf) p1 _ x h27 hI.h28 hI.h29 h20
  have hfr : Frag prog (o + 52) B1 := frag_mid prog o preP B1 _ hf
  cases read_jmp prog (o + 52) 55 83 161 148 156 hfr l c
    (upd (upd (upd (upd (upd x 20 (encI (.jmp l) ++ c)) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 []) rfl with
  | intro y1 hy1 =>
  have s2 := runs_seq _ _ _ _ _ _ _ _ _ s1 hy1.1
  have st1 : forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false -> Nat.beq i 23 = false ->
      y1 i = upd (upd (upd (upd (upd x 20 (encI (.jmp l) ++ c)) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 [] i :=
    hy1.2.2.2.2
  have g : forall j, Nat.beq j 20 = false -> Nat.beq j 21 = false -> Nat.beq j 23 = false -> Nat.beq j 27 = false ->
      Nat.beq j 28 = false -> Nat.beq j 29 = false -> Nat.beq j 30 = false -> upd y1 30 w j = x j := by
    intro j a20 a21 a23 a27 a28 a29 a30
    rw [Found.Pnp20.upd_other y1 30 j w a30, st1 j a20 a21 a23]
    unfold upd
    rw [a20, a21, a27, a28, a29]
    rfl
  have y30 : y1 30 = ent e ++ w := (st1 30 rfl rfl rfl).trans hI.h30
  have s3 := jent prog o xL xR hf _ x y1 s2 e w y30
  have hF : upd y1 30 w (fld none) = false :: tr l := by
    show y1 23 = false :: tr l
    rw [hy1.2.2.2.1]
    show revApp (unC l) (x 23) = _
    rw [hI.h23]
    exact rev_unC l
  cases setU prog o xL xR hf none l (upd y1 30 w) hF with
  | intro N3 hN3 =>
  cases hN3 with
  | intro Y3 hY3 =>
  have s4 := runs_seq _ _ _ _ _ _ _ _ _ s3 hY3.2.1
  have hfm : Frag prog (o + 202) B8 :=
    frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ (B4.map (shift 167) ++
      (B5.map (shift 178) ++ (B6.map (shift 189) ++ B7.map (shift 200)))))))) B8 _ hf
  have hfj : Frag prog (o + 207) (B9 xL xR) :=
    frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ (B4.map (shift 167) ++
      (B5.map (shift 178) ++ (B6.map (shift 189) ++ (B7.map (shift 200) ++ B8.map (shift 202))))))))) (B9 xL xR) jT hf
  have s5 := mvall_after prog _ o x _ _ s4 21 20 hfm rfl
  have s6 := jmp_after prog _ o x _ _ s5 (o + 207 + xL) (hfj 0 _ rfl)
  have kY := hY3.2.2.2.2.2.2
  have q21 : Y3 21 = revApp (encI (.jmp l)) (revApp (cat p1) []) := by
    rw [kY 21 rfl rfl rfl rfl]
    show y1 21 = _
    rw [hy1.2.2.1]
    show revApp (encI (.jmp l)) (revApp (cat p1) (x 21)) = _
    rw [hI.h21]
  have q20 : Y3 20 = c := (kY 20 rfl rfl rfl rfl).trans hy1.2.1
  have n3 : N3 <= p1.length + 3 * l + (l + 1) + 0 + 0 + 7 := by
    have q := hY3.1
    have z27 : (upd y1 30 w 27).length = p1.length := by
      show (y1 27).length = _
      rw [st1 27 rfl rfl rfl]
      exact tr_len p1.length
    have z23 : (upd y1 30 w 23).length = l + 1 := by
      have t := congrArg List.length hF
      exact t.trans (congrArg Nat.succ (tr_len l))
    have z24 : (upd y1 30 w 24).length = 0 := by rw [g 24 rfl rfl rfl rfl rfl rfl rfl, hI.h24]; rfl
    have z25 : (upd y1 30 w 25).length = 0 := by rw [g 25 rfl rfl rfl rfl rfl rfl rfl, hI.h25]; rfl
    rw [z27, z23, z24, z25] at q
    exact q
  rw [hi]
  refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s6 (And.intro ?_ ?_))))
  · rw [q21, len_rev, len_rev]
    show 7 * p1.length + 2 + skN p1 + (4 * l + 8) + entS e + 1 + N3 +
      (3 * ((encI (.jmp l)).length + ((cat p1).length + 0)) + 1) + 1 <= _
    rw [hc.2, len_app, len_app, len_jmp, Nat.add_zero]
    exact bnd_j p1.length (skN p1) (cat p1).length c.length r l N3 (entS e) (skN_le p1) (len_cat p1) (entS_le e) n3
  · refine Found.Pnp2353.Inv.mk ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show revApp (Y3 21) (Y3 20) = encP p
      rw [q21, q20, rev_rev, rev_rev]
      exact hc.2.symm
    · exact (kY 22 rfl rfl rfl rfl).trans ((g 22 rfl rfl rfl rfl rfl rfl rfl).trans hI.h22)
    · exact hY3.2.2.2.1
    · exact hY3.2.2.2.2.1
    · exact hY3.2.2.2.2.2.1
    · exact (kY 26 rfl rfl rfl rfl).trans ((g 26 rfl rfl rfl rfl rfl rfl rfl).trans hI.h26)
    · exact hY3.2.2.1
    · show Y3 28 = []
      rw [kY 28 rfl rfl rfl rfl]
      show y1 28 = []
      rw [st1 28 rfl rfl rfl]
      rfl
    · show Y3 29 = []
      rw [kY 29 rfl rfl rfl rfl]
      show y1 29 = []
      rw [st1 29 rfl rfl rfl]
      rfl
    · exact (kY 30 rfl rfl rfl rfl).trans (Found.Pnp20.upd_same y1 30 w)
    · exact (kY 31 rfl rfl rfl rfl).trans ((g 31 rfl rfl rfl rfl rfl rfl rfl).trans hI.h31)
    · exact (kY 32 rfl rfl rfl rfl).trans ((g 32 rfl rfl rfl rfl rfl rfl rfl).trans hI.h32)
    · exact (kY 33 rfl rfl rfl rfl).trans ((g 33 rfl rfl rfl rfl rfl rfl rfl).trans hI.h33)
    · exact (kY 34 rfl rfl rfl rfl).trans ((g 34 rfl rfl rfl rfl rfl rfl rfl).trans hI.h34)
  · intro i hi'
    have a := out_of i hi'
    show upd (upd Y3 21 []) 20 (revApp (Y3 21) (Y3 20)) i = x i
    unfold upd
    rw [a.a20, a.a21]
    rw [kY i a.a23 a.a24 a.a25 a.a27]
    exact g i a.a20 a.a21 a.a23 a.a27 a.a28 a.a29 a.a30

set_option maxRecDepth 8000 in
theorem round_end (prog : List Ins) (o xL xR : Nat) (hf : Frag prog o (rndP xL xR)) (p : List Ins) (pc r : Nat)
    (hpc : pc = p.length) (e : Option Bool) (w s : List Bool) (x : Nat -> List Bool)
    (hI : Inv p pc (ent e ++ w) s r x) :
    Exists fun N => Exists fun y => N <= 16 * (encP p).length + 8 * r + 50 /\
      Res prog p (nextPc (nthI p pc) pc e) r w x N o xL xR y (stkStep r (nthI p pc) s e) := by
  have hn : nthI p pc = none := by rw [hpc]; exact nth_end p
  have h20 : x 20 = cat p ++ [true, true] := hI.h20.trans (enc_end p)
  have h27 : x 27 = tr p.length := by rw [hI.h27, hpc]
  have s1 := fetch_pre prog o (frag_pre prog o _ _ hf) p _ x h27 hI.h28 hI.h29 h20
  have hfr : Frag prog (o + 52) B1 := frag_mid prog o preP B1 _ hf
  cases read_end prog (o + 52) 55 83 161 148 156 hfr []
    (upd (upd (upd (upd (upd x 20 [true, true]) 21 (revApp (cat p) (x 21))) 27 (tr p.length)) 28 []) 29 []) rfl with
  | intro y1 hy1 =>
  have s2 := runs_seq _ _ _ _ _ _ _ _ _ s1 hy1.1
  have st1 : forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false ->
      y1 i = upd (upd (upd (upd (upd x 20 [true, true]) 21 (revApp (cat p) (x 21))) 27 (tr p.length)) 28 []) 29 [] i :=
    hy1.2.2.2
  have hfe : Frag prog (o + 200) B7 :=
    frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ (B4.map (shift 167) ++
      (B5.map (shift 178) ++ B6.map (shift 189))))))) B7 _ hf
  have s3 := ent_after prog _ o x _ _ s2 2 2 2 8 hfe e w ((st1 30 rfl rfl).trans hI.h30)
  rw [entX_same] at s3
  have hfm : Frag prog (o + 202) B8 :=
    frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ (B4.map (shift 167) ++
      (B5.map (shift 178) ++ (B6.map (shift 189) ++ B7.map (shift 200)))))))) B8 _ hf
  have hfj : Frag prog (o + 207) (B9 xL xR) :=
    frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ (B4.map (shift 167) ++
      (B5.map (shift 178) ++ (B6.map (shift 189) ++ (B7.map (shift 200) ++ B8.map (shift 202))))))))) (B9 xL xR) jT hf
  have s4 := mvall_after prog _ o x _ _ s3 21 20 hfm rfl
  have s5 := jmp_after prog _ o x _ _ s4 (o + 207 + xL) (hfj 0 _ rfl)
  have q21 : upd y1 30 w 21 = true :: true :: revApp (cat p) [] := by
    show y1 21 = _
    rw [hy1.2.2.1]
    show true :: true :: revApp (cat p) (x 21) = _
    rw [hI.h21]
  have g : forall j, Nat.beq j 20 = false -> Nat.beq j 21 = false -> Nat.beq j 27 = false ->
      Nat.beq j 28 = false -> Nat.beq j 29 = false -> Nat.beq j 30 = false -> upd y1 30 w j = x j := by
    intro j a20 a21 a27 a28 a29 a30
    rw [Found.Pnp20.upd_other y1 30 j w a30, st1 j a20 a21]
    unfold upd
    rw [a20, a21, a27, a28, a29]
    rfl
  rw [hn]
  refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s5 (And.intro ?_ ?_))))
  · rw [q21]
    show 7 * p.length + 2 + skN p + 5 + entS e + (3 * ((revApp (cat p) []).length + 1 + 1) + 1) + 1 <= _
    rw [len_rev, enc_end p, len_app]
    show 7 * p.length + 2 + skN p + 5 + entS e + (3 * ((cat p).length + 0 + 1 + 1) + 1) + 1 <= 16 * ((cat p).length + 2) + 8 * r + 50
    rw [Nat.add_zero]
    exact bnd_e p.length (skN p) (cat p).length r (entS e) (skN_le p) (len_cat p) (entS_le e)
  · refine Found.Pnp2353.Inv.mk ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show revApp (upd y1 30 w 21) (upd y1 30 w 20) = encP p
      have e20 : upd y1 30 w 20 = [] := hy1.2.1
      rw [q21, e20]
      show revApp (revApp (cat p) []) [true, true] = encP p
      rw [rev_rev]
      exact (enc_end p).symm
    · exact (g 22 rfl rfl rfl rfl rfl rfl).trans hI.h22
    · exact (g 23 rfl rfl rfl rfl rfl rfl).trans hI.h23
    · exact (g 24 rfl rfl rfl rfl rfl rfl).trans hI.h24
    · exact (g 25 rfl rfl rfl rfl rfl rfl).trans hI.h25
    · exact (g 26 rfl rfl rfl rfl rfl rfl).trans hI.h26
    · show y1 27 = tr pc
      rw [st1 27 rfl rfl, hpc]
      rfl
    · show y1 28 = []
      rw [st1 28 rfl rfl]
      rfl
    · show y1 29 = []
      rw [st1 29 rfl rfl]
      rfl
    · exact Found.Pnp20.upd_same y1 30 w
    · exact (g 31 rfl rfl rfl rfl rfl rfl).trans hI.h31
    · exact (g 32 rfl rfl rfl rfl rfl rfl).trans hI.h32
    · exact (g 33 rfl rfl rfl rfl rfl rfl).trans hI.h33
    · exact (g 34 rfl rfl rfl rfl rfl rfl).trans hI.h34
  · intro i hi'
    have a := out_of i hi'
    show upd (upd (upd y1 30 w) 21 []) 20 (revApp (upd y1 30 w 21) (upd y1 30 w 20)) i = x i
    unfold upd
    rw [a.a20, a.a21]
    exact g i a.a20 a.a21 a.a27 a.a28 a.a29 a.a30

end Found.Pnp2355
#print axioms Found.Pnp2355.jent
#print axioms Found.Pnp2355.len_jmp
#print axioms Found.Pnp2355.bnd_j
#print axioms Found.Pnp2355.bnd_e
#print axioms Found.Pnp2355.round_jmp
#print axioms Found.Pnp2355.round_end
