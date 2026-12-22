/-
  T330 piece 2354. found/Pnp2354 -- one round of the replay verifier on a pop instruction (cell 3, step (S0')).

  setU: from the exit of POP-ACT for a record entry e the SETPC block of the field fld e (23, 24 or 25) puts the
  target into the counter 27 and empties the fields, reaching offset 202. round_pop: on a pop instruction at pc and
  a record entry e, when stkStep accepts the entry the round restores the invariant at nextPc with the rest of the
  record and the new stack, keeps every register outside 20--34 and reaches the next round at 207 + xL; when stkStep
  refuses the entry the round reaches the reject jump 207 + xR. Both within 16 |encP p| + 8 r + 50 steps.
    * fld, setU, Res, len_pop, np_pop, tgt_le, rnd_bndP, rnd_bndN, round_pop.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2353
import lib.Semi

namespace Found.Pnp2354

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len)
open Found.Pnp238 (unC encI encP)
open Found.Pnp650 (len_app)
open Found.Pnp2300 (nextPc stkStep)
open Found.Pnp2338 (ent)
open Found.Pnp2342 (cat skN skN_le frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2345 (readP read_pop jmp_after)
open Found.Pnp2346 (memN memN_false rt)
open Found.Pnp2347 (preP fetch_pre frag_pre runs_N mvall_after)
open Found.Pnp2349 (entX)
open Found.Pnp2350 (popA popRes popX pop_act)
open Found.Pnp2351 (setP set_run23 set_run24 set_run25)
open Found.Pnp2352 (pop_spec enc_mid rev_rev)
open Found.Pnp2353 (B1 B2 B3 B4 B5 B6 B7 B8 B9 rndP Inv regs Keep rev_unC len_rev len_cat Out out_of)

def fld (e : Option Bool) : Nat := entX 23 24 25 e

set_option maxRecDepth 8000 in
theorem setU (prog : List Ins) (o xL xR : Nat) (hf : Frag prog o (rndP xL xR)) (e : Option Bool) (l : Nat)
    (y : Nat -> List Bool) (hF : y (fld e) = false :: tr l) :
    Exists fun N => Exists fun Y => N <= (y 27).length + 3 * l + (y 23).length + (y 24).length + (y 25).length + 7 /\
      Runs prog N (o + 135 + entX 32 43 54 e) y (o + 202) Y /\ Y 27 = tr l /\ Y 23 = [] /\ Y 24 = [] /\ Y 25 = [] /\
      (forall i, Nat.beq i 23 = false -> Nat.beq i 24 = false -> Nat.beq i 25 = false -> Nat.beq i 27 = false -> Y i = y i) := by
  cases e with
  | none =>
    have hb : Frag prog (o + 167) B4 :=
      frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ B3.map (shift 135)))) B4 _ hf
    have r := set_run23 prog (o + 167) 41 35 hb l y hF
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r (And.intro rfl (And.intro rfl (And.intro rfl
      (And.intro rfl ?_)))))))
    · have e1 : (y 27).length + 3 * l + (y 23).length + (y 24).length + (y 25).length + 7 =
          ((y 27).length + 3 * l + (y 24).length + (y 25).length + 7) + (y 23).length := by lib_nat
      rw [e1]
      exact Nat.le_add_right _ _
    · intro i a23 a24 a25 a27
      unfold upd
      rw [a23, a24, a25, a27]
      rfl
  | some b =>
    cases b with
    | false =>
      have hb : Frag prog (o + 178) B5 :=
        frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ B4.map (shift 167))))) B5 _ hf
      have r := set_run24 prog (o + 178) 30 24 hb l y hF
      refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r (And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro rfl ?_)))))))
      · have e1 : (y 27).length + 3 * l + (y 23).length + (y 24).length + (y 25).length + 7 =
            ((y 27).length + 3 * l + (y 23).length + (y 25).length + 7) + (y 24).length := by lib_nat
        rw [e1]
        exact Nat.le_add_right _ _
      · intro i a23 a24 a25 a27
        unfold upd
        rw [a23, a24, a25, a27]
        rfl
    | true =>
      have hb : Frag prog (o + 189) B6 :=
        frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ (B4.map (shift 167) ++
          B5.map (shift 178)))))) B6 _ hf
      have r := set_run25 prog (o + 189) 19 13 hb l y hF
      refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r (And.intro rfl (And.intro rfl (And.intro rfl
        (And.intro rfl ?_)))))))
      · have e1 : (y 27).length + 3 * l + (y 23).length + (y 24).length + (y 25).length + 7 =
            ((y 27).length + 3 * l + (y 23).length + (y 24).length + 7) + (y 25).length := by lib_nat
        rw [e1]
        exact Nat.le_add_right _ _
      · intro i a23 a24 a25 a27
        unfold upd
        rw [a23, a24, a25, a27]
        rfl


/-- The outcome of a round: the next round with the invariant, or the reject jump. -/
def Res (prog p : List Ins) (npc r : Nat) (w : List Bool) (x : Nat -> List Bool) (N o xL xR : Nat)
    (y : Nat -> List Bool) : Option (List Bool) -> Prop
  | some s' => Runs prog N o x (o + 207 + xL) y /\ Inv p npc w s' r y /\ Keep x y
  | none => Runs prog N o x (o + 207 + xR) y

theorem len_pop (r0 e0 z0 w0 : Nat) : (encI (.pop r0 e0 z0 w0)).length = r0 + e0 + z0 + w0 + 6 := by
  show (unC r0 ++ (unC e0 ++ (unC z0 ++ unC w0))).length + 1 + 1 = _
  rw [len_app, len_app, len_app]
  show (tr r0 ++ [false]).length + ((tr e0 ++ [false]).length + ((tr z0 ++ [false]).length + (tr w0 ++ [false]).length)) + 1 + 1 = _
  rw [len_app, len_app, len_app, len_app, tr_len, tr_len, tr_len, tr_len]
  show r0 + 1 + (e0 + 1 + (z0 + 1 + (w0 + 1))) + 1 + 1 = _
  lib_nat

theorem np_pop (r0 e0 z0 w0 pc : Nat) : forall e : Option Bool, nextPc (some (.pop r0 e0 z0 w0)) pc e = entX e0 z0 w0 e
  | none => rfl
  | some false => rfl
  | some true => rfl

theorem tgt_le (e0 z0 w0 : Nat) : forall e : Option Bool, entX e0 z0 w0 e <= e0 + z0 + w0
  | none => Nat.le_trans (Nat.le_add_right e0 z0) (Nat.le_add_right _ w0)
  | some false => Nat.le_trans (Nat.le_add_left z0 e0) (Nat.le_add_right _ w0)
  | some true => Nat.le_add_left w0 _

theorem rnd_bndP (P S C K R0 E0 Z0 W0 R N2 N3 L : Nat) (hS : S <= 3 * C + 2 * P + 1) (hP : P <= C)
    (hN2 : N2 <= 3 * R0 + 8 * R + 14) (hN3 : N3 <= P + 3 * L + (E0 + 1) + (Z0 + 1) + (W0 + 1) + 7)
    (hL : L <= E0 + Z0 + W0) :
    7 * P + 2 + S + (4 * (R0 + E0 + Z0 + W0) + 17) + N2 + N3 + (3 * ((R0 + E0 + Z0 + W0 + 6) + C) + 1) + 1 <=
      16 * (C + ((R0 + E0 + Z0 + W0 + 6) + K)) + 8 * R + 50 := by
  have b2 : S <= 3 * C + 2 * C + 1 := Nat.le_trans hS (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hP) _) 1)
  have b3 : N3 <= C + 3 * (E0 + Z0 + W0) + (E0 + 1) + (Z0 + 1) + (W0 + 1) + 7 :=
    Nat.le_trans hN3 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add hP (Nat.mul_le_mul_left 3 hL)) _) _) _) 7)
  have a1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hP) 2) b2) (4 * (R0 + E0 + Z0 + W0) + 17)) hN2) b3)
    (3 * ((R0 + E0 + Z0 + W0 + 6) + C) + 1)) 1
  refine Nat.le_trans a1 ?_
  have e1 : 16 * (C + ((R0 + E0 + Z0 + W0 + 6) + K)) + 8 * R + 50 =
      (7 * C + 2 + (3 * C + 2 * C + 1) + (4 * (R0 + E0 + Z0 + W0) + 17) + (3 * R0 + 8 * R + 14) +
        (C + 3 * (E0 + Z0 + W0) + (E0 + 1) + (Z0 + 1) + (W0 + 1) + 7) + (3 * ((R0 + E0 + Z0 + W0 + 6) + C) + 1) + 1) +
      (6 * R0 + 5 * E0 + 5 * Z0 + 5 * W0 + 16 * K + 82) := by lib_nat
  rw [e1]
  exact Nat.le_add_right _ _

theorem rnd_bndN (A N2 E C B : Nat) (h : A + N2 + 0 + (3 * (E + C) + 1) + 1 <= B) : A + N2 + 1 <= B := by
  refine Nat.le_trans ?_ h
  have e1 : A + N2 + 0 + (3 * (E + C) + 1) + 1 = (A + N2 + 1) + (3 * (E + C) + 1) := by lib_nat
  rw [e1]
  exact Nat.le_add_right _ _

set_option maxRecDepth 8000 in
theorem round_pop (prog : List Ins) (o xL xR : Nat) (hf : Frag prog o (rndP xL xR)) (p : List Ins) (pc r r0 e0 z0 w0 : Nat)
    (hi : nthI p pc = some (.pop r0 e0 z0 w0)) (e : Option Bool) (w s : List Bool) (x : Nat -> List Bool)
    (hI : Inv p pc (ent e ++ w) s r x) :
    Exists fun N => Exists fun y => N <= 16 * (encP p).length + 8 * r + 50 /\
      Res prog p (nextPc (nthI p pc) pc e) r w x N o xL xR y (stkStep r (nthI p pc) s e) := by
  cases enc_mid p pc _ hi with
  | intro p1 hp1 =>
  cases hp1 with
  | intro c hc =>
  have h20 : x 20 = cat p1 ++ (encI (.pop r0 e0 z0 w0) ++ c) := hI.h20.trans hc.2
  have h27 : x 27 = tr p1.length := by rw [hI.h27, hc.1]
  have s1 := fetch_pre prog o (frag_pre prog o _ _ hf) p1 _ x h27 hI.h28 hI.h29 h20
  have hfr : Frag prog (o + 52) B1 := frag_mid prog o preP B1 _ hf
  cases read_pop prog (o + 52) 55 83 161 148 156 hfr r0 e0 z0 w0 c
    (upd (upd (upd (upd (upd x 20 (encI (.pop r0 e0 z0 w0) ++ c)) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 []) rfl with
  | intro y1 hy1 =>
  have s2 := runs_seq _ _ _ _ _ _ _ _ _ s1 hy1.1
  have hfq : Frag prog (o + 135) B3 := frag_mid prog o (preP ++ (B1.map (shift 52) ++ B2.map (shift 107))) B3 _ hf
  have st1 : forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 23 = false ->
      Nat.beq i 24 = false -> Nat.beq i 25 = false ->
      y1 i = upd (upd (upd (upd (upd x 20 (encI (.pop r0 e0 z0 w0) ++ c)) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 [] i :=
    hy1.2.2.2.2.2.2.2
  have kk : forall i, Nat.beq i 20 = false -> Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 23 = false ->
      Nat.beq i 24 = false -> Nat.beq i 25 = false -> Nat.beq i 27 = false -> Nat.beq i 28 = false -> Nat.beq i 29 = false ->
      y1 i = x i := by
    intro i a20 a21 a22 a23 a24 a25 a27 a28 a29
    rw [st1 i a20 a21 a22 a23 a24 a25]
    unfold upd
    rw [a20, a21, a27, a28, a29]
    rfl
  have k22 : y1 22 = false :: tr r0 := by
    rw [hy1.2.2.2.1]
    show revApp (unC r0) (x 22) = _
    rw [hI.h22]
    exact rev_unC r0
  cases pop_act prog (o + 135) 32 43 54 73 55 hfq r0 r s e w y1 k22
    ((kk 32 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans hI.h32) ((kk 33 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans hI.h33)
    ((kk 34 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans hI.h34) ((kk 31 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans hI.h31)
    ((kk 30 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans hI.h30) with
  | intro N2 hN2 =>
  cases hN2 with
  | intro y2 hy2 =>
  have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2 hy2.2.1
  have kp2 := hy2.2.2.2.2.2.2.2.2
  have hfj : Frag prog (o + 207) (B9 xL xR) :=
    frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ (B4.map (shift 167) ++
      (B5.map (shift 178) ++ (B6.map (shift 189) ++ (B7.map (shift 200) ++ B8.map (shift 202))))))))) (B9 xL xR) Found.Pnp2353.jT hf
  have hE := len_pop r0 e0 z0 w0
  have bigB : 7 * p1.length + 2 + skN p1 + (4 * (r0 + e0 + z0 + w0) + 17) + N2 + 0 +
      (3 * ((encI (.pop r0 e0 z0 w0)).length + ((cat p1).length + 0)) + 1) + 1 <= 16 * (encP p).length + 8 * r + 50 := by
    rw [hc.2, len_app, len_app, hE, Nat.add_zero]
    exact rnd_bndP p1.length (skN p1) (cat p1).length c.length r0 e0 z0 w0 r N2 0 0 (skN_le p1) (len_cat p1) hy2.1
      (Nat.zero_le _) (Nat.zero_le _)
  rw [hi, pop_spec]
  cases hq : popRes (Nat.beq r0 r) e s with
  | none =>
    have px : popX 32 43 54 73 (Nat.beq r0 r) e s = 73 := by
      unfold popX
      rw [hq]
    rw [px] at s3
    have s4 := jmp_after prog _ o x _ _ s3 (o + 207 + xR) (hfj 1 _ rfl)
    exact Exists.intro _ (Exists.intro _ (And.intro (rnd_bndN _ N2 _ _ _ bigB) s4))
  | some s' =>
    have px : popX 32 43 54 73 (Nat.beq r0 r) e s = entX 32 43 54 e := by
      unfold popX
      rw [hq]
    rw [px] at s3
    have g2 : forall j, Nat.beq j 22 = false -> Nat.beq j 30 = false -> Nat.beq j 31 = false -> Nat.beq j 32 = false ->
        Nat.beq j 33 = false -> Nat.beq j 34 = false -> Nat.beq j 20 = false -> Nat.beq j 21 = false ->
        Nat.beq j 23 = false -> Nat.beq j 24 = false -> Nat.beq j 25 = false ->
        y2 j = upd (upd (upd (upd (upd x 20 (encI (.pop r0 e0 z0 w0) ++ c)) 21 (revApp (cat p1) (x 21))) 27 (tr p1.length)) 28 []) 29 [] j := by
      intro j a22 a30 a31 a32 a33 a34 a20 a21 a23 a24 a25
      rw [kp2 j a22 a30 a31 a32 a33 a34]
      exact st1 j a20 a21 a22 a23 a24 a25
    have f23 : y2 23 = false :: tr e0 := by
      rw [kp2 23 rfl rfl rfl rfl rfl rfl, hy1.2.2.2.2.1]
      show revApp (unC e0) (x 23) = _
      rw [hI.h23]
      exact rev_unC e0
    have f24 : y2 24 = false :: tr z0 := by
      rw [kp2 24 rfl rfl rfl rfl rfl rfl, hy1.2.2.2.2.2.1]
      show revApp (unC z0) (x 24) = _
      rw [hI.h24]
      exact rev_unC z0
    have f25 : y2 25 = false :: tr w0 := by
      rw [kp2 25 rfl rfl rfl rfl rfl rfl, hy1.2.2.2.2.2.2.1]
      show revApp (unC w0) (x 25) = _
      rw [hI.h25]
      exact rev_unC w0
    have hF : y2 (fld e) = false :: tr (entX e0 z0 w0 e) := by
      cases e with
      | none => exact f23
      | some b =>
        cases b with
        | false => exact f24
        | true => exact f25
    cases setU prog o xL xR hf e _ y2 hF with
    | intro N3 hN3 =>
    cases hN3 with
    | intro Y3 hY3 =>
    have s4 := runs_seq _ _ _ _ _ _ _ _ _ s3 hY3.2.1
    have hfm : Frag prog (o + 202) B8 :=
      frag_mid prog o (preP ++ (B1.map (shift 52) ++ (B2.map (shift 107) ++ (B3.map (shift 135) ++ (B4.map (shift 167) ++
        (B5.map (shift 178) ++ (B6.map (shift 189) ++ B7.map (shift 200)))))))) B8 _ hf
    have s5 := mvall_after prog _ o x _ _ s4 21 20 hfm rfl
    have s6 := jmp_after prog _ o x _ _ s5 (o + 207 + xL) (hfj 0 _ rfl)
    have kY := hY3.2.2.2.2.2.2
    have q21 : Y3 21 = revApp (encI (.pop r0 e0 z0 w0)) (revApp (cat p1) []) := by
      rw [kY 21 rfl rfl rfl rfl, kp2 21 rfl rfl rfl rfl rfl rfl, hy1.2.2.1]
      show revApp (encI (.pop r0 e0 z0 w0)) (revApp (cat p1) (x 21)) = _
      rw [hI.h21]
    have q20 : Y3 20 = c := (kY 20 rfl rfl rfl rfl).trans ((kp2 20 rfl rfl rfl rfl rfl rfl).trans hy1.2.1)
    have n27 : (y2 27).length = p1.length := by
      rw [g2 27 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
      exact tr_len p1.length
    have n3 : N3 <= p1.length + 3 * entX e0 z0 w0 e + (e0 + 1) + (z0 + 1) + (w0 + 1) + 7 := by
      have q := hY3.1
      rw [n27, f23, f24, f25] at q
      have q2 : N3 <= p1.length + 3 * entX e0 z0 w0 e + ((tr e0).length + 1) + ((tr z0).length + 1) + ((tr w0).length + 1) + 7 := q
      rw [tr_len, tr_len, tr_len] at q2
      exact q2
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s6 (And.intro ?_ ?_))))
    · rw [q21, len_rev, len_rev]
      show 7 * p1.length + 2 + skN p1 + (4 * (r0 + e0 + z0 + w0) + 17) + N2 + N3 +
        (3 * ((encI (.pop r0 e0 z0 w0)).length + ((cat p1).length + 0)) + 1) + 1 <= _
      rw [hc.2, len_app, len_app, hE, Nat.add_zero]
      exact rnd_bndP p1.length (skN p1) (cat p1).length c.length r0 e0 z0 w0 r N2 N3 _ (skN_le p1) (len_cat p1) hy2.1
        n3 (tgt_le e0 z0 w0 e)
    · refine Found.Pnp2353.Inv.mk ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · show revApp (Y3 21) (Y3 20) = encP p
        rw [q21, q20, rev_rev, rev_rev]
        exact hc.2.symm
      · exact (kY 22 rfl rfl rfl rfl).trans hy2.2.2.2.2.1
      · exact hY3.2.2.2.1
      · exact hY3.2.2.2.2.1
      · exact hY3.2.2.2.2.2.1
      · show Y3 26 = []
        rw [kY 26 rfl rfl rfl rfl, g2 26 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
        exact hI.h26
      · show Y3 27 = tr (nextPc (some (.pop r0 e0 z0 w0)) pc e)
        rw [np_pop]
        exact hY3.2.2.1
      · show Y3 28 = []
        rw [kY 28 rfl rfl rfl rfl, g2 28 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
        rfl
      · show Y3 29 = []
        rw [kY 29 rfl rfl rfl rfl, g2 29 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
        rfl
      · exact (kY 30 rfl rfl rfl rfl).trans hy2.2.2.2.1
      · exact (kY 31 rfl rfl rfl rfl).trans (hy2.2.2.1 s' hq)
      · exact (kY 32 rfl rfl rfl rfl).trans hy2.2.2.2.2.2.2.2.1
      · exact (kY 33 rfl rfl rfl rfl).trans hy2.2.2.2.2.2.1
      · exact (kY 34 rfl rfl rfl rfl).trans hy2.2.2.2.2.2.2.1
    · intro i hi'
      have a := out_of i hi'
      show upd (upd Y3 21 []) 20 (revApp (Y3 21) (Y3 20)) i = x i
      unfold upd
      rw [a.a20, a.a21]
      rw [kY i a.a23 a.a24 a.a25 a.a27, kp2 i a.a22 a.a30 a.a31 a.a32 a.a33 a.a34]
      exact kk i a.a20 a.a21 a.a22 a.a23 a.a24 a.a25 a.a27 a.a28 a.a29

end Found.Pnp2354
#print axioms Found.Pnp2354.fld
#print axioms Found.Pnp2354.setU
#print axioms Found.Pnp2354.Res
#print axioms Found.Pnp2354.len_pop
#print axioms Found.Pnp2354.np_pop
#print axioms Found.Pnp2354.tgt_le
#print axioms Found.Pnp2354.rnd_bndP
#print axioms Found.Pnp2354.rnd_bndN
#print axioms Found.Pnp2354.round_pop
