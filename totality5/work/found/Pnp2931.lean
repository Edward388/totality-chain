/-
  T330 piece 2931. found/Pnp2931 -- cell 3, step C2e-7b: the scan and the table step with a decider that needs
  its working registers.
  The decider Fp of Pnp2930 needs its constants and empty working registers, all at numbers 17 and above. Agr e x says
  that x agrees with a base assignment e from register 17 on; the scan (Pnp2913) and the zeta program (Pnp2908) never
  touch those registers, so Agr is kept. HF asks of the decider only on such states and on words of w + 1 bits, with at
  most C steps. word_postC, scan_runC and dec_allC are word_post, scan_run (Pnp2913) and dec_all (Pnp2915) under HF.
    * Agr, HF, lt17, word_postC, scan_runC, dec_allC.
  CIC dependence: none.
-/
import found.Pnp2915
import found.Pnp2927
import lib.Semi
namespace Found.Pnp2931
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp nthI upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_push)
open Found.Pnp2883 (runsI_fragI len_revApp)
open Found.Pnp2869 (rep)
open Found.Pnp2873 (val)
open Found.Pnp2885 (catR)
open Found.Pnp2876 (endB)
open Found.Pnp2889 (tbl)
open Found.Pnp2891 (mapV wordVal)
open Found.Pnp2893 (pw2)
open Found.Pnp2897 (mks)
open Found.Pnp2899 (tblM)
open Found.Pnp2908 (zP)
open Found.Pnp2912 (zB zeta_allB)
open Found.Pnp2913 (sP tailI fF accT isNe read_tree pushIf word_pre)
open Found.Pnp2914 (WdB)
open Found.Pnp2915 (fP fZ fS' len_ws)
open Found.Pnp2927 (beq_gt)
open LibAccZetaTree (zeta insL)

/-- x agrees with the base e from register 17 on. -/
def Agr (e x : Nat -> List Bool) : Prop := forall i, 17 <= i -> x i = e i

/-- the decider computes F on words of w + 1 bits from states that agree with e, in at most C steps. -/
def HF (Fp : List Ins) (F : Nat -> Bool) (w C : Nat) (e : Nat -> List Bool) : Prop :=
  forall (s : List Bool) (x : Nat -> List Bool), s.length = w + 1 -> Agr e x -> x 14 = s -> x 16 = [] ->
    Exists fun n : Nat => Exists fun y : Nat -> List Bool => n <= C /\ RunsI Fp n 0 x Fp.length y /\ y 14 = [] /\
      y 16 = [F (val s)] /\ (forall i, Nat.beq i 14 = false -> Nat.beq i 16 = false -> y i = x i)

theorem lt17 (i k : Nat) (hk : Nat.ble (k + 1) 17 = true) (hi : 17 <= i) : Nat.beq i k = false :=
  beq_gt i k (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hk) hi)

/-- **The decider and the answer bit, under HF.** -/
theorem word_postC (F : Nat -> Bool) (Fp : List Ins) (w C : Nat) (e : Nat -> List Bool) (hF : HF Fp F w C e)
    (s : List Bool) (hs : s.length = w + 1) (x : Nat -> List Bool) (hA : Agr e x) (h14 : x 14 = s) (h16 : x 16 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool => n <= C + 1 + 2 /\ RunsI (sP Fp) n 12 x 0 y /\
      y 14 = [] /\ y 16 = [] /\ y 15 = pushIf (F (val s)) (x 15) /\
      (forall i, Nat.beq i 14 = false -> Nat.beq i 15 = false -> Nat.beq i 16 = false -> y i = x i) := by
  have ⟨n1, y1, hn, r1, a14, a16, ao⟩ := hF s x hs hA h14 h16
  have q1 : RunsI (sP Fp) n1 12 x (12 + Fp.length) y1 := runsI_fragI (sP Fp) 12 Fp (fF Fp) _ 0 _ x y1 r1
  have t0 : nthI (sP Fp) (12 + Fp.length) = some (.pop 16 0 0 (12 + (Fp.length + 1))) := (tailI Fp 0).trans rfl
  have t1 : nthI (sP Fp) (12 + (Fp.length + 1)) = some (.push 15 true) := (tailI Fp 1).trans rfl
  have t2 : nthI (sP Fp) (12 + (Fp.length + 1) + 1) = some (.jmp 0) := (tailI Fp 2).trans rfl
  have o1 : forall i, Nat.beq i 16 = false -> upd y1 16 [] i = y1 i := fun i hi => upd_other y1 16 i [] hi
  cases hb : F (val s) with
  | false =>
    rw [hb] at a16
    have s2 := run1I_pop0 (sP Fp) (12 + Fp.length) 16 0 0 (12 + (Fp.length + 1)) t0 y1 [] a16
    exact ⟨_, _, Nat.le_trans (Nat.add_le_add_right hn 1) (Nat.le_add_right _ 2), runsI_seq _ _ 1 12 _ 0 x y1 _ q1 s2,
      (o1 14 rfl).trans a14, upd_same y1 16 [], (o1 15 rfl).trans (ao 15 rfl rfl),
      fun i i14 _ i16 => (o1 i i16).trans (ao i i14 i16)⟩
  | true =>
    rw [hb] at a16
    have s2 := run1I_pop1 (sP Fp) (12 + Fp.length) 16 0 0 (12 + (Fp.length + 1)) t0 y1 [] a16
    let y2 := upd y1 16 []
    have s3 := run1I_push (sP Fp) (12 + (Fp.length + 1)) 15 true t1 y2
    let y3 := upd y2 15 (true :: y2 15)
    have s4 := run1I_jmp (sP Fp) (12 + (Fp.length + 1) + 1) 0 t2 y3
    have o3 : forall i, Nat.beq i 15 = false -> Nat.beq i 16 = false -> y3 i = y1 i := fun i i15 i16 => by
      show upd y2 15 _ i = _
      rw [upd_other _ 15 i _ i15]; exact o1 i i16
    have qq : RunsI (sP Fp) (n1 + 1 + 1 + 1) 12 x 0 y3 := runsI_seq _ (n1 + 1 + 1) 1 12 _ 0 x y3 y3
      (runsI_seq _ (n1 + 1) 1 12 _ _ x y2 y3 (runsI_seq _ n1 1 12 _ _ x y1 y2 q1 s2) s3) s4
    refine ⟨_, y3, Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hn 1) 1) 1, qq,
      (o3 14 rfl rfl).trans a14, ?_, ?_, fun i i14 i15 i16 => (o3 i i15 i16).trans (ao i i14 i16)⟩
    · show upd y2 15 _ 16 = []
      rw [upd_other _ 15 16 _ rfl]; exact upd_same y1 16 []
    · show upd y2 15 _ 15 = _
      rw [upd_same]
      show true :: upd y1 16 [] 15 = _
      rw [o1 15 rfl, ao 15 rfl rfl]
      rfl

/-- **The scan under HF: at most 4 (w + 1) + C + 8 steps per word.** -/
theorem scan_runC (F : Nat -> Bool) (Fp : List Ins) (w C : Nat) (e : Nat -> List Bool) (hF : HF Fp F w C e) :
    forall (ws : List (List Bool)) (rest t : List Bool) (x : Nat -> List Bool), WdB w ws -> Agr e x ->
    x 9 = catR ws (endB ++ rest) -> x 14 = [] -> x 16 = [] -> x 15 = t ->
    Exists fun n : Nat => Exists fun y : Nat -> List Bool => n <= ws.length * (4 * (w + 1) + C + 8) + 2 /\
      RunsI (sP Fp) n 0 x (12 + (Fp.length + 3)) y /\ y 9 = rest /\ y 15 = accT F ws t /\ y 14 = [] /\ y 16 = [] /\
      (forall i, Nat.beq i 9 = false -> Nat.beq i 14 = false -> Nat.beq i 15 = false -> Nat.beq i 16 = false -> y i = x i)
  | [], rest, t, x, _, _, h9, h14, h16, h15 => by
    have s1 := run1I_pop0 (sP Fp) 0 9 (12 + (Fp.length + 3)) 1 3 rfl x (true :: rest) h9
    have s2 := run1I_pop1 (sP Fp) 1 9 (12 + (Fp.length + 3)) 2 (12 + (Fp.length + 3)) rfl _ rest
      (upd_same x 9 (true :: rest))
    have o : forall i, Nat.beq i 9 = false -> upd (upd x 9 (true :: rest)) 9 rest i = x i := fun i hi => by
      rw [upd_other _ 9 i _ hi]; exact upd_other x 9 i _ hi
    exact ⟨_, _, Nat.le_add_left 2 _, runsI_seq _ 1 1 0 1 _ x _ _ s1 s2, upd_same _ 9 rest, (o 15 rfl).trans h15,
      (o 14 rfl).trans h14, (o 16 rfl).trans h16, fun i i9 _ _ _ => o i i9⟩
  | [] :: _, _, _, _, hw, _, _, _, _, _ => Nat.noConfusion hw.1
  | (b :: l) :: ws, rest, t, x, hw, hA, h9, h14, h16, h15 => by
    have hl : (b :: l).length = w + 1 := hw.1
    have ⟨x4, q1, a9, a14, ao⟩ := word_pre Fp (b :: l) (catR ws (endB ++ rest)) x h9 h14
    have hA4 : Agr e x4 := fun i hi => (ao i (lt17 i 9 rfl hi) (lt17 i 14 rfl hi)).trans (hA i hi)
    have hr : (revApp (b :: l) []).length = w + 1 := by rw [len_revApp]; exact hl
    have ⟨n2, y5, hn2, q2, b14, b16, b15, bo⟩ :=
      word_postC F Fp w C e hF (revApp (b :: l) []) hr x4 hA4 a14 ((ao 16 rfl rfl).trans h16)
    have hA5 : Agr e y5 := fun i hi =>
      (bo i (lt17 i 14 rfl hi) (lt17 i 15 rfl hi) (lt17 i 16 rfl hi)).trans (hA4 i hi)
    have e15 : y5 15 = pushIf (F (wordVal (b :: l))) t := by
      rw [b15, ao 15 rfl rfl, h15]
      rfl
    have ⟨n3, y, hn3, q3, c9, c15, c14, c16, co⟩ := scan_runC F Fp w C e hF ws rest (pushIf (F (wordVal (b :: l))) t)
      y5 hw.2 hA5 ((bo 9 rfl rfl rfl).trans a9) b14 b16 e15
    refine ⟨_, y, ?_, runsI_seq _ _ _ 0 0 _ x y5 y (runsI_seq _ _ _ 0 12 0 x x4 y5 q1 q2) q3, c9, c15, c14, c16,
      fun i i9 i14 i15 i16 => ?_⟩
    · show 1 + 1 + 1 + (4 * (b :: l).length + 2) + n2 + n3 <= (ws.length + 1) * (4 * (w + 1) + C + 8) + 2
      rw [hl]
      have s : 1 + 1 + 1 + (4 * (w + 1) + 2) + n2 + n3 <=
          1 + 1 + 1 + (4 * (w + 1) + 2) + (C + 1 + 2) + (ws.length * (4 * (w + 1) + C + 8) + 2) :=
        Nat.add_le_add (Nat.add_le_add_left hn2 _) hn3
      refine Nat.le_trans s (Nat.le_of_eq ?_)
      generalize ws.length = n
      lib_nat
    · rw [co i i9 i14 i15 i16, bo i i14 i15 i16, ao i i9 i14]

/-- **Williams' table step as one register program, with a decider under HF.** -/
theorem dec_allC (w k C : Nat) (L : List (List Nat)) (F : Nat -> Bool) (Fp : List Ins) (e : Nat -> List Bool)
    (hF : HF Fp F w C e) (c c2 : List Bool) (x : Nat -> List Bool) (hA : Agr e x)
    (hc : c.length = k) (hc2 : c2.length = k) (hB : L.length * pw2 k < 2 ^ (w + 1))
    (h9 : x 9 = tblM [mks 0 k L] []) (h11 : x 11 = c) (h12 : x 12 = c2) (h13 : x 13 = rep (w + 1) true)
    (h0 : x 0 = []) (h1 : x 1 = []) (h2 : x 2 = []) (h3 : x 3 = []) (h4 : x 4 = []) (h5 : x 5 = [])
    (h6 : x 6 = []) (h7 : x 7 = []) (h8 : x 8 = []) (h10 : x 10 = []) (h14 : x 14 = []) (h15 : x 15 = [])
    (h16 : x 16 = []) :
    Exists fun n : Nat => Exists fun y : Nat -> List Bool =>
      n <= zB w k L.length + (pw2 k * (4 * (w + 1) + C + 8) + 2) /\
      RunsI (fP Fp) n 0 x (374 + (12 + (Fp.length + 3))) y /\
      isNe (y 15) = LibAccSatTable.anyF F (zeta (insL L k)) := by
  have ⟨n1, y1, ws, hn1, r1, a9, av, aw, ao⟩ :=
    zeta_allB w k L c c2 x hc hc2 hB h9 h11 h12 h13 h0 h1 h2 h3 h4 h5 h6 h7 h8 h10
  have q1 : RunsI (fP Fp) n1 0 x 374 y1 := runsI_fragI (fP Fp) 0 zP (fZ Fp) n1 0 374 x y1 r1
  have hA1 : Agr e y1 := fun i hi =>
    (ao i (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true (rfl : Nat.ble 14 17 = true)) hi)).trans (hA i hi)
  have ⟨n2, y, hn2, r2, _, b15, _, _, _⟩ := scan_runC F Fp w C e hF ws (tbl [] []) [] y1 aw hA1 a9
    ((ao 14 (Nat.le_refl 14)).trans h14) ((ao 16 (Nat.le_trans (Nat.le_succ 14) (Nat.le_succ 15))).trans h16)
    ((ao 15 (Nat.le_succ 14)).trans h15)
  have q2 : RunsI (fP Fp) n2 374 y1 (374 + (12 + (Fp.length + 3))) y :=
    runsI_fragI (fP Fp) 374 (sP Fp) (fS' Fp) _ 0 _ y1 y r2
  refine ⟨n1 + n2, y, ?_, runsI_seq _ _ _ 0 374 _ x y1 y q1 q2, ?_⟩
  · rw [len_ws k L ws av] at hn2
    exact Nat.add_le_add hn1 hn2
  · rw [b15]
    exact read_tree F ws _ av

end Found.Pnp2931

#print axioms Found.Pnp2931.lt17
#print axioms Found.Pnp2931.word_postC
#print axioms Found.Pnp2931.scan_runC
#print axioms Found.Pnp2931.dec_allC
