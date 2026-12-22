/-
  T330 piece 2393. found/Pnp2393 -- the first stage of the universal verifier (cell 3, step (S0')).

  The verifier input in register 13 is s = enc z w'. preP (45 instructions) copies s (13 is kept), splits the copy into
  z (register 73) and w' (register 70) with UNENC (Pnp2376), counts |z| into the clock base 61 = 1^|z| (cntL), and
  sets 62 = 1^1. pre_run: started with 13 = s and registers 61, 62, 70-76 empty, it reaches o + 45 with
  13 = s, 70 = (splitE s).2, 73 = (splitE s).1, 61 = 1^|z|, 62 = 1^1 and 71, 72, 74, 75, 76 empty, within
  12|s| + 13|z| + 11 steps.
    * cntL, cnt_run, preP, pre_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2392
import lib.Semi

namespace Found.Pnp2393

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp71 (unencP)
open Found.Pnp78 (copyP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2352 (rev_rev)
open Found.Pnp2360 (app_nil2)
open Found.Pnp2376 (splitE unenc_gen)
open Found.Pnp2377 (mv_step push_step split_len1)
open Found.Pnp2389 (len_rev zadd)
open Found.Pnp2390 (copy_step)

def cntL : List Ins := [.pop 75 3 1 1, .push 61 true, .jmp 0]

theorem cnt_run (prog : List Ins) (o : Nat) (hf : Frag prog o cntL) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (l : List Bool) (a N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y -> y 75 = l -> y 61 = tr a ->
    Exists fun M => Exists fun z => M <= N + 3 * l.length + 1 /\ Runs prog M o0 x0 (o + 3) z /\ z 75 = [] /\
      z 61 = tr (a + l.length) /\ (forall j, Nat.beq j 75 = false -> Nat.beq j 61 = false -> z j = y j)
  | [], a, N, y, h, y75, y61 =>
    Exists.intro (N + 1) (Exists.intro y (And.intro (Nat.le_refl _) (And.intro
      (runs_seq _ _ _ _ _ _ _ _ _ h (Found.Pnp70.run1_pop_nil prog o 75 (o + 3) (o + 1) (o + 1) (hf 0 _ rfl) y y75))
      (And.intro y75 (And.intro y61 (fun _ _ _ => rfl))))))
  | b :: l, a, N, y, h, y75, y61 => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 o y h 75 (o + 3) (o + 1) (o + 1) (hf 0 _ rfl) b l y75
    have e1 : Found.Pnp70.bsel b (o + 1) (o + 1) = o + 1 := by cases b <;> rfl
    rw [e1] at r1
    obtain ⟨y2, r2, a61, f2⟩ := push_step prog _ o0 x0 (o + 1) _ r1 61 true (hf 1 _ rfl)
    have r3 := Found.Pnp2345.jmp_after prog _ o0 x0 _ y2 r2 (o + 0) (hf 2 _ rfl)
    have z75 : y2 75 = l := by rw [f2 75 rfl, upd_same]
    have z61 : y2 61 = tr (a + 1) := by rw [a61, upd_other _ 75 61 _ rfl, y61]; rfl
    obtain ⟨M, z, bz, rz, c75, c61, fz⟩ := cnt_run prog o hf o0 x0 l (a + 1) _ y2 r3 z75 z61
    refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro c75 (And.intro ?_ ?_)))))
    · have e : N + 3 * (l.length + 1) + 1 = N + 1 + 1 + 1 + 3 * l.length + 1 := by lib_nat
      show M <= N + 3 * (l.length + 1) + 1
      rw [e]
      exact bz
    · rw [c61]
      have e : a + 1 + l.length = a + (l.length + 1) := by lib_nat
      rw [e]
      rfl
    · intro j p q
      rw [fz j p q, f2 j q, upd_other _ 75 j _ p]

def preP : List Ins :=
  copyP 13 74 71 ++ ((mvallP 71 13).map (shift 7) ++ ((mvallP 74 70).map (shift 12) ++ ((unencP 70 72).map (shift 17) ++
  ((mvallP 72 73).map (shift 24) ++ ((copyP 73 75 76).map (shift 29) ++ ((mvallP 76 73).map (shift 36) ++
  (cntL.map (shift 41) ++ [Ins.push 62 true])))))))

theorem pre_run (prog : List Ins) (o : Nat) (hf : Frag prog o preP) (s : List Bool) (N o0 : Nat)
    (x0 y : Nat -> List Bool) (h : Runs prog N o0 x0 o y) (y13 : y 13 = s) (y61 : y 61 = []) (y62 : y 62 = [])
    (y70 : y 70 = []) (y71 : y 71 = []) (y72 : y 72 = []) (y73 : y 73 = []) (y74 : y 74 = []) (y75 : y 75 = [])
    (y76 : y 76 = []) :
    Exists fun M => Exists fun z => M <= N + (12 * s.length + 13 * (splitE s).1.length + 11) /\
      Runs prog M o0 x0 (o + 45) z /\ z 13 = s /\ z 70 = (splitE s).2 /\ z 73 = (splitE s).1 /\
      z 61 = tr (splitE s).1.length /\ z 62 = tr 1 /\ z 71 = [] /\ z 72 = [] /\ z 74 = [] /\ z 75 = [] /\ z 76 = [] /\
      (forall j, memN j [13, 61, 62, 70, 71, 72, 73, 74, 75, 76] = false -> z j = y j) := by
  have f0 : Frag prog o (copyP 13 74 71) := frag_pre prog o _ _ hf
  have f7 : Frag prog (o + 7) (mvallP 71 13) := frag_mid prog o (copyP 13 74 71) (mvallP 71 13) _ hf
  have f12 : Frag prog (o + 12) (mvallP 74 70) :=
    frag_mid prog o (copyP 13 74 71 ++ (mvallP 71 13).map (shift 7)) (mvallP 74 70) _ hf
  have f17 : Frag prog (o + 17) (unencP 70 72) :=
    frag_mid prog o (copyP 13 74 71 ++ ((mvallP 71 13).map (shift 7) ++ (mvallP 74 70).map (shift 12)))
      (unencP 70 72) _ hf
  have f24 : Frag prog (o + 24) (mvallP 72 73) :=
    frag_mid prog o (copyP 13 74 71 ++ ((mvallP 71 13).map (shift 7) ++ ((mvallP 74 70).map (shift 12) ++
      (unencP 70 72).map (shift 17)))) (mvallP 72 73) _ hf
  have f29 : Frag prog (o + 29) (copyP 73 75 76) :=
    frag_mid prog o (copyP 13 74 71 ++ ((mvallP 71 13).map (shift 7) ++ ((mvallP 74 70).map (shift 12) ++
      ((unencP 70 72).map (shift 17) ++ (mvallP 72 73).map (shift 24))))) (copyP 73 75 76) _ hf
  have f36 : Frag prog (o + 36) (mvallP 76 73) :=
    frag_mid prog o (copyP 13 74 71 ++ ((mvallP 71 13).map (shift 7) ++ ((mvallP 74 70).map (shift 12) ++
      ((unencP 70 72).map (shift 17) ++ ((mvallP 72 73).map (shift 24) ++ (copyP 73 75 76).map (shift 29))))))
      (mvallP 76 73) _ hf
  have f41 : Frag prog (o + 41) cntL :=
    frag_mid prog o (copyP 13 74 71 ++ ((mvallP 71 13).map (shift 7) ++ ((mvallP 74 70).map (shift 12) ++
      ((unencP 70 72).map (shift 17) ++ ((mvallP 72 73).map (shift 24) ++ ((copyP 73 75 76).map (shift 29) ++
      (mvallP 76 73).map (shift 36))))))) cntL _ hf
  obtain ⟨y1, r1, a13, a74, a71, f1⟩ := copy_step prog N o0 x0 o y h 13 74 71 f0 rfl rfl rfl
  obtain ⟨y2, r2, b71, b13, f2⟩ := mv_step prog _ o0 x0 (o + 7) y1 r1 71 13 f7 rfl
  obtain ⟨y3, r3, c74, c70, f3⟩ := mv_step prog _ o0 x0 (o + 12) y2 r2 74 70 f12 rfl
  have e70 : y3 70 = s := by
    rw [c70, f2 74 rfl rfl, a74, f2 70 rfl rfl, f1 70 rfl rfl rfl, y13, y74, y70, rev_rev, app_nil2]
    rfl
  obtain ⟨M4, y4, b4, r4, d70, d72, f4⟩ := unenc_gen prog (o + 17) 70 72 f17 rfl rfl s _ o0 x0 y3 r3 e70
  obtain ⟨y5, r5, e72, e73, f5⟩ := mv_step prog M4 o0 x0 (o + 17 + 7) y4 r4 72 73 f24 rfl
  obtain ⟨y6, r6, g73, g75, g76, f6⟩ := copy_step prog _ o0 x0 (o + 17 + 7 + 5) y5 r5 73 75 76 f29 rfl rfl rfl
  obtain ⟨y7, r7, h76, h73, f7'⟩ := mv_step prog _ o0 x0 (o + 17 + 7 + 5 + 7) y6 r6 76 73 f36 rfl
  have y7_61 : y7 61 = tr 0 := by
    rw [f7' 61 rfl rfl, f6 61 rfl rfl rfl, f5 61 rfl rfl, f4 61 rfl rfl, f3 61 rfl rfl, f2 61 rfl rfl,
      f1 61 rfl rfl rfl, y61]
    rfl
  obtain ⟨M8, y8, b8, r8, i75, i61, f8⟩ := cnt_run prog (o + 41) f41 o0 x0 (y7 75) 0 _ y7 r7 rfl y7_61
  obtain ⟨y9, r9, j62, f9⟩ := push_step prog M8 o0 x0 (o + 41 + 3) y8 r8 62 true (hf 44 _ rfl)
  have v72 : y3 72 = [] := by rw [f3 72 rfl rfl, f2 72 rfl rfl, f1 72 rfl rfl rfl, y72]
  have v73 : y4 73 = [] := by rw [f4 73 rfl rfl, f3 73 rfl rfl, f2 73 rfl rfl, f1 73 rfl rfl rfl, y73]
  have v5_73 : y5 73 = (splitE s).1 := by
    rw [e73, d72, v72, v73, rev_rev, app_nil2]
    rfl
  have v5_76 : y5 76 = [] := by
    rw [f5 76 rfl rfl, f4 76 rfl rfl, f3 76 rfl rfl, f2 76 rfl rfl, f1 76 rfl rfl rfl, y76]
  have v5_75 : y5 75 = [] := by
    rw [f5 75 rfl rfl, f4 75 rfl rfl, f3 75 rfl rfl, f2 75 rfl rfl, f1 75 rfl rfl rfl, y75]
  have v7_75 : y7 75 = revApp (splitE s).1 [] := by rw [f7' 75 rfl rfl, g75, v5_73, v5_75]
  have l13 : (y 13).length = s.length := by rw [y13]
  have l71 : (y1 71).length = s.length := by
    rw [a71, y13, y71, len_rev]
    rfl
  have l74 : (y2 74).length = s.length := by
    rw [f2 74 rfl rfl, a74, y13, y74, len_rev]
    rfl
  have l72 : (y4 72).length = (splitE s).1.length := by
    rw [d72, v72, len_rev]
    rfl
  have l73 : (y5 73).length = (splitE s).1.length := by rw [v5_73]
  have l76 : (y6 76).length = (splitE s).1.length := by
    rw [g76, v5_73, v5_76, len_rev]
    rfl
  have l75 : (y7 75).length = (splitE s).1.length := by
    rw [v7_75, len_rev]
    rfl
  rw [l13, l71, l74] at b4
  rw [l72, l73, l76, l75] at b8
  refine Exists.intro (M8 + 1) (Exists.intro y9 (And.intro ?_ (And.intro r9 (And.intro ?_ (And.intro ?_
    (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
    (And.intro ?_ ?_)))))))))))))
  · have h2 : M8 + 1 <= N + (4 * s.length + 1) + (3 * s.length + 1) + (3 * s.length + 1) + (2 * s.length + 3) +
        ((3 * (splitE s).1.length + 1) + (4 * (splitE s).1.length + 1) + (3 * (splitE s).1.length + 1) +
          3 * (splitE s).1.length + 1 + 1) := by
      have e : M4 + (3 * (splitE s).1.length + 1) + (4 * (splitE s).1.length + 1) + (3 * (splitE s).1.length + 1) +
          3 * (splitE s).1.length + 1 + 1 = M4 + ((3 * (splitE s).1.length + 1) + (4 * (splitE s).1.length + 1) +
          (3 * (splitE s).1.length + 1) + 3 * (splitE s).1.length + 1 + 1) := by lib_nat
      exact Nat.le_trans (Nat.add_le_add_right b8 1) (by rw [e]; exact Nat.add_le_add_right b4 _)
    have e2 : N + (12 * s.length + 13 * (splitE s).1.length + 11) = N + (4 * s.length + 1) + (3 * s.length + 1) +
        (3 * s.length + 1) + (2 * s.length + 3) + ((3 * (splitE s).1.length + 1) + (4 * (splitE s).1.length + 1) +
        (3 * (splitE s).1.length + 1) + 3 * (splitE s).1.length + 1 + 1) := by lib_nat
    rw [e2]
    exact h2
  · rw [f9 13 rfl, f8 13 rfl rfl, f7' 13 rfl rfl, f6 13 rfl rfl rfl, f5 13 rfl rfl, f4 13 rfl rfl, f3 13 rfl rfl, b13,
      a71, a13, y13, y71, rev_rev, app_nil2]
    rfl
  · rw [f9 70 rfl, f8 70 rfl rfl, f7' 70 rfl rfl, f6 70 rfl rfl rfl, f5 70 rfl rfl, d70]
  · rw [f9 73 rfl, f8 73 rfl rfl, h73, g76, g73, v5_73, v5_76, rev_rev, app_nil2]
    rfl
  · rw [f9 61 rfl, i61, l75, zadd]
  · rw [j62, f8 62 rfl rfl, f7' 62 rfl rfl, f6 62 rfl rfl rfl, f5 62 rfl rfl, f4 62 rfl rfl, f3 62 rfl rfl,
      f2 62 rfl rfl, f1 62 rfl rfl rfl, y62]
    rfl
  · rw [f9 71 rfl, f8 71 rfl rfl, f7' 71 rfl rfl, f6 71 rfl rfl rfl, f5 71 rfl rfl, f4 71 rfl rfl, f3 71 rfl rfl, b71]
  · rw [f9 72 rfl, f8 72 rfl rfl, f7' 72 rfl rfl, f6 72 rfl rfl rfl, e72]
  · rw [f9 74 rfl, f8 74 rfl rfl, f7' 74 rfl rfl, f6 74 rfl rfl rfl, f5 74 rfl rfl, f4 74 rfl rfl, c74]
  · rw [f9 75 rfl, i75]
  · rw [f9 76 rfl, f8 76 rfl rfl, h76]
  · intro j hj
    have q0 := memN_false j 13 _ hj
    have q1 := memN_false j 61 _ q0.2
    have q2 := memN_false j 62 _ q1.2
    have q3 := memN_false j 70 _ q2.2
    have q4 := memN_false j 71 _ q3.2
    have q5 := memN_false j 72 _ q4.2
    have q6 := memN_false j 73 _ q5.2
    have q7 := memN_false j 74 _ q6.2
    have q8 := memN_false j 75 _ q7.2
    have q9 := memN_false j 76 _ q8.2
    rw [f9 j q2.1, f8 j q8.1 q1.1, f7' j q9.1 q6.1, f6 j q6.1 q8.1 q9.1, f5 j q5.1 q6.1, f4 j q3.1 q5.1,
      f3 j q7.1 q3.1, f2 j q4.1 q0.1, f1 j q0.1 q7.1 q4.1]

end Found.Pnp2393

#print axioms Found.Pnp2393.cnt_run
#print axioms Found.Pnp2393.pre_run
