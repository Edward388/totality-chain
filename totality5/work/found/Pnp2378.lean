/-
  T330 piece 2378. found/Pnp2378 -- the input stage of the universal verifier (cell 3, step (S0')).

  The universal verifier receives enc z w' in register 13. inP (60 instructions): UNENC 13 -> 40 (z), UNENC 13 -> 41
  (read w' as a pair (w, r) by splitE, Pnp2376), nrmP 13 -> 42 (the record code rcode (nrm r), Pnp2373), MVALL 42 ->
  36, MVALL 40 -> 44, dblP 44 -> 43 (Pnp2375), four pushes 0 1 1 1, MVALL 41 -> 45 -> 43, MVALL 43 -> 35. inp_run:
  with 35, 36, 40-45 empty, the run reaches the end within 50 (|enc z w'| + 1) steps with 35 = enc (z ++ [1]) w (the
  input of the simulated verifier on the next standard input, Pnp2377.enc_snoc), 36 = rcode (nrm r), registers 13 and
  40-45 empty and every other register unchanged.
    * inP, tb2, tb3, tb4, inp_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2377
import lib.Semi

namespace Found.Pnp2378

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp4 (dbl enc)
open Found.Pnp71 (unencP)
open Found.Pnp2338 (rcode len_rcode_le)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2352 (rev_rev)
open Found.Pnp2353 (len_rev)
open Found.Pnp2360 (app_nil2)
open Found.Pnp2372 (nrm nrm_len)
open Found.Pnp2373 (nrmP nrm_run)
open Found.Pnp2375 (dblP dbl_run)
open Found.Pnp2376 (splitE splitE_enc unenc_gen)
open Found.Pnp2377 (len_dbl len_enc split_len1 split_len2 enc_snoc mv_step push_step tb stepB)

def inP : List Ins := ((unencP 13 40) ++ ((unencP 13 41).map (shift 7) ++ ((nrmP 13 42).map (shift 14) ++ ((mvallP 42 36).map (shift 24) ++ ((mvallP 40 44).map (shift 29) ++ ((dblP 44 43).map (shift 34) ++ ([Ins.push 43 false, Ins.push 43 true, Ins.push 43 true, Ins.push 43 true].map (shift 41) ++ ((mvallP 41 45).map (shift 45) ++ ((mvallP 45 43).map (shift 50) ++ ((mvallP 43 35).map (shift 55) ++ []))))))))))

theorem tb2 (x L : Nat) (hx : x <= L + L) : 3 * x + 1 <= 7 * (L + 1) := by
  have e : 7 * (L + 1) = 3 * (L + L) + 1 + (L + 6) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hx) 1) (Nat.le_add_right _ _)

theorem tb3 (x L : Nat) (hx : x <= L + L + L + 4) : 3 * x + 1 <= 13 * (L + 1) := by
  have e : 13 * (L + 1) = 3 * (L + L + L + 4) + 1 + (4 * L) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hx) 1) (Nat.le_add_right _ _)

theorem tb4 (L : Nat) : 4 <= 4 * (L + 1) := by
  have e : 4 * (L + 1) = 4 * L + 4 := by lib_nat
  rw [e]
  exact Nat.le_add_left _ _

set_option maxRecDepth 8000 in
theorem inp_run (prog : List Ins) (o : Nat) (hf : Frag prog o inP) (z w' : List Bool) (N o0 : Nat)
    (x0 x : Nat -> List Bool) (h : Runs prog N o0 x0 o x) (h13 : x 13 = enc z w') (h35 : x 35 = [])
    (h36 : x 36 = []) (h40 : x 40 = []) (h41 : x 41 = []) (h42 : x 42 = []) (h43 : x 43 = []) (h44 : x 44 = [])
    (h45 : x 45 = []) :
    Exists fun M => Exists fun y => M <= N + 50 * ((enc z w').length + 1) /\ Runs prog M o0 x0 (o + 60) y /\
      y 35 = enc (z ++ [true]) (splitE w').1 /\ y 36 = rcode (nrm (splitE w').2) /\ y 13 = [] /\ y 40 = [] /\
      y 41 = [] /\ y 42 = [] /\ y 43 = [] /\ y 44 = [] /\ y 45 = [] /\
      (forall i, memN i [13, 35, 36, 40, 41, 42, 43, 44, 45] = false -> y i = x i) := by
  have hf1 : Frag prog o (unencP 13 40) := frag_pre prog o _ _ hf
  have hf2 : Frag prog (o + 7) (unencP 13 41) := frag_mid prog o (unencP 13 40) (unencP 13 41) _ hf
  have hf3 : Frag prog (o + 14) (nrmP 13 42) := frag_mid prog o ((unencP 13 40) ++ (unencP 13 41).map (shift 7)) (nrmP 13 42) _ hf
  have hf4 : Frag prog (o + 24) (mvallP 42 36) := frag_mid prog o ((unencP 13 40) ++ ((unencP 13 41).map (shift 7) ++ (nrmP 13 42).map (shift 14))) (mvallP 42 36) _ hf
  have hf5 : Frag prog (o + 29) (mvallP 40 44) := frag_mid prog o ((unencP 13 40) ++ ((unencP 13 41).map (shift 7) ++ ((nrmP 13 42).map (shift 14) ++ (mvallP 42 36).map (shift 24)))) (mvallP 40 44) _ hf
  have hf6 : Frag prog (o + 34) (dblP 44 43) := frag_mid prog o ((unencP 13 40) ++ ((unencP 13 41).map (shift 7) ++ ((nrmP 13 42).map (shift 14) ++ ((mvallP 42 36).map (shift 24) ++ (mvallP 40 44).map (shift 29))))) (dblP 44 43) _ hf
  have hf8 : Frag prog (o + 45) (mvallP 41 45) := frag_mid prog o ((unencP 13 40) ++ ((unencP 13 41).map (shift 7) ++ ((nrmP 13 42).map (shift 14) ++ ((mvallP 42 36).map (shift 24) ++ ((mvallP 40 44).map (shift 29) ++ ((dblP 44 43).map (shift 34) ++ [Ins.push 43 false, Ins.push 43 true, Ins.push 43 true, Ins.push 43 true].map (shift 41))))))) (mvallP 41 45) _ hf
  have hf9 : Frag prog (o + 50) (mvallP 45 43) := frag_mid prog o ((unencP 13 40) ++ ((unencP 13 41).map (shift 7) ++ ((nrmP 13 42).map (shift 14) ++ ((mvallP 42 36).map (shift 24) ++ ((mvallP 40 44).map (shift 29) ++ ((dblP 44 43).map (shift 34) ++ ([Ins.push 43 false, Ins.push 43 true, Ins.push 43 true, Ins.push 43 true].map (shift 41) ++ (mvallP 41 45).map (shift 45)))))))) (mvallP 45 43) _ hf
  have hf10 : Frag prog (o + 55) (mvallP 43 35) := frag_mid prog o ((unencP 13 40) ++ ((unencP 13 41).map (shift 7) ++ ((nrmP 13 42).map (shift 14) ++ ((mvallP 42 36).map (shift 24) ++ ((mvallP 40 44).map (shift 29) ++ ((dblP 44 43).map (shift 34) ++ ([Ins.push 43 false, Ins.push 43 true, Ins.push 43 true, Ins.push 43 true].map (shift 41) ++ ((mvallP 41 45).map (shift 45) ++ (mvallP 45 43).map (shift 50))))))))) (mvallP 43 35) _ hf
  have hL := len_enc z w'
  have hz : z.length <= (enc z w').length := by
    rw [hL]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hw' : w'.length <= (enc z w').length := by
    rw [hL]
    exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_left _ _)
  have hw : (splitE w').1.length <= (enc z w').length := Nat.le_trans (split_len1 w') hw'
  have hr : (splitE w').2.length <= (enc z w').length := Nat.le_trans (split_len2 w') hw'
  -- stage 1
  obtain ⟨M1, y1, b1, r1, a1s, a1x, f1⟩ := unenc_gen prog o 13 40 hf1 rfl rfl (enc z w') N o0 x0 x h h13
  rw [splitE_enc] at a1s a1x
  rw [h40] at a1x
  -- stage 2
  obtain ⟨M2, y2, b2, r2, a2s, a2x, f2⟩ := unenc_gen prog (o + 7) 13 41 hf2 rfl rfl w' M1 o0 x0 y1 r1 a1s
  have e41 : y1 41 = [] := (f1 41 rfl rfl).trans h41
  rw [e41] at a2x
  -- stage 3
  obtain ⟨M3, y3, b3, r3, a3s, a3t, f3⟩ := nrm_run prog (o + 14) 13 42 hf3 rfl rfl _ M2 o0 x0 y2 r2 a2s
  have e42 : y2 42 = [] := (f2 42 rfl rfl).trans ((f1 42 rfl rfl).trans h42)
  rw [e42] at a3t
  -- stage 4
  obtain ⟨y4, r4, a4a, a4b, f4⟩ := mv_step prog M3 o0 x0 (o + 24) y3 r3 42 36 hf4 rfl
  have e36 : y3 36 = [] := (f3 36 rfl rfl).trans ((f2 36 rfl rfl).trans ((f1 36 rfl rfl).trans h36))
  rw [a3t, e36, rev_rev, app_nil2] at a4b
  -- stage 5
  obtain ⟨y5, r5, a5a, a5b, f5⟩ := mv_step prog _ o0 x0 (o + 29) y4 r4 40 44 hf5 rfl
  have e40 : y4 40 = revApp z [] := (f4 40 rfl rfl).trans ((f3 40 rfl rfl).trans ((f2 40 rfl rfl).trans a1x))
  have e44 : y4 44 = [] := (f4 44 rfl rfl).trans ((f3 44 rfl rfl).trans ((f2 44 rfl rfl).trans
    ((f1 44 rfl rfl).trans h44)))
  have a5z : y5 44 = z := by
    rw [a5b, e40, e44, rev_rev, app_nil2]
    rfl
  -- stage 6
  obtain ⟨M6, y6, b6, r6, a6z, a6t, f6⟩ := dbl_run prog (o + 34) 44 43 hf6 rfl rfl z _ o0 x0 y5 r5 a5z
  have e43 : y5 43 = [] := (f5 43 rfl rfl).trans ((f4 43 rfl rfl).trans ((f3 43 rfl rfl).trans
    ((f2 43 rfl rfl).trans ((f1 43 rfl rfl).trans h43))))
  rw [e43] at a6t
  -- stage 7
  obtain ⟨y7a, r7a, a7a, f7a⟩ := push_step prog M6 o0 x0 (o + 41) y6 r6 43 false (hf 41 _ rfl)
  obtain ⟨y7b, r7b, a7b, f7b⟩ := push_step prog _ o0 x0 (o + 42) y7a r7a 43 true (hf 42 _ rfl)
  obtain ⟨y7c, r7c, a7c, f7c⟩ := push_step prog _ o0 x0 (o + 43) y7b r7b 43 true (hf 43 _ rfl)
  obtain ⟨y7, r7, a7d, f7d⟩ := push_step prog _ o0 x0 (o + 44) y7c r7c 43 true (hf 44 _ rfl)
  have a7 : y7 43 = true :: true :: true :: false :: revApp (dbl z) [] := by rw [a7d, a7c, a7b, a7a, a6t]
  -- stage 8
  obtain ⟨y8, r8, a8a, a8b, f8⟩ := mv_step prog _ o0 x0 (o + 45) y7 r7 41 45 hf8 rfl
  have e41b : y7 41 = revApp (splitE w').1 [] := (f7d 41 rfl).trans ((f7c 41 rfl).trans ((f7b 41 rfl).trans
    ((f7a 41 rfl).trans ((f6 41 rfl rfl).trans ((f5 41 rfl rfl).trans ((f4 41 rfl rfl).trans
    ((f3 41 rfl rfl).trans a2x)))))))
  have e45 : y7 45 = [] := (f7d 45 rfl).trans ((f7c 45 rfl).trans ((f7b 45 rfl).trans
    ((f7a 45 rfl).trans ((f6 45 rfl rfl).trans ((f5 45 rfl rfl).trans ((f4 45 rfl rfl).trans
    ((f3 45 rfl rfl).trans ((f2 45 rfl rfl).trans ((f1 45 rfl rfl).trans h45)))))))))
  have a8w : y8 45 = (splitE w').1 := by
    rw [a8b, e41b, e45, rev_rev, app_nil2]
    rfl
  -- stage 9
  obtain ⟨y9, r9, a9a, a9b, f9⟩ := mv_step prog _ o0 x0 (o + 50) y8 r8 45 43 hf9 rfl
  have e43b : y8 43 = true :: true :: true :: false :: revApp (dbl z) [] := (f8 43 rfl rfl).trans a7
  rw [a8w, e43b] at a9b
  -- stage 10
  obtain ⟨y10, r10, a10a, a10b, f10⟩ := mv_step prog _ o0 x0 (o + 55) y9 r9 43 35 hf10 rfl
  have e35 : y9 35 = [] := (f9 35 rfl rfl).trans ((f8 35 rfl rfl).trans ((f7d 35 rfl).trans ((f7c 35 rfl).trans
    ((f7b 35 rfl).trans ((f7a 35 rfl).trans ((f6 35 rfl rfl).trans ((f5 35 rfl rfl).trans ((f4 35 rfl rfl).trans
    ((f3 35 rfl rfl).trans ((f2 35 rfl rfl).trans ((f1 35 rfl rfl).trans h35)))))))))))
  generalize (enc z w').length = L at b1 hz hw' hw hr ⊢
  have c1 := stepB N N M1 _ 0 3 L (Nat.le_add_right N _) b1 (tb 2 3 3 L L (Nat.le_refl _) (Nat.le_succ 2) (Nat.le_refl 3))
  have c2 := stepB N M1 M2 _ _ 3 L c1 b2 (tb 2 3 3 _ L hw' (Nat.le_succ 2) (Nat.le_refl 3))
  have b3' : M3 <= M2 + (3 * (splitE w').2.length + 2) := by
    rw [← Nat.add_assoc]
    exact b3
  have c3 := stepB N M2 M3 _ _ 3 L c2 b3' (tb 3 2 3 _ L hr (Nat.le_refl 3) (Nat.le_succ 2))
  have l4 : (y3 42).length <= L + L := by
    rw [a3t, len_rev]
    exact Nat.le_trans (len_rcode_le _) (Nat.add_le_add (Nat.le_trans (nrm_len _) hr) (Nat.le_trans (nrm_len _) hr))
  have c4 := stepB N M3 _ _ _ 7 L c3 (Nat.le_refl _) (tb2 _ L l4)
  have l5 : (y4 40).length <= L := by
    rw [e40, len_rev]
    exact hz
  have c5 := stepB N _ _ _ _ 4 L c4 (Nat.le_refl _) (tb 3 1 4 _ L l5 (Nat.le_succ 3) (Nat.le_add_left 1 3))
  have b6' : M6 <= M3 + (3 * (y3 42).length + 1) + (3 * (y4 40).length + 1) + (4 * z.length + 1) := by
    rw [← Nat.add_assoc]
    exact b6
  have c6 := stepB N _ M6 _ _ 5 L c5 b6' (tb 4 1 5 _ L hz (Nat.le_succ 4) (Nat.le_add_left 1 4))
  have c7 := stepB N M6 (M6 + 1 + 1 + 1 + 1) 4 _ 4 L c6 (Nat.le_refl (M6 + 4)) (tb4 L)
  have l8 : (y7 41).length <= L := by
    rw [e41b, len_rev]
    exact hw
  have c8 := stepB N _ _ _ _ 4 L c7 (Nat.le_refl _) (tb 3 1 4 _ L l8 (Nat.le_succ 3) (Nat.le_add_left 1 3))
  have l9 : (y8 45).length <= L := by
    rw [a8w]
    exact hw
  have c9 := stepB N _ _ _ _ 4 L c8 (Nat.le_refl _) (tb 3 1 4 _ L l9 (Nat.le_succ 3) (Nat.le_add_left 1 3))
  have l10 : (y9 43).length <= L + L + L + 4 := by
    rw [a9b, len_rev]
    show (splitE w').1.length + ((revApp (dbl z) []).length + 4) <= L + L + L + 4
    rw [len_rev, len_dbl]
    show (splitE w').1.length + (z.length + z.length + 4) <= L + L + L + 4
    have e : L + L + L + 4 = L + (L + L + 4) := by lib_nat
    rw [e]
    exact Nat.add_le_add hw (Nat.add_le_add_right (Nat.add_le_add hz hz) 4)
  have c10 := stepB N _ _ _ _ 13 L c9 (Nat.le_refl _) (tb3 _ L l10)
  have v35 : y10 35 = enc (z ++ [true]) (splitE w').1 := by
    rw [a10b, a9b, e35, rev_rev, app_nil2, enc_snoc]
    show revApp (revApp (dbl z) []) (false :: true :: true :: true :: (splitE w').1) = _
    rw [rev_rev]
    rfl
  refine ⟨_, y10, c10, r10, v35, ?_, ?_, ?_, ?_, ?_, a10a, ?_, ?_, ?_⟩
  · exact (f10 36 rfl rfl).trans ((f9 36 rfl rfl).trans ((f8 36 rfl rfl).trans ((f7d 36 rfl).trans ((f7c 36 rfl).trans ((f7b 36 rfl).trans ((f7a 36 rfl).trans ((f6 36 rfl rfl).trans ((f5 36 rfl rfl).trans (a4b)))))))))
  · exact (f10 13 rfl rfl).trans ((f9 13 rfl rfl).trans ((f8 13 rfl rfl).trans ((f7d 13 rfl).trans ((f7c 13 rfl).trans ((f7b 13 rfl).trans ((f7a 13 rfl).trans ((f6 13 rfl rfl).trans ((f5 13 rfl rfl).trans ((f4 13 rfl rfl).trans (a3s))))))))))
  · exact (f10 40 rfl rfl).trans ((f9 40 rfl rfl).trans ((f8 40 rfl rfl).trans ((f7d 40 rfl).trans ((f7c 40 rfl).trans ((f7b 40 rfl).trans ((f7a 40 rfl).trans ((f6 40 rfl rfl).trans (a5a))))))))
  · exact (f10 41 rfl rfl).trans ((f9 41 rfl rfl).trans (a8a))
  · exact (f10 42 rfl rfl).trans ((f9 42 rfl rfl).trans ((f8 42 rfl rfl).trans ((f7d 42 rfl).trans ((f7c 42 rfl).trans ((f7b 42 rfl).trans ((f7a 42 rfl).trans ((f6 42 rfl rfl).trans ((f5 42 rfl rfl).trans (a4a)))))))))
  · exact (f10 44 rfl rfl).trans ((f9 44 rfl rfl).trans ((f8 44 rfl rfl).trans ((f7d 44 rfl).trans ((f7c 44 rfl).trans ((f7b 44 rfl).trans ((f7a 44 rfl).trans (a6z)))))))
  · exact (f10 45 rfl rfl).trans (a9a)
  · intro i hm
    have q0 := memN_false i 13 _ hm
    have m13 := q0.1
    have q1 := memN_false i 35 _ q0.2
    have m35 := q1.1
    have q2 := memN_false i 36 _ q1.2
    have m36 := q2.1
    have q3 := memN_false i 40 _ q2.2
    have m40 := q3.1
    have q4 := memN_false i 41 _ q3.2
    have m41 := q4.1
    have q5 := memN_false i 42 _ q4.2
    have m42 := q5.1
    have q6 := memN_false i 43 _ q5.2
    have m43 := q6.1
    have q7 := memN_false i 44 _ q6.2
    have m44 := q7.1
    have q8 := memN_false i 45 _ q7.2
    have m45 := q8.1
    exact (f10 i m43 m35).trans ((f9 i m45 m43).trans ((f8 i m41 m45).trans ((f7d i m43).trans ((f7c i m43).trans ((f7b i m43).trans ((f7a i m43).trans ((f6 i m44 m43).trans ((f5 i m40 m44).trans ((f4 i m42 m36).trans ((f3 i m13 m42).trans ((f2 i m13 m41).trans ((f1 i m13 m40)))))))))))))

end Found.Pnp2378
#print axioms Found.Pnp2378.inP
#print axioms Found.Pnp2378.tb2
#print axioms Found.Pnp2378.tb3
#print axioms Found.Pnp2378.tb4
#print axioms Found.Pnp2378.inp_run
