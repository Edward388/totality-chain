/-
  T330 piece 2420. found/Pnp2420 -- the prologue of the diagonal decider (cell 3, step (S0')).

  gpre (69 instructions) reads only the z part of the input enc z w: UNENC 13 -> 40 (Pnp2397.unenc_z, 13 = w and
  40 = rev z), DUP 40 -> 141, MVALL 141 -> 142 (142 = z), DBL 142 -> 143, push 213 1 twice and MVALL 143 -> 213
  (213 = enc z []), DUP 213 -> 193 and reP (Pnp2397.re_run, 13 = enc z w again). gpre_run: from a register file
  whose only nonempty register is 13 = enc z w, the run ends at o + 69 with 13 = enc z w, 213 = 193 = enc z []
  and every other register empty, within gpB z steps, whatever the length of w. The copy in 213 is the input of the
  relocated end test (Pnp2409); the copy in 193 is kept below 200 so that the relocated end test leaves it alone,
  and is later copied to the input of the relocated scan (Pnp2417). Their costs therefore do not depend on w.
    * gpre, gpB, len_rz, gpre_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2419
import lib.Semi

namespace Found.Pnp2420

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp4 (enc dbl)
open Found.Pnp71 (unencP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2360 (dupP dup_run app_nil2)
open Found.Pnp2375 (dblP dbl_run)
open Found.Pnp2377 (mv_step push_step)
open Found.Pnp2397 (reP unenc_z re_run)
open Found.Pnp2415 (ch ch2)
open Found.Pnp2417 (len_W len_enc)
open Found.Pnp2412 (len_dbl)

def gpre : List Ins :=
  unencP 13 40 ++ ((dupP 40 141 94 95).map (shift 7) ++ ((mvallP 141 142).map (shift 24) ++
    ((dblP 142 143).map (shift 29) ++ ([Ins.push 213 true, Ins.push 213 true] ++ ((mvallP 143 213).map (shift 38) ++
    ((dupP 213 193 94 95).map (shift 43) ++ (reP.map (shift 60) ++ [])))))))

def gpB (z : List Bool) : Nat :=
  4 * z.length + 2 + (10 * z.length + 3) + (3 * z.length + 1) + (4 * z.length + 1) + 1 + 1 + (3 * (2 * z.length) + 1) +
    (10 * (2 * z.length + (0 + 1 + 1)) + 3) + (4 * z.length + 3)

theorem len_rz (z : List Bool) : (revApp z [] ++ []).length = z.length := by
  rw [app_nil2, len_W]

theorem gpre_run (prog : List Ins) (o : Nat) (hf : Frag prog o gpre) (z w : List Bool) (N o0 : Nat)
    (x0 y : Nat -> List Bool) (h : Runs prog N o0 x0 o y) (y13 : y 13 = enc z w)
    (hy : forall i, Nat.beq i 13 = false -> y i = []) :
    Exists fun M => Exists fun q => M <= N + gpB z /\ Runs prog M o0 x0 (o + 69) q /\ q 13 = enc z w /\
      q 213 = enc z [] /\ q 193 = enc z [] /\ (forall i, memN i [13, 213, 193] = false -> q i = []) := by
  have f0 : Frag prog o (unencP 13 40) := frag_pre prog o _ _ hf
  have f7 : Frag prog (o + 7) (dupP 40 141 94 95) := frag_mid prog o (unencP 13 40) (dupP 40 141 94 95) _ hf
  have f24 : Frag prog (o + 24) (mvallP 141 142) :=
    frag_mid prog o (unencP 13 40 ++ (dupP 40 141 94 95).map (shift 7)) (mvallP 141 142) _ hf
  have f29 : Frag prog (o + 29) (dblP 142 143) :=
    frag_mid prog o (unencP 13 40 ++ ((dupP 40 141 94 95).map (shift 7) ++ (mvallP 141 142).map (shift 24)))
      (dblP 142 143) _ hf
  have f38 : Frag prog (o + 38) (mvallP 143 213) :=
    frag_mid prog o (unencP 13 40 ++ ((dupP 40 141 94 95).map (shift 7) ++ ((mvallP 141 142).map (shift 24) ++
      ((dblP 142 143).map (shift 29) ++ [Ins.push 213 true, Ins.push 213 true])))) (mvallP 143 213) _ hf
  have f43 : Frag prog (o + 43) (dupP 213 193 94 95) :=
    frag_mid prog o (unencP 13 40 ++ ((dupP 40 141 94 95).map (shift 7) ++ ((mvallP 141 142).map (shift 24) ++
      ((dblP 142 143).map (shift 29) ++ ([Ins.push 213 true, Ins.push 213 true] ++ (mvallP 143 213).map (shift 38))))))
      (dupP 213 193 94 95) _ hf
  have f60 : Frag prog (o + 60) reP :=
    frag_mid prog o (unencP 13 40 ++ ((dupP 40 141 94 95).map (shift 7) ++ ((mvallP 141 142).map (shift 24) ++
      ((dblP 142 143).map (shift 29) ++ ([Ins.push 213 true, Ins.push 213 true] ++ ((mvallP 143 213).map (shift 38) ++
      (dupP 213 193 94 95).map (shift 43))))))) reP [] hf
  obtain ⟨M1, y1, b1, R1, u13, u40, g1⟩ := unenc_z prog o f0 w o0 x0 z [] N y h y13 (hy 40 rfl)
  have e94 : y1 94 = [] := by rw [g1 94 rfl rfl]; exact hy 94 rfl
  have e95 : y1 95 = [] := by rw [g1 95 rfl rfl]; exact hy 95 rfl
  obtain ⟨y2, r2, a40, a141, a94, a95, g2⟩ := dup_run prog (o + 7) 40 141 94 95 f7 rfl rfl rfl rfl rfl rfl y1 e94 e95
  have R2 := runs_seq _ _ _ _ _ _ _ _ _ R1 r2
  have b2 : M1 + (10 * (y1 40).length + 3) <= N + (4 * z.length + 2 + (10 * z.length + 3)) := by
    rw [u40, len_W]
    exact ch M1 N _ _ b1
  have v141 : y2 141 = revApp z [] ++ [] := by rw [a141, u40, g1 141 rfl rfl, hy 141 rfl]
  obtain ⟨y3, R3, m141, m142, g3⟩ := mv_step prog _ o0 x0 (o + 24) y2 R2 141 142 f24 rfl
  have b3 : M1 + (10 * (y1 40).length + 3) + (3 * (y2 141).length + 1) <=
      N + (4 * z.length + 2 + (10 * z.length + 3) + (3 * z.length + 1)) := by
    rw [v141, len_rz]
    exact ch _ N _ _ b2
  have v142 : y3 142 = z := by
    rw [m142, v141, g2 142 rfl, g1 142 rfl rfl, hy 142 rfl, app_nil2, Found.Pnp2352.rev_rev, app_nil2]
    rfl
  obtain ⟨M4, y4, b4, R4, d142, d143, g4⟩ := dbl_run prog (o + 29) 142 143 f29 rfl rfl z _ o0 x0 y3 R3 v142
  have b4' := ch2 _ M4 N _ (4 * z.length + 1) b3 b4
  obtain ⟨y5, R5, p213, g5⟩ := push_step prog M4 o0 x0 (o + 29 + 7) y4 R4 213 true (hf 36 _ rfl)
  obtain ⟨y6, R6, q213, g6⟩ := push_step prog _ o0 x0 (o + 29 + 7 + 1) y5 R5 213 true (hf 37 _ rfl)
  obtain ⟨y7, R7, n143, n213, g7⟩ := mv_step prog _ o0 x0 (o + 38) y6 R6 143 213 f38 rfl
  have v143 : y6 143 = revApp (dbl z) [] := by
    rw [g6 143 rfl, g5 143 rfl, d143, g3 143 rfl rfl, g2 143 rfl, g1 143 rfl rfl, hy 143 rfl]
  have b7 : M4 + 1 + 1 + (3 * (y6 143).length + 1) <= N + (4 * z.length + 2 + (10 * z.length + 3) + (3 * z.length + 1) +
      (4 * z.length + 1) + 1 + 1 + (3 * (2 * z.length) + 1)) := by
    rw [v143, len_W, len_dbl]
    exact ch _ N _ _ (ch _ N _ _ (ch _ N _ _ b4'))
  have v213 : y7 213 = enc z [] := by
    rw [n213, v143, q213, p213, g4 213 rfl rfl, g3 213 rfl rfl, g2 213 rfl, g1 213 rfl rfl, hy 213 rfl,
      Found.Pnp2352.rev_rev]
    rfl
  have s94 : y7 94 = [] := by rw [g7 94 rfl rfl, g6 94 rfl, g5 94 rfl, g4 94 rfl rfl, g3 94 rfl rfl, a94]
  have s95 : y7 95 = [] := by rw [g7 95 rfl rfl, g6 95 rfl, g5 95 rfl, g4 95 rfl rfl, g3 95 rfl rfl, a95]
  obtain ⟨y8, r8, h213, h193, h94, h95, g8⟩ := dup_run prog (o + 43) 213 193 94 95 f43 rfl rfl rfl rfl rfl rfl y7 s94 s95
  have R8 := runs_seq _ _ _ _ _ _ _ _ _ R7 r8
  have b8 : M4 + 1 + 1 + (3 * (y6 143).length + 1) + (10 * (y7 213).length + 3) <=
      N + (4 * z.length + 2 + (10 * z.length + 3) + (3 * z.length + 1) + (4 * z.length + 1) + 1 + 1 +
      (3 * (2 * z.length) + 1) + (10 * (2 * z.length + (0 + 1 + 1)) + 3)) := by
    rw [v213, len_enc]
    exact ch _ N _ _ b7
  have w40 : y8 40 = revApp z [] := by
    rw [g8 40 rfl, g7 40 rfl rfl, g6 40 rfl, g5 40 rfl, g4 40 rfl rfl, g3 40 rfl rfl, a40, u40]
  have w13 : y8 13 = w := by
    rw [g8 13 rfl, g7 13 rfl rfl, g6 13 rfl, g5 13 rfl, g4 13 rfl rfl, g3 13 rfl rfl, g2 13 rfl, u13]
  obtain ⟨M9, y9, b9, R9, k13, k40, g9⟩ := re_run prog (o + 60) f60 z w _ o0 x0 y8 R8 w40 w13
  refine Exists.intro M9 (Exists.intro y9 (And.intro ?_ (And.intro R9 (And.intro k13 (And.intro ?_ (And.intro ?_ ?_))))))
  · exact ch2 _ M9 N _ _ b8 b9
  · rw [g9 213 rfl rfl, h213, v213]
  · rw [g9 193 rfl rfl, h193, v213, g7 193 rfl rfl, g6 193 rfl, g5 193 rfl, g4 193 rfl rfl, g3 193 rfl rfl,
      g2 193 rfl, g1 193 rfl rfl, hy 193 rfl, app_nil2]
  · intro i hi
    have m1 := memN_false i 13 _ hi
    have m2 := memN_false i 213 _ m1.2
    have m3 := memN_false i 193 _ m2.2
    have b13 := m1.1
    have b213 := m2.1
    have b193 := m3.1
    cases e40 : Nat.beq i 40 with
    | true => rw [Found.Pnp2406.beq_true i 40 e40]; exact k40
    | false =>
    rw [g9 i b13 e40]
    cases e94 : Nat.beq i 94 with
    | true => rw [Found.Pnp2406.beq_true i 94 e94]; exact h94
    | false =>
    cases e95 : Nat.beq i 95 with
    | true => rw [Found.Pnp2406.beq_true i 95 e95]; exact h95
    | false =>
    have n8 : memN i [213, 193, 94, 95] = false := by
      show (Nat.beq i 213 || (Nat.beq i 193 || (Nat.beq i 94 || (Nat.beq i 95 || false)))) = false
      rw [b213, b193, e94, e95]
      rfl
    rw [g8 i n8]
    cases e143 : Nat.beq i 143 with
    | true => rw [Found.Pnp2406.beq_true i 143 e143]; exact n143
    | false =>
    rw [g7 i e143 b213, g6 i b213, g5 i b213]
    cases e142 : Nat.beq i 142 with
    | true => rw [Found.Pnp2406.beq_true i 142 e142]; exact d142
    | false =>
    rw [g4 i e142 e143]
    cases e141 : Nat.beq i 141 with
    | true => rw [Found.Pnp2406.beq_true i 141 e141]; exact m141
    | false =>
    rw [g3 i e141 e142]
    have n2 : memN i [40, 141, 94, 95] = false := by
      show (Nat.beq i 40 || (Nat.beq i 141 || (Nat.beq i 94 || (Nat.beq i 95 || false)))) = false
      rw [e40, e141, e94, e95]
      rfl
    rw [g2 i n2, g1 i b13 e40]
    exact hy i b13

end Found.Pnp2420

#print axioms Found.Pnp2420.len_rz
#print axioms Found.Pnp2420.gpre_run
