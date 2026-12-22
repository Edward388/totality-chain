/-
  T330 piece 2428. found/Pnp2428 -- the run of the witness length check (cell 3, step (S0')).

  wq_run: started at the head of wq a j c (Pnp2427) with 13 = enc x w and the registers 40, 60-64, 90, 96 empty, the
  check reaches the end of wq within wqB steps; the flag register 90 is empty when |w| <= a |x|^j + c and is [true]
  otherwise. wq_ok: the same for wq a j c run on its own from the input register file of enc x w, with the run
  inside the program (Pnp2427.wq_closed).
    * wqB, FlagOk, wq_ar, wq_run, wq_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2427
import lib.Semi

namespace Found.Pnp2428

set_option autoImplicit false

open Found.Pnp20 (Ins Cfg upd upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp59 (inpR inpR_13 inpR_other)
open Found.Pnp68 (Inside)
open Found.Pnp2391 (powB)
open Found.Pnp2427 (wq Lq wq_len wq_closed fq1 fq2 fq3 fq4 fq5 fq6 fq7 at_q0 at_q1 tr_run pl_run)

def wqB (a j c n m : Nat) : Nat :=
  4 * n + 2 + (3 * m + 1) + (3 * n + 1) + a + powB j a n + c + (2 * m + 2 * (a * n ^ j + c) + 2) + 1

def FlagOk (a j c : Nat) (x w : List Bool) (f : List Bool) : Prop :=
  (Nat.ble w.length (a * x.length ^ j + c) = true -> f = []) /\
  (Nat.ble w.length (a * x.length ^ j + c) = false -> Exists fun t => f = true :: t)

theorem wq_ar (N M1 M2 M3 M4 M5 M6 M7 n m a c P L t : Nat) (h1 : M1 <= N + 4 * n + 2) (h2 : M2 = M1 + (3 * m + 1))
    (h3 : M3 <= M2 + (3 * n + 1)) (h4 : M4 = M3 + a) (h5 : M5 <= M4 + P) (h6 : M6 = M5 + c) (h7 : M7 <= M6 + L)
    (hL : L <= 2 * m + 2 * t + 2) :
    M7 + 1 <= N + (4 * n + 2 + (3 * m + 1) + (3 * n + 1) + a + P + c + (2 * m + 2 * t + 2) + 1) := by
  subst h2 h4 h6
  have s : M7 + 1 <= N + 4 * n + 2 + (3 * m + 1) + (3 * n + 1) + a + P + c + (2 * m + 2 * t + 2) + 1 :=
    Nat.add_le_add_right (Nat.le_trans h7 (Nat.add_le_add (Nat.add_le_add_right (Nat.le_trans h5
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans h3 (Nat.add_le_add_right
        (Nat.add_le_add_right h1 _) _)) _) _)) _) hL)) 1
  have e : N + 4 * n + 2 + (3 * m + 1) + (3 * n + 1) + a + P + c + (2 * m + 2 * t + 2) + 1 =
      N + (4 * n + 2 + (3 * m + 1) + (3 * n + 1) + a + P + c + (2 * m + 2 * t + 2) + 1) := by lib_nat
  rw [e] at s
  exact s

theorem wq_run (prog : List Ins) (o a j c : Nat) (hf : Frag prog o (wq a j c)) (x w : List Bool) (o0 N : Nat)
    (x0 y : Nat -> List Bool) (h : Runs prog N o0 x0 o y) (y13 : y 13 = enc x w) (y40 : y 40 = []) (y60 : y 60 = [])
    (y61 : y 61 = []) (y62 : y 62 = []) (y63 : y 63 = []) (y64 : y 64 = []) (y90 : y 90 = []) (y96 : y 96 = []) :
    Exists fun M => Exists fun z => M <= N + wqB a j c x.length w.length /\
      Runs prog M o0 x0 (o + (Lq a j c + 2)) z /\ FlagOk a j c x w (z 90) := by
  obtain ⟨M1, y1, b1, R1, a13, a40, g1⟩ := Found.Pnp2397.unenc_z prog o (fq1 prog o a j c hf) w o0 x0 x [] N y h y13 y40
  obtain ⟨y2, r2, b13, b96, g2⟩ := Found.Pnp2343.mvall_run prog (o + 7) 13 96 (fq2 prog o a j c hf) rfl w [] y1 a13
    (by rw [g1 96 rfl rfl]; exact y96)
  have R2 := runs_seq _ _ _ _ _ _ _ _ _ R1 r2
  obtain ⟨M3, y3, b3, R3, c40, c61, g3⟩ := tr_run prog (o + 12) 40 61 (fq3 prog o a j c hf) rfl rfl o0 x0
    (Found.Pnp20.revApp x []) [] _ y2 R2 (by rw [g2 40 rfl rfl, a40]) (by rw [g2 61 rfl rfl, g1 61 rfl rfl]; exact y61)
  rw [Found.Pnp2417.len_W, Found.Pnp2360.app_nil2] at c61
  obtain ⟨y4, r4, d62, g4⟩ := pl_run prog (o + 15) 62 a (fq4 prog o a j c hf) y3 0
    (by rw [g3 62 rfl rfl, g2 62 rfl rfl, g1 62 rfl rfl]; exact y62)
  have R4 := runs_seq _ _ _ _ _ _ _ _ _ R3 r4
  rw [Nat.add_assoc] at R4
  rw [Nat.zero_add] at d62
  have e60 : y4 60 = [] := by rw [g4 60 rfl, g3 60 rfl rfl, g2 60 rfl rfl, g1 60 rfl rfl]; exact y60
  have e63 : y4 63 = [] := by rw [g4 63 rfl, g3 63 rfl rfl, g2 63 rfl rfl, g1 63 rfl rfl]; exact y63
  have e64 : y4 64 = [] := by rw [g4 64 rfl, g3 64 rfl rfl, g2 64 rfl rfl, g1 64 rfl rfl]; exact y64
  have e61 : y4 61 = tr x.length := by rw [g4 61 rfl]; exact c61
  obtain ⟨M5, y5, b5, R5, _, _, f62, _, _, g5⟩ := Found.Pnp2391.pow_run x.length o0 x0 prog j (o + (15 + a))
    (fq5 prog o a j c hf) a _ y4 R4 e60 e61 d62 e63 e64
  rw [Nat.add_assoc] at R5
  obtain ⟨y6, r6, h62, g6⟩ := pl_run prog (o + (15 + a + 26 * j)) 62 c (fq6 prog o a j c hf) y5 _ f62
  have R6 := runs_seq _ _ _ _ _ _ _ _ _ R5 r6
  rw [Nat.add_assoc] at R6
  have e96 : y6 96 = Found.Pnp20.revApp w [] := by
    rw [g6 96 rfl, g5 96 rfl, g4 96 rfl, g3 96 rfl rfl, b96]
  have e90 : y6 90 = [] := by
    rw [g6 90 rfl, g5 90 rfl, g4 90 rfl, g3 90 rfl rfl, g2 90 rfl rfl, g1 90 rfl rfl]
    exact y90
  have LT := Found.Pnp2414.lt_run prog (o + (15 + a + 26 * j + c)) 4 (fq7 prog o a j c hf) o0 x0
    (Found.Pnp20.revApp w []) (a * x.length ^ j + c) _ y6 R6 e96 h62
  rw [Found.Pnp2417.len_W] at LT
  have hb1 : M1 <= N + 4 * x.length + 2 := b1
  rw [Found.Pnp2417.len_W] at b3
  have fin : forall M7 L, M7 <= M5 + c + L -> L <= 2 * w.length + 2 * (a * x.length ^ j + c) + 2 ->
      M7 + 1 <= N + wqB a j c x.length w.length := fun M7 L h7 hL =>
    wq_ar N M1 _ M3 _ M5 _ M7 x.length w.length a c _ L _ hb1 rfl b3 rfl b5 rfl h7 hL
  cases hb : Nat.ble w.length (a * x.length ^ j + c) with
  | true =>
    rw [hb] at LT
    obtain ⟨M7, z7, b7, R7, _, _, g7⟩ := LT
    have R8 := Found.Pnp2345.jmp_after prog _ o0 x0 _ z7 R7 _ (at_q0 prog o a j c hf)
    refine ⟨_, z7, fin M7 _ b7 ?_, R8, ?_⟩
    · exact Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.le.intro (show a * x.length ^ j + c + (a * x.length ^ j + c) = 2 * (a * x.length ^ j + c) by lib_nat)) _) 2
    · refine ⟨fun _ => ?_, fun h' => ?_⟩
      · rw [g7 90 rfl rfl]
        exact e90
      · rw [hb] at h'
        cases h'
  | false =>
    rw [hb] at LT
    obtain ⟨M7, z7, b7, R7⟩ := LT
    have R8 := Found.Pnp2345.push_after prog _ o0 x0 _ z7 R7 90 true (at_q1 prog o a j c hf)
    refine ⟨_, _, fin M7 _ b7 (Nat.add_le_add_right (Nat.le_add_left _ _) 2), R8, fun h' => ?_, fun _ => ?_⟩
    · rw [hb] at h'
      cases h'
    · rw [upd_same]
      exact ⟨_, rfl⟩

theorem wq_ok (a j c : Nat) (x w : List Bool) :
    Exists fun M => Exists fun z => M <= wqB a j c x.length w.length /\
      Runs (wq a j c) M 0 (inpR (enc x w)) (wq a j c).length z /\ Inside (wq a j c) M (Cfg.mk 0 (inpR (enc x w))) /\
      FlagOk a j c x w (z 90) := by
  have hf : Frag (wq a j c) 0 (wq a j c) := Found.Pnp59.frag_self _
  obtain ⟨M, z, b, R, fl⟩ := wq_run (wq a j c) 0 a j c hf x w 0 0 (inpR (enc x w)) (inpR (enc x w))
    (Found.Pnp2402.runs0 _ 0 _) (inpR_13 _) (inpR_other _ 40 rfl) (inpR_other _ 60 rfl) (inpR_other _ 61 rfl)
    (inpR_other _ 62 rfl) (inpR_other _ 63 rfl) (inpR_other _ 64 rfl) (inpR_other _ 90 rfl) (inpR_other _ 96 rfl)
  rw [Nat.zero_add, ← wq_len] at R
  obtain ⟨N', hN', R', hin⟩ := Found.Pnp2367.runs_inside (wq a j c) (wq_closed a j c) M _ z R
  rw [Nat.zero_add] at b
  exact ⟨N', z, Nat.le_trans hN' b, R', hin, fl⟩

end Found.Pnp2428

#print axioms Found.Pnp2428.wq_ar
#print axioms Found.Pnp2428.wq_run
#print axioms Found.Pnp2428.wq_ok
