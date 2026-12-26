/-
  T330 piece 2976. found/Pnp2976 -- cell 3, step C3-7 (s3, TL4b): lengths of machine state codes.
  okK m EM says that a frame holds expressions of code length at most EM and an argument of code length at most m;
  AllK and AllV say this for every frame and every value of a stack. Then each frame code has length at most
  KB = 4 EM + m + 14 (okK_len), and a state code is bounded by the numbers of frames and values (cS_len). One machine
  step adds at most two frames and one value (mstep_cnt), so after i steps there are at most |ks| + 2i frames and
  |vs| + i values (run_cnt).
    * okK, AllK, AllV, KB, okK_len, cKs_len, cVs_len, cS_len, Cnt, mstep_cnt, run_cnt.
  CIC dependence: none.
-/
import found.Pnp2975
namespace Found.Pnp2976
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf147 (tr_len)
open Found.Owf140 (enc_len)
open Found.Pnp2963
open Found.Pnp2964
open Found.Pnp2965

def okK (m EM : Nat) : K -> Prop
  | .ev e x => (cE e).length <= EM /\ (cV x).length <= m
  | .mk => True
  | .ah => True
  | .at => True
  | .br t f x => (cE t).length <= EM /\ (cE f).length <= EM /\ (cV x).length <= m
  | .cl i => i <= EM

def AllK (m EM : Nat) : List K -> Prop
  | [] => True
  | k :: ks => okK m EM k /\ AllK m EM ks

def AllV (m : Nat) : List V -> Prop
  | [] => True
  | v :: vs => (cV v).length <= m /\ AllV m vs

def KB (m EM : Nat) : Nat := 4 * EM + m + 14

theorem e_ev (a b : Nat) : 0 + 0 + 2 + (a + a + 2 + b) = a + a + b + 4 := by lib_nat
theorem e_kb (EM m : Nat) : 4 * EM + m + 14 = (EM + EM + m + 4) + (EM + EM + 10) := by lib_nat
theorem e_br (t f x : Nat) : 4 + 4 + 2 + (t + t + 2 + (f + f + 2 + x)) = t + t + f + f + x + 14 := by lib_nat
theorem e_kb2 (EM m : Nat) : 4 * EM + m + 14 = EM + EM + EM + EM + m + 14 := by lib_nat
theorem e_cl (i : Nat) : 5 + 5 + 2 + i = i + 12 := by lib_nat
theorem e_kb3 (EM m : Nat) : 4 * EM + m + 14 = (EM + 12) + (EM + EM + EM + m + 2) := by lib_nat
theorem e_kb4 (EM m : Nat) : 4 * EM + m + 14 = 14 + (4 * EM + m) := by lib_nat

theorem le14 (c EM m : Nat) (h : c <= 14) : c <= KB m EM := by
  unfold KB
  rw [e_kb4]
  exact Nat.le_trans h (Nat.le_add_right 14 _)

theorem okK_len (m EM : Nat) : forall k : K, okK m EM k -> (cK k).length <= KB m EM
  | .ev e x, h => by
    show (enc (tr 0) (enc (cE e) (cV x))).length <= 4 * EM + m + 14
    rw [enc_len, enc_len, tr_len, e_ev, e_kb]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h.1 h.1) h.2) 4) (Nat.le_add_right _ _)
  | .mk, _ => le14 _ EM m (by show (enc (tr 1) []).length <= 14; rw [enc_len, tr_len]; exact Nat.le_of_ble_eq_true rfl)
  | .ah, _ => le14 _ EM m (by show (enc (tr 2) []).length <= 14; rw [enc_len, tr_len]; exact Nat.le_of_ble_eq_true rfl)
  | .at, _ => le14 _ EM m (by show (enc (tr 3) []).length <= 14; rw [enc_len, tr_len]; exact Nat.le_of_ble_eq_true rfl)
  | .br t f x, h => by
    show (enc (tr 4) (enc (cE t) (enc (cE f) (cV x)))).length <= 4 * EM + m + 14
    rw [enc_len, enc_len, enc_len, tr_len, e_br, e_kb2]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.1 h.1) h.2.1) h.2.1) h.2.2) 14
  | .cl i, h => by
    show (enc (tr 5) (tr i)).length <= 4 * EM + m + 14
    rw [enc_len, tr_len, tr_len, e_cl, e_kb3]
    exact Nat.le_trans (Nat.add_le_add_right h 12) (Nat.le_add_right _ _)


theorem e_enc (a b A B : Nat) (ha : a <= A) (hb : b <= B) : a + a + 2 + b <= (A + A + 2) + B :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2) hb

theorem e_step (n C : Nat) : (C + n * C) = (n + 1) * C := by lib_nat

theorem cKs_len (m EM : Nat) : forall ks : List K, AllK m EM ks ->
    (cKs ks).length <= ks.length * (KB m EM + KB m EM + 2) + 2
  | [], _ => by
    show (enc [] []).length <= 0 * (KB m EM + KB m EM + 2) + 2
    rw [enc_len, Nat.zero_mul]
    exact Nat.le_refl _
  | k :: ks, h => by
    show (enc (cK k) (cKs ks)).length <= (ks.length + 1) * (KB m EM + KB m EM + 2) + 2
    rw [enc_len, ← e_step]
    exact Nat.le_trans (e_enc _ _ _ _ (okK_len m EM k h.1) (cKs_len m EM ks h.2)) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)

theorem cVs_len (m : Nat) : forall vs : List V, AllV m vs -> (cVs vs).length <= vs.length * (m + m + 2) + 2
  | [], _ => by
    show (enc [] []).length <= 0 * (m + m + 2) + 2
    rw [enc_len, Nat.zero_mul]
    exact Nat.le_refl _
  | v :: vs, h => by
    show (enc (cV v) (cVs vs)).length <= (vs.length + 1) * (m + m + 2) + 2
    rw [enc_len, ← e_step]
    exact Nat.le_trans (e_enc _ _ _ _ h.1 (cVs_len m vs h.2)) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)

/-- **a state code is bounded by its numbers of frames and values.** -/
theorem cS_len (m EM : Nat) (s : St) (hk : AllK m EM s.1) (hv : AllV m s.2) :
    (cS s).length <= (s.1.length * (KB m EM + KB m EM + 2) + 2) + (s.1.length * (KB m EM + KB m EM + 2) + 2) + 2
      + (s.2.length * (m + m + 2) + 2) := by
  show (enc (cKs s.1) (cVs s.2)).length <= _
  rw [enc_len]
  exact e_enc _ _ _ _ (cKs_len m EM s.1 hk) (cVs_len m s.2 hv)

def Cnt (s t : St) : Prop := t.1.length <= s.1.length + 2 /\ t.2.length <= s.2.length + 1

theorem le2 (n : Nat) : n <= n + 2 := Nat.le_add_right n 2
theorem le1 (n : Nat) : n <= n + 1 := Nat.le_add_right n 1
theorem s_le2 (n : Nat) : n + 1 <= n + 1 + 2 := Nat.le_add_right _ 2
theorem p1_le (n : Nat) : n + 1 <= n + 1 + 1 := Nat.le_add_right _ 1
theorem p3_le (n : Nat) : n + 1 + 1 + 1 <= n + 1 + 2 := Nat.le_refl _
theorem p2_le (n : Nat) : n + 1 + 1 <= n + 1 + 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right n 1))
theorem m1_le (n : Nat) : n <= n + 1 + 2 := Nat.le_trans (Nat.le_add_right n 1) (s_le2 n)
theorem v2_le (n : Nat) : n + 1 <= n + 1 + 1 + 1 := Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ 1)

/-- **one machine step adds at most two frames and one value.** -/
theorem mstep_cnt (P : List E) : forall s : St, Cnt s (mstep P s)
  | ([], _) => ⟨Nat.zero_le _, le1 _⟩
  | (.ev .x _ :: ks, _) => ⟨Nat.le_trans (Nat.le_add_right _ 1) (s_le2 ks.length), Nat.le_refl _⟩
  | (.ev .nl _ :: ks, _vs) => ⟨Nat.le_trans (Nat.le_add_right _ 1) (s_le2 ks.length), Nat.le_refl _⟩
  | (.ev (.cn _ _) _ :: ks, _vs) => ⟨p3_le ks.length, le1 _⟩
  | (.ev (.hd _) _ :: ks, _vs) => ⟨p2_le ks.length, le1 _⟩
  | (.ev (.tl _) _ :: ks, _vs) => ⟨p2_le ks.length, le1 _⟩
  | (.ev (.ifn _ _ _) _ :: ks, _vs) => ⟨p2_le ks.length, le1 _⟩
  | (.ev (.call _ _) _ :: ks, _vs) => ⟨p2_le ks.length, le1 _⟩
  | (.mk :: _ks, []) => ⟨le2 _, le1 _⟩
  | (.mk :: _ks, [_]) => ⟨le2 _, le1 _⟩
  | (.mk :: ks, _ :: _ :: vs) => ⟨m1_le ks.length, v2_le vs.length⟩
  | (.ah :: _ks, []) => ⟨le2 _, le1 _⟩
  | (.ah :: ks, _ :: _vs) => ⟨m1_le ks.length, le1 _⟩
  | (.at :: _ks, []) => ⟨le2 _, le1 _⟩
  | (.at :: ks, _ :: _vs) => ⟨m1_le ks.length, le1 _⟩
  | (.br _ _ _ :: _ks, []) => ⟨le2 _, le1 _⟩
  | (.br _ _ _ :: ks, .nil :: _vs) => ⟨s_le2 ks.length, Nat.le_trans (Nat.le_add_right _ 1) (le1 _)⟩
  | (.br _ _ _ :: ks, .cons _ _ :: _vs) => ⟨s_le2 ks.length, Nat.le_trans (Nat.le_add_right _ 1) (le1 _)⟩
  | (.cl _ :: _ks, []) => ⟨le2 _, le1 _⟩
  | (.cl _ :: ks, _ :: _vs) => ⟨s_le2 ks.length, Nat.le_trans (Nat.le_add_right _ 1) (le1 _)⟩

theorem e_run (a i : Nat) : a + 2 * i + 2 = a + 2 * (i + 1) := by lib_nat
theorem e_run1 (a i : Nat) : a + i + 1 = a + (i + 1) := by lib_nat

/-- **after i steps there are at most |ks| + 2i frames and |vs| + i values.** -/
theorem run_cnt (P : List E) : forall (i : Nat) (s : St),
    (run P i s).1.length <= s.1.length + 2 * i /\ (run P i s).2.length <= s.2.length + i
  | 0, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | i + 1, s => by
    have ih := run_cnt P i (mstep P s)
    have hc := mstep_cnt P s
    refine ⟨?_, ?_⟩
    · show (run P i (mstep P s)).1.length <= s.1.length + 2 * (i + 1)
      rw [← e_run]
      exact Nat.le_trans ih.1 (by
        rw [Nat.add_right_comm]
        exact Nat.add_le_add_right hc.1 (2 * i))
    · show (run P i (mstep P s)).2.length <= s.2.length + (i + 1)
      rw [← e_run1]
      exact Nat.le_trans ih.2 (by
        rw [Nat.add_right_comm]
        exact Nat.add_le_add_right hc.2 i)

end Found.Pnp2976

#print axioms Found.Pnp2976.e_ev
#print axioms Found.Pnp2976.e_kb
#print axioms Found.Pnp2976.e_br
#print axioms Found.Pnp2976.e_kb2
#print axioms Found.Pnp2976.e_cl
#print axioms Found.Pnp2976.e_kb3
#print axioms Found.Pnp2976.e_kb4
#print axioms Found.Pnp2976.le14
#print axioms Found.Pnp2976.okK_len
#print axioms Found.Pnp2976.e_enc
#print axioms Found.Pnp2976.e_step
#print axioms Found.Pnp2976.cKs_len
#print axioms Found.Pnp2976.cVs_len
#print axioms Found.Pnp2976.cS_len
#print axioms Found.Pnp2976.le2
#print axioms Found.Pnp2976.le1
#print axioms Found.Pnp2976.s_le2
#print axioms Found.Pnp2976.p1_le
#print axioms Found.Pnp2976.p3_le
#print axioms Found.Pnp2976.p2_le
#print axioms Found.Pnp2976.m1_le
#print axioms Found.Pnp2976.v2_le
#print axioms Found.Pnp2976.mstep_cnt
#print axioms Found.Pnp2976.e_run
#print axioms Found.Pnp2976.e_run1
#print axioms Found.Pnp2976.run_cnt
