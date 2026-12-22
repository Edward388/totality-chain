/-
  T330 piece 2427. found/Pnp2427 -- the witness length check, layout (cell 3, step (S0')).

  The diagonal argument needs a verifier that rejects witnesses longer than its bound a |x|^j + c. wq a j c reads
  enc x w (register 13): it splits off x (Pnp71.unencP), moves w to 96, writes |x| in unary to 61 (trP), pushes a
  trues to 62, multiplies by |x| j times (Pnp2391.powP), pushes c more trues, and compares |w| with 62 (Pnp2414.ltP);
  a witness that is too long sets the flag register 90. pow_tight is the power cost bound of degree j:
  powB j r n <= j * (12 * r * (n + 1)^j + 4). This piece gives the layout: tr_run, pl_run, the fragments, the end
  lookups and closedness (wq_closed).
    * pt_ar, pow_tight, trP, tr_run, pushL, pl_nth, pl_len, pl_closed, pl_run, ins_nil, frag_last, W1, W2, W3, W4,
      W5, W6, W7, Lq, wq, w6_len, w7_len, wq_len, fq1, fq2, fq3, fq4, fq5, fq6, fq7, at_q0, at_q1, wq_closed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2426
import lib.Semi

namespace Found.Pnp2427

set_option autoImplicit false

open Found.Pnp20 (Ins nthI upd upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp71 (unencP)
open Found.Pnp2343 (mvallP)
open Found.Pnp2367 (closedB)
open Found.Pnp2391 (powP powB)
open Found.Pnp2398 (len_appG len_mapG pow_len frag_mid2)
open Found.Pnp2404 (closed_app closed_mono closed_shift pow_closed)
open Found.Pnp2414 (ltP)

theorem pt_ar (r n k P I : Nat) (hI : I <= k * (12 * (r * n) * P + 4)) (hn : n + 1 <= P * (n + 1)) :
    r * (7 * n + 12) + 4 + I <= (k + 1) * (12 * r * (P * (n + 1)) + 4) := by
  have a1 : r * (7 * n + 12) <= 12 * r * (P * (n + 1)) := by
    have e : r * (7 * n + 12) + r * (5 * n) = 12 * r * (n + 1) := by lib_nat
    exact Nat.le_trans (Nat.le.intro e) (Nat.mul_le_mul_left _ hn)
  have a2 : 12 * (r * n) * P <= 12 * r * (P * (n + 1)) := by
    have e : 12 * (r * n) * P + 12 * r * P = 12 * r * (P * (n + 1)) := by lib_nat
    exact Nat.le.intro e
  have a3 : I <= k * (12 * r * (P * (n + 1)) + 4) :=
    Nat.le_trans hI (Nat.mul_le_mul_left k (Nat.add_le_add_right a2 4))
  have s := Nat.add_le_add (Nat.add_le_add_right a1 4) a3
  have e : 12 * r * (P * (n + 1)) + 4 + k * (12 * r * (P * (n + 1)) + 4) = (k + 1) * (12 * r * (P * (n + 1)) + 4) := by
    lib_nat
  rw [e] at s
  exact s

theorem pow_tight (n : Nat) : forall (k r : Nat), powB k r n <= k * (12 * r * (n + 1) ^ k + 4)
  | 0, _ => Nat.zero_le _
  | k + 1, r => by
    show r * (7 * n + 12) + 4 + powB k (r * n) n <= (k + 1) * (12 * r * ((n + 1) ^ k * (n + 1)) + 4)
    refine pt_ar r n k _ _ (pow_tight n k (r * n)) ?_
    have h := Found.Pnp2403.pow_ge n k
    exact h

def trP (A B : Nat) : List Ins := [Ins.pop A 3 1 1, Ins.push B true, Ins.jmp 0]

theorem tr_run (prog : List Ins) (o A B : Nat) (hf : Frag prog o (trP A B)) (hAB : Nat.beq A B = false)
    (hBA : Nat.beq B A = false) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (l x : List Bool) (N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y -> y A = l -> y B = x ->
    Exists fun M => Exists fun z => M <= N + (3 * l.length + 1) /\ Runs prog M o0 x0 (o + 3) z /\ z A = [] /\
      z B = tr l.length ++ x /\ (forall j, Nat.beq j B = false -> Nat.beq j A = false -> z j = y j)
  | [], x, N, y, h, yA, yB => by
    have r := runs_seq _ _ _ _ _ _ _ _ _ h
      (Found.Pnp70.run1_pop_nil prog o A (o + 3) (o + 1) (o + 1) (hf 0 _ rfl) y yA)
    exact Exists.intro _ (Exists.intro y (And.intro (Nat.le_refl _) (And.intro r (And.intro yA
      (And.intro yB (fun _ _ _ => rfl))))))
  | b :: l, x, N, y, h, yA, yB => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 o y h A (o + 3) (o + 1) (o + 1) (hf 0 _ rfl) b l yA
    have e1 : Found.Pnp70.bsel b (o + 1) (o + 1) = o + 1 := by cases b <;> rfl
    rw [e1] at r1
    have r2 := Found.Pnp2345.push_after prog _ o0 x0 (o + 1) _ r1 B true (hf 1 _ rfl)
    have r3 := Found.Pnp2345.jmp_after prog _ o0 x0 (o + 1 + 1) _ r2 o (hf 2 _ rfl)
    obtain ⟨M, z, bz, rz, zA, zB, fz⟩ := tr_run prog o A B hf hAB hBA o0 x0 l (true :: x) _ _ r3
      (by rw [upd_other _ B A _ hAB, upd_same]) (by rw [upd_same, upd_other _ A B _ hBA, yB])
    refine Exists.intro M (Exists.intro z (And.intro ?_ (And.intro rz (And.intro zA (And.intro ?_ ?_)))))
    · have e : N + 1 + 1 + 1 + (3 * l.length + 1) = N + (3 * (b :: l).length + 1) := by
        show N + 1 + 1 + 1 + (3 * l.length + 1) = N + (3 * (l.length + 1) + 1)
        lib_nat
      rw [← e]
      exact bz
    · rw [zB]
      exact Found.Pnp2412.tr_cons l.length x
    · intro j hjB hjA
      rw [fz j hjB hjA, upd_other _ B j _ hjB, upd_other _ A j _ hjA]

def pushL (D : Nat) : Nat -> List Ins
  | 0 => []
  | k + 1 => Ins.push D true :: pushL D k

theorem pl_nth (D : Nat) : forall (k i : Nat), i < k -> nthI (pushL D k) i = some (Ins.push D true)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, h => pl_nth D k i (Nat.lt_of_succ_lt_succ h)

theorem pl_len (D : Nat) : forall k : Nat, (pushL D k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (pl_len D k)

theorem pl_closed (D n s : Nat) : forall k : Nat, closedB n ((pushL D k).map (shift s)) = true
  | 0 => rfl
  | k + 1 => pl_closed D n s k

theorem pl_run (prog : List Ins) (o D k : Nat) (hf : Frag prog o (pushL D k)) (x : Nat -> List Bool) (j : Nat)
    (hx : x D = tr j) :
    Exists fun y => Runs prog k o x (o + k) y /\ y D = tr (j + k) /\ (forall i, Nat.beq i D = false -> y i = x i) :=
  Found.Pnp2369.pushes_run prog D k o j x (fun i hi => hf i _ (pl_nth D k i hi)) hx

theorem ins_nil : forall l : List Ins, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (ins_nil l)

theorem frag_last (prog : List Ins) (o a : Nat) (pre S : List Ins) (hf : Frag prog o (pre ++ S.map (shift a)))
    (hl : pre.length = a) : Frag prog (o + a) S := by
  rw [← ins_nil (S.map (shift a))] at hf
  exact frag_mid2 prog o a pre S [] hf hl

def W1 : List Ins := unencP 13 40
def W2 : List Ins := W1 ++ (mvallP 13 96).map (shift 7)
def W3 : List Ins := W2 ++ (trP 40 61).map (shift 12)
def W4 (a : Nat) : List Ins := W3 ++ (pushL 62 a).map (shift 15)
def W5 (a j : Nat) : List Ins := W4 a ++ (powP j).map (shift (15 + a))
def W6 (a j c : Nat) : List Ins := W5 a j ++ (pushL 62 c).map (shift (15 + a + 26 * j))
def W7 (a j c : Nat) : List Ins := W6 a j c ++ (ltP 4).map (shift (15 + a + 26 * j + c))
def Lq (a j c : Nat) : Nat := 15 + a + 26 * j + c + 3
def wq (a j c : Nat) : List Ins := W7 a j c ++ [Ins.jmp (Lq a j c + 2), Ins.push 90 true]

theorem w4_len (a : Nat) : (W4 a).length = 15 + a := by
  show (W3 ++ (pushL 62 a).map (shift 15)).length = 15 + a
  rw [len_appG, len_mapG, pl_len]
  rfl

theorem w5_len (a j : Nat) : (W5 a j).length = 15 + a + 26 * j := by
  show (W4 a ++ (powP j).map (shift (15 + a))).length = _
  rw [len_appG, len_mapG, pow_len, w4_len]

theorem w6_len (a j c : Nat) : (W6 a j c).length = 15 + a + 26 * j + c := by
  show (W5 a j ++ (pushL 62 c).map (shift (15 + a + 26 * j))).length = _
  rw [len_appG, len_mapG, pl_len, w5_len]

theorem w7_len (a j c : Nat) : (W7 a j c).length = Lq a j c := by
  show (W6 a j c ++ (ltP 4).map (shift (15 + a + 26 * j + c))).length = _
  rw [len_appG, len_mapG, w6_len]
  rfl

theorem wq_len (a j c : Nat) : (wq a j c).length = Lq a j c + 2 := by
  show (W7 a j c ++ [Ins.jmp (Lq a j c + 2), Ins.push 90 true]).length = _
  rw [len_appG, w7_len]
  rfl

section
variable (prog : List Ins) (o a j c : Nat) (hf : Frag prog o (wq a j c))
include hf

theorem f7 : Frag prog o (W7 a j c) := Found.Pnp2347.frag_pre prog o _ _ hf
theorem f6 : Frag prog o (W6 a j c) := Found.Pnp2347.frag_pre prog o _ _ (f7 prog o a j c hf)
theorem f5 : Frag prog o (W5 a j) := Found.Pnp2347.frag_pre prog o _ _ (f6 prog o a j c hf)
theorem f4 : Frag prog o (W4 a) := Found.Pnp2347.frag_pre prog o _ _ (f5 prog o a j c hf)
theorem f3 : Frag prog o W3 := Found.Pnp2347.frag_pre prog o _ _ (f4 prog o a j c hf)
theorem f2 : Frag prog o W2 := Found.Pnp2347.frag_pre prog o _ _ (f3 prog o a j c hf)

theorem fq1 : Frag prog o (unencP 13 40) := Found.Pnp2347.frag_pre prog o _ _ (f2 prog o a j c hf)
theorem fq2 : Frag prog (o + 7) (mvallP 13 96) := frag_last prog o 7 W1 _ (f2 prog o a j c hf) rfl
theorem fq3 : Frag prog (o + 12) (trP 40 61) := frag_last prog o 12 W2 _ (f3 prog o a j c hf) rfl
theorem fq4 : Frag prog (o + 15) (pushL 62 a) := frag_last prog o 15 W3 _ (f4 prog o a j c hf) rfl
theorem fq5 : Frag prog (o + (15 + a)) (powP j) := frag_last prog o _ (W4 a) _ (f5 prog o a j c hf) (w4_len a)
theorem fq6 : Frag prog (o + (15 + a + 26 * j)) (pushL 62 c) :=
  frag_last prog o _ (W5 a j) _ (f6 prog o a j c hf) (w5_len a j)
theorem fq7 : Frag prog (o + (15 + a + 26 * j + c)) (ltP 4) :=
  frag_last prog o _ (W6 a j c) _ (f7 prog o a j c hf) (w6_len a j c)

theorem at_q0 : nthI prog (o + Lq a j c) = some (Ins.jmp (o + (Lq a j c + 2))) := by
  have e : nthI (wq a j c) (Lq a j c) = some (Ins.jmp (Lq a j c + 2)) := by
    have h := Found.Pnp2342.nthI_app_right [Ins.jmp (Lq a j c + 2), Ins.push 90 true] 0 (W7 a j c)
    rw [w7_len, Nat.add_zero] at h
    exact h
  exact hf _ _ e

theorem at_q1 : nthI prog (o + (Lq a j c + 1)) = some (Ins.push 90 true) := by
  have e : nthI (wq a j c) (Lq a j c + 1) = some (Ins.push 90 true) := by
    have h := Found.Pnp2342.nthI_app_right [Ins.jmp (Lq a j c + 2), Ins.push 90 true] 1 (W7 a j c)
    rw [w7_len] at h
    exact h
  exact hf _ _ e

end

theorem wq_closed (a j c : Nat) : closedB (wq a j c).length (wq a j c) = true := by
  rw [wq_len]
  have hA : 15 + a + 26 * j <= Lq a j c + 2 :=
    Nat.le.intro (show 15 + a + 26 * j + (c + 5) = 15 + a + 26 * j + c + 3 + 2 by lib_nat)
  have hL : 15 <= Lq a j c + 2 := Nat.le_trans (Nat.le_trans (Nat.le_add_right 15 a) (Nat.le_add_right _ _)) hA
  have t : closedB (Lq a j c + 2) [Ins.jmp (Lq a j c + 2), Ins.push 90 true] =
      (Nat.ble (Lq a j c + 2) (Lq a j c + 2) && true) := rfl
  have t' : closedB (Lq a j c + 2) [Ins.jmp (Lq a j c + 2), Ins.push 90 true] = true := by
    rw [t, Found.Pnp2404.le_ble _ _ (Nat.le_refl _)]
    rfl
  have c7 : closedB (Lq a j c + 2) ((ltP 4).map (shift (15 + a + 26 * j + c))) = true :=
    closed_mono _ _ (Nat.le_succ _) _ (closed_shift 4 _ (ltP 4) rfl)
  have c6 := pl_closed 62 (Lq a j c + 2) (15 + a + 26 * j) c
  have c5 : closedB (Lq a j c + 2) ((powP j).map (shift (15 + a))) = true :=
    closed_mono _ _ hA _ (closed_shift _ (15 + a) _ (pow_closed j))
  have c4 := pl_closed 62 (Lq a j c + 2) 15 a
  have c1 : closedB (Lq a j c + 2) W3 = true := closed_mono 15 _ hL _ rfl
  exact closed_app _ _ t' _ (closed_app _ _ c7 _ (closed_app _ _ c6 _ (closed_app _ _ c5 _ (closed_app _ _ c4 _ c1))))

end Found.Pnp2427

#print axioms Found.Pnp2427.pt_ar
#print axioms Found.Pnp2427.pow_tight
#print axioms Found.Pnp2427.tr_run
#print axioms Found.Pnp2427.pl_nth
#print axioms Found.Pnp2427.pl_len
#print axioms Found.Pnp2427.pl_closed
#print axioms Found.Pnp2427.pl_run
#print axioms Found.Pnp2427.ins_nil
#print axioms Found.Pnp2427.frag_last
#print axioms Found.Pnp2427.w4_len
#print axioms Found.Pnp2427.w5_len
#print axioms Found.Pnp2427.w6_len
#print axioms Found.Pnp2427.w7_len
#print axioms Found.Pnp2427.wq_len
#print axioms Found.Pnp2427.f7
#print axioms Found.Pnp2427.f6
#print axioms Found.Pnp2427.f5
#print axioms Found.Pnp2427.f4
#print axioms Found.Pnp2427.f3
#print axioms Found.Pnp2427.f2
#print axioms Found.Pnp2427.fq1
#print axioms Found.Pnp2427.fq2
#print axioms Found.Pnp2427.fq3
#print axioms Found.Pnp2427.fq4
#print axioms Found.Pnp2427.fq5
#print axioms Found.Pnp2427.fq6
#print axioms Found.Pnp2427.fq7
#print axioms Found.Pnp2427.at_q0
#print axioms Found.Pnp2427.at_q1
#print axioms Found.Pnp2427.wq_closed
