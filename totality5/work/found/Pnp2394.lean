/-
  T330 piece 2394. found/Pnp2394 -- taking the program code out of the diagonal input (cell 3, step (S0')).

  The diagonal input has the form z = 1^a 0 c' with the code c in the first a bits of c'. takeN a t takes the first a
  bits of t; takeR z reads the header with readU and takes. take_enc: takeR (unC |c| ++ (c ++ r)) = some c.
  takeP xB (16 instructions) does this on registers: the header 1s of 73 go to the counter 77, then one bit of 73 per
  1 of 77 goes to 78, and MVALL 78 -> 46 puts c in 46. take_run: started with 73 = z and 46, 77, 78 empty, it follows
  takeR exactly -- none goes to o + xB, and some c ends at o + 16 with 46 = c and 77, 78 empty -- within 10|z| + 4
  steps.
    * takeN, takeR, takeN_app, take_enc, takeN_len, hdr_loop, mv_loop, takeP, take_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2393
import lib.Semi

namespace Found.Pnp2394

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp238 (unC)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2345 (pop_after push_after jmp_after)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2352 (rev_rev)
open Found.Pnp2360 (app_nil2)
open Found.Pnp2377 (mv_step push_step)
open Found.Pnp2380 (readU bindU bindU_un readU_sound)
open Found.Pnp2385 (bindU_of bindU_none)
open Found.Pnp2389 (len_rev)

def takeN : Nat -> List Bool -> Option (List Bool)
  | 0, _ => some []
  | _ + 1, [] => none
  | a + 1, b :: t => match takeN a t with
    | none => none
    | some c => some (b :: c)

def takeR (z : List Bool) : Option (List Bool) := bindU z (fun a t => takeN a t)

theorem takeN_app (r : List Bool) : forall c : List Bool, takeN c.length (c ++ r) = some c
  | [] => rfl
  | b :: c => by
    show (match takeN c.length (c ++ r) with
      | none => none
      | some c' => some (b :: c')) = some (b :: c)
    rw [takeN_app r c]

theorem take_enc (c r : List Bool) : takeR (unC c.length ++ (c ++ r)) = some c :=
  (bindU_un c.length (c ++ r) _).trans (takeN_app r c)

theorem takeN_len : forall (a : Nat) (t c : List Bool), takeN a t = some c -> c.length = a
  | 0, _, c, h => by
    cases h
    rfl
  | _ + 1, [], _, h => by cases h
  | a + 1, b :: t, c, h => by
    have h' : (match takeN a t with
      | none => none
      | some c' => some (b :: c')) = some c := h
    cases ht : takeN a t with
    | none =>
      rw [ht] at h'
      cases h'
    | some c' =>
      rw [ht] at h'
      cases h'
      show c'.length + 1 = a + 1
      rw [takeN_len a t c' ht]

def takeP (xB : Nat) : List Ins :=
  [.pop 73 15 3 1, .push 77 true, .jmp 0, .pop 77 9 4 4, .pop 73 15 5 7, .push 78 false, .jmp 3, .push 78 true,
    .jmp 3] ++ ((mvallP 78 46).map (shift 9) ++ [Ins.jmp 16, Ins.jmp xB])

theorem hdr_loop (prog : List Ins) (o xB : Nat) (hf : Frag prog o (takeP xB)) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (z : List Bool) (a N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y -> y 73 = z -> y 77 = tr a ->
    match readU z with
    | none => Exists fun M => Exists fun y' => M <= N + 3 * z.length + 1 /\ Runs prog M o0 x0 (o + 15) y'
    | some (k, t) => Exists fun M => Exists fun y' => M <= N + 3 * z.length + 1 /\ Runs prog M o0 x0 (o + 3) y' /\
        y' 73 = t /\ y' 77 = tr (a + k) /\ (forall j, Nat.beq j 73 = false -> Nat.beq j 77 = false -> y' j = y j)
  | [], a, N, y, h, y73, _ =>
    Exists.intro (N + 1) (Exists.intro y (And.intro (Nat.le_refl _)
      (runs_seq _ _ _ _ _ _ _ _ _ h (Found.Pnp70.run1_pop_nil prog o 73 (o + 15) (o + 3) (o + 1) (hf 0 _ rfl) y y73))))
  | false :: t, a, N, y, h, y73, y77 => by
    have r1 := pop_after prog N o0 x0 o y h 73 (o + 15) (o + 3) (o + 1) (hf 0 _ rfl) false t y73
    refine Exists.intro (N + 1) (Exists.intro _ (And.intro ?_ (And.intro r1 (And.intro (upd_same _ _ _)
      (And.intro ?_ ?_)))))
    · have e : N + 3 * (t.length + 1) + 1 = N + 1 + (3 * t.length + 3) := by lib_nat
      show N + 1 <= N + 3 * (t.length + 1) + 1
      rw [e]
      exact Nat.le_add_right _ _
    · rw [upd_other _ 73 77 _ rfl, y77]
      rfl
    · intro j p _
      rw [upd_other _ 73 j _ p]
  | true :: t, a, N, y, h, y73, y77 => by
    have r1 := pop_after prog N o0 x0 o y h 73 (o + 15) (o + 3) (o + 1) (hf 0 _ rfl) true t y73
    obtain ⟨y2, r2, a77, f2⟩ := push_step prog _ o0 x0 (o + 1) _ r1 77 true (hf 1 _ rfl)
    have r3 := jmp_after prog _ o0 x0 _ y2 r2 (o + 0) (hf 2 _ rfl)
    have z73 : y2 73 = t := by rw [f2 73 rfl, upd_same]
    have z77 : y2 77 = tr (a + 1) := by rw [a77, upd_other _ 73 77 _ rfl, y77]; rfl
    have ih := hdr_loop prog o xB hf o0 x0 t (a + 1) _ y2 r3 z73 z77
    have bnd : forall M, M <= N + 1 + 1 + 1 + 3 * t.length + 1 -> M <= N + 3 * (t.length + 1) + 1 := by
      intro M hM
      have e : N + 3 * (t.length + 1) + 1 = N + 1 + 1 + 1 + 3 * t.length + 1 := by lib_nat
      rw [e]
      exact hM
    show match (match readU t with
      | none => none
      | some (k, s) => some (k + 1, s)) with
      | none => Exists fun M => Exists fun y' => M <= N + 3 * (t.length + 1) + 1 /\ Runs prog M o0 x0 (o + 15) y'
      | some (k, t') => Exists fun M => Exists fun y' => M <= N + 3 * (t.length + 1) + 1 /\
          Runs prog M o0 x0 (o + 3) y' /\ y' 73 = t' /\ y' 77 = tr (a + k) /\
          (forall j, Nat.beq j 73 = false -> Nat.beq j 77 = false -> y' j = y j)
    cases hr : readU t with
    | none =>
      rw [hr] at ih
      obtain ⟨M, y', bM, rM⟩ := ih
      exact Exists.intro M (Exists.intro y' (And.intro (bnd M bM) rM))
    | some v =>
      cases v with
      | mk k t' =>
      rw [hr] at ih
      obtain ⟨M, y', bM, rM, c73, c77, fz⟩ := ih
      refine Exists.intro M (Exists.intro y' (And.intro (bnd M bM) (And.intro rM (And.intro c73 (And.intro ?_ ?_)))))
      · rw [c77]
        have e : a + 1 + k = a + (k + 1) := by lib_nat
        rw [e]
      · intro j p q
        rw [fz j p q, f2 j q, upd_other _ 73 j _ p]

theorem mv_loop (prog : List Ins) (o xB : Nat) (hf : Frag prog o (takeP xB)) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (a : Nat) (t w : List Bool) (N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 (o + 3) y -> y 77 = tr a ->
    y 73 = t -> y 78 = w ->
    match takeN a t with
    | none => Exists fun M => Exists fun y' => M <= N + 4 * a + 2 /\ Runs prog M o0 x0 (o + 15) y'
    | some c => Exists fun M => Exists fun y' => M <= N + 4 * a + 1 /\ Runs prog M o0 x0 (o + 9) y' /\
        y' 77 = [] /\ y' 78 = revApp c w /\
        (forall j, Nat.beq j 73 = false -> Nat.beq j 77 = false -> Nat.beq j 78 = false -> y' j = y j)
  | 0, t, w, N, y, h, y77, _, y78 =>
    Exists.intro (N + 1) (Exists.intro y (And.intro (Nat.le_refl _) (And.intro
      (runs_seq _ _ _ _ _ _ _ _ _ h (Found.Pnp70.run1_pop_nil prog (o + 3) 77 (o + 9) (o + 4) (o + 4) (hf 3 _ rfl) y y77))
      (And.intro y77 (And.intro y78 (fun _ _ _ _ => rfl))))))
  | a + 1, [], w, N, y, h, y77, y73, _ => by
    have r1 := pop_after prog N o0 x0 (o + 3) y h 77 (o + 9) (o + 4) (o + 4) (hf 3 _ rfl) true (tr a) y77
    have z73 : upd y 77 (tr a) 73 = [] := by rw [upd_other _ 77 73 _ rfl, y73]
    have r2 := runs_seq _ _ _ _ _ _ _ _ _ r1
      (Found.Pnp70.run1_pop_nil prog (o + 4) 73 (o + 15) (o + 5) (o + 7) (hf 4 _ rfl) _ z73)
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ r2))
    have e : N + 4 * (a + 1) + 2 = N + 1 + 1 + (4 * a + 4) := by lib_nat
    show N + 1 + 1 <= N + 4 * (a + 1) + 2
    rw [e]
    exact Nat.le_add_right _ _
  | a + 1, b :: t, w, N, y, h, y77, y73, y78 => by
    have r1 := pop_after prog N o0 x0 (o + 3) y h 77 (o + 9) (o + 4) (o + 4) (hf 3 _ rfl) true (tr a) y77
    have z73 : upd y 77 (tr a) 73 = b :: t := by rw [upd_other _ 77 73 _ rfl, y73]
    have r2 := pop_after prog _ o0 x0 (o + 4) _ r1 73 (o + 15) (o + 5) (o + 7) (hf 4 _ rfl) b t z73
    have hstep : Exists fun y2 => Runs prog (N + 1 + 1 + 1 + 1) o0 x0 (o + 3) y2 /\ y2 77 = tr a /\ y2 73 = t /\
        y2 78 = b :: w /\ (forall j, Nat.beq j 73 = false -> Nat.beq j 77 = false -> Nat.beq j 78 = false -> y2 j = y j) := by
      cases b with
      | false =>
        have r3 := push_after prog _ o0 x0 _ _ r2 78 false (hf 5 _ rfl)
        have r4 := jmp_after prog _ o0 x0 _ _ r3 (o + 3) (hf 6 _ rfl)
        refine Exists.intro _ (And.intro r4 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
        · rw [upd_other _ 78 77 _ rfl, upd_other _ 73 77 _ rfl, upd_same]
        · rw [upd_other _ 78 73 _ rfl, upd_same]
        · rw [upd_same, upd_other _ 73 78 _ rfl, upd_other _ 77 78 _ rfl, y78]
        · intro j p q r
          rw [upd_other _ 78 j _ r, upd_other _ 73 j _ p, upd_other _ 77 j _ q]
      | true =>
        have r3 := push_after prog _ o0 x0 _ _ r2 78 true (hf 7 _ rfl)
        have r4 := jmp_after prog _ o0 x0 _ _ r3 (o + 3) (hf 8 _ rfl)
        refine Exists.intro _ (And.intro r4 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
        · rw [upd_other _ 78 77 _ rfl, upd_other _ 73 77 _ rfl, upd_same]
        · rw [upd_other _ 78 73 _ rfl, upd_same]
        · rw [upd_same, upd_other _ 73 78 _ rfl, upd_other _ 77 78 _ rfl, y78]
        · intro j p q r
          rw [upd_other _ 78 j _ r, upd_other _ 73 j _ p, upd_other _ 77 j _ q]
    obtain ⟨y2, r4, b77, b73, b78, f2⟩ := hstep
    have ih := mv_loop prog o xB hf o0 x0 a t (b :: w) _ y2 r4 b77 b73 b78
    show match (match takeN a t with
      | none => none
      | some c => some (b :: c)) with
      | none => Exists fun M => Exists fun y' => M <= N + 4 * (a + 1) + 2 /\ Runs prog M o0 x0 (o + 15) y'
      | some c => Exists fun M => Exists fun y' => M <= N + 4 * (a + 1) + 1 /\ Runs prog M o0 x0 (o + 9) y' /\
          y' 77 = [] /\ y' 78 = revApp c w /\
          (forall j, Nat.beq j 73 = false -> Nat.beq j 77 = false -> Nat.beq j 78 = false -> y' j = y j)
    have e1 : N + 4 * (a + 1) + 1 = N + 1 + 1 + 1 + 1 + 4 * a + 1 := by lib_nat
    have e2 : N + 4 * (a + 1) + 2 = N + 1 + 1 + 1 + 1 + 4 * a + 2 := by lib_nat
    cases ht : takeN a t with
    | none =>
      rw [ht] at ih
      obtain ⟨M, y', bM, rM⟩ := ih
      exact Exists.intro M (Exists.intro y' (And.intro (by rw [e2]; exact bM) rM))
    | some c =>
      rw [ht] at ih
      obtain ⟨M, y', bM, rM, c77, c78, fz⟩ := ih
      exact Exists.intro M (Exists.intro y' (And.intro (by rw [e1]; exact bM) (And.intro rM (And.intro c77
        (And.intro c78 (fun j p q r => (fz j p q r).trans (f2 j p q r)))))))

theorem take_run (prog : List Ins) (o xB : Nat) (hf : Frag prog o (takeP xB)) (z : List Bool) (N o0 : Nat)
    (x0 y : Nat -> List Bool) (h : Runs prog N o0 x0 o y) (y73 : y 73 = z) (y46 : y 46 = []) (y77 : y 77 = [])
    (y78 : y 78 = []) :
    match takeR z with
    | none => Exists fun M => Exists fun y' => M <= N + 10 * z.length + 4 /\ Runs prog M o0 x0 (o + xB) y'
    | some c => Exists fun M => Exists fun y' => M <= N + 10 * z.length + 4 /\ Runs prog M o0 x0 (o + 16) y' /\
        y' 46 = c /\ y' 77 = [] /\ y' 78 = [] /\ (forall j, memN j [46, 73, 77, 78] = false -> y' j = y j) := by
  have fm : Frag prog (o + 9) (mvallP 78 46) :=
    frag_mid prog o [Ins.pop 73 15 3 1, Ins.push 77 true, Ins.jmp 0, Ins.pop 77 9 4 4, Ins.pop 73 15 5 7,
      Ins.push 78 false, Ins.jmp 3, Ins.push 78 true, Ins.jmp 3] (mvallP 78 46) _ hf
  have hd := hdr_loop prog o xB hf o0 x0 z 0 N y h y73 y77
  cases hr : readU z with
  | none =>
    rw [hr] at hd
    obtain ⟨M, y', bM, rM⟩ := hd
    have r2 := jmp_after prog M o0 x0 _ y' rM (o + xB) (hf 15 _ rfl)
    have et : takeR z = none := bindU_none z _ hr
    rw [et]
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ r2))
    have e : N + 10 * z.length + 4 = N + 3 * z.length + 1 + 1 + (7 * z.length + 2) := by lib_nat
    rw [e]
    exact Nat.le_trans (Nat.add_le_add_right bM 1) (Nat.le_add_right _ _)
  | some v =>
    cases v with
    | mk k t =>
    rw [hr] at hd
    obtain ⟨M, y1, bM, rM, a73, a77, f1⟩ := hd
    rw [Found.Pnp2389.zadd] at a77
    have hk : k + 1 <= z.length := by
      have l1 := Found.Pnp2389.len_pre (unC k) t
      rw [← readU_sound z t k hr, Found.Pnp2341.lenU] at l1
      exact l1
    have a78 : y1 78 = [] := by rw [f1 78 rfl rfl, y78]
    have mv := mv_loop prog o xB hf o0 x0 k t [] M y1 rM a77 a73 a78
    have et : takeR z = takeN k t := bindU_of z t k _ hr
    rw [et]
    show match takeN k t with
      | none => Exists fun M => Exists fun y' => M <= N + 10 * z.length + 4 /\ Runs prog M o0 x0 (o + xB) y'
      | some c => Exists fun M => Exists fun y' => M <= N + 10 * z.length + 4 /\ Runs prog M o0 x0 (o + 16) y' /\
          y' 46 = c /\ y' 77 = [] /\ y' 78 = [] /\ (forall j, memN j [46, 73, 77, 78] = false -> y' j = y j)
    have k7 : 7 * k <= 7 * z.length := Nat.mul_le_mul_left 7 (Nat.le_trans (Nat.le_succ k) hk)
    cases ht : takeN k t with
    | none =>
      rw [ht] at mv
      obtain ⟨M2, y2, b2, r2⟩ := mv
      have r3 := jmp_after prog M2 o0 x0 _ y2 r2 (o + xB) (hf 15 _ rfl)
      refine Exists.intro _ (Exists.intro _ (And.intro ?_ r3))
      have h1 : M2 + 1 <= N + 3 * z.length + 1 + 4 * k + 2 + 1 :=
        Nat.add_le_add_right (Nat.le_trans b2 (Nat.add_le_add_right (Nat.add_le_add_right bM _) 2)) 1
      have e : N + 10 * z.length + 4 = N + 3 * z.length + 4 + 7 * z.length := by lib_nat
      have e' : N + 3 * z.length + 1 + 4 * k + 2 + 1 = N + 3 * z.length + 4 + 4 * k := by lib_nat
      rw [e]
      rw [e'] at h1
      exact Nat.le_trans h1 (Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right k (Nat.le_add_right 4 3)) k7) _)
    | some c =>
      rw [ht] at mv
      obtain ⟨M2, y2, b2, r2, c77, c78, f2⟩ := mv
      obtain ⟨y3, r3, d78, d46, f3⟩ := mv_step prog M2 o0 x0 (o + 9) y2 r2 78 46 fm rfl
      have r4 := jmp_after prog _ o0 x0 _ y3 r3 (o + 16) (hf 14 _ rfl)
      have lc : (y2 78).length = k := by
        rw [c78, len_rev]
        exact takeN_len k t c ht
      rw [lc] at r4
      refine Exists.intro _ (Exists.intro y3 (And.intro ?_ (And.intro r4 (And.intro ?_ (And.intro ?_
        (And.intro d78 ?_))))))
      · have h1 : M2 + (3 * k + 1) + 1 <= N + 3 * z.length + 1 + 4 * k + 1 + (3 * k + 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans b2 (Nat.add_le_add_right
            (Nat.add_le_add_right bM _) 1)) _) 1
        have e : N + 10 * z.length + 4 = N + 3 * z.length + 4 + 7 * z.length := by lib_nat
        have e' : N + 3 * z.length + 1 + 4 * k + 1 + (3 * k + 1) + 1 = N + 3 * z.length + 4 + 7 * k := by lib_nat
        rw [e]
        rw [e'] at h1
        exact Nat.le_trans h1 (Nat.add_le_add_left k7 _)
      · rw [d46, c78, f2 46 rfl rfl rfl, f1 46 rfl rfl, y46, rev_rev, app_nil2]
        rfl
      · rw [f3 77 rfl rfl, c77]
      · intro j hj
        have q0 := memN_false j 46 _ hj
        have q1 := memN_false j 73 _ q0.2
        have q2 := memN_false j 77 _ q1.2
        have q3 := memN_false j 78 _ q2.2
        rw [f3 j q3.1 q0.1, f2 j q1.1 q2.1 q3.1, f1 j q1.1 q2.1]

end Found.Pnp2394

#print axioms Found.Pnp2394.takeN_app
#print axioms Found.Pnp2394.take_enc
#print axioms Found.Pnp2394.takeN_len
#print axioms Found.Pnp2394.hdr_loop
#print axioms Found.Pnp2394.mv_loop
#print axioms Found.Pnp2394.take_run
