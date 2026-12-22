/-
  T330 piece 2396. found/Pnp2396 -- a lazy length test of the certificate against the clock (cell 3, step (S0')).

  The time and certificate bounds of NTs are the same function, so the universal verifier may not read a long
  certificate in full before it checks the length. lzP xB (12 instructions) pops the certificate in register 13 one
  bit at a time into 65 and pops one 1 of the clock 62 per bit; when the clock runs out first it goes to o + xB,
  and when the certificate runs out first it moves 65 back to 13 (the order is restored) and clears 62. lz_run:
  with 13 = w, 62 = 1^t and 65 empty, the run follows Nat.ble |w| t -- true ends at o + 12 with 13 = w and 62, 65
  empty, false goes to o + xB -- within 7t + 4 steps, whatever the length of w.
    * lzP, lz_loop, lz_b, lz_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2395
import lib.Semi

namespace Found.Pnp2396

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len)
open Found.Pnp77 (clr)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2345 (pop_after jmp_after)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2349 (clr_after)
open Found.Pnp2352 (rev_rev)
open Found.Pnp2360 (app_nil2)
open Found.Pnp2377 (mv_step push_step)
open Found.Pnp2389 (len_rev)

def lzP (xB : Nat) : List Ins :=
  [.pop 13 6 1 3, .push 65 false, .jmp 5, .push 65 true, .jmp 5, .pop 62 xB 0 0] ++
    ((mvallP 65 13).map (shift 6) ++ ((clr 62).map (shift 11) ++ []))

theorem lz_loop (prog : List Ins) (o xB : Nat) (hf : Frag prog o (lzP xB)) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (w q : List Bool) (t N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 o y -> y 13 = w -> y 62 = tr t ->
    y 65 = q ->
    match Nat.ble w.length t with
    | true => Exists fun M => Exists fun y' => M <= N + 4 * w.length + 1 /\ Runs prog M o0 x0 (o + 6) y' /\
        y' 13 = [] /\ y' 65 = revApp w q /\ (Exists fun d => t = w.length + d /\ y' 62 = tr d) /\
        (forall j, Nat.beq j 13 = false -> Nat.beq j 62 = false -> Nat.beq j 65 = false -> y' j = y j)
    | false => Exists fun M => Exists fun y' => M <= N + 4 * t + 4 /\ Runs prog M o0 x0 (o + xB) y' /\
        (forall j, Nat.beq j 13 = false -> Nat.beq j 62 = false -> Nat.beq j 65 = false -> y' j = y j)
  | [], q, t, N, y, h, y13, y62, y65 =>
    Exists.intro (N + 1) (Exists.intro y (And.intro (Nat.le_refl _) (And.intro
      (runs_seq _ _ _ _ _ _ _ _ _ h (Found.Pnp70.run1_pop_nil prog o 13 (o + 6) (o + 1) (o + 3) (hf 0 _ rfl) y y13))
      (And.intro y13 (And.intro y65 (And.intro (Exists.intro t (And.intro (Nat.zero_add t).symm y62))
        (fun _ _ _ _ => rfl)))))))
  | b :: w, q, t, N, y, h, y13, y62, y65 => by
    have r1 := pop_after prog N o0 x0 o y h 13 (o + 6) (o + 1) (o + 3) (hf 0 _ rfl) b w y13
    have hstep : Exists fun y2 => Runs prog (N + 1 + 1 + 1) o0 x0 (o + 5) y2 /\ y2 13 = w /\ y2 65 = b :: q /\
        y2 62 = tr t /\ (forall j, Nat.beq j 13 = false -> Nat.beq j 65 = false -> y2 j = y j) := by
      cases b with
      | false =>
        obtain ⟨y2, r2, a65, f2⟩ := push_step prog _ o0 x0 (o + 1) _ r1 65 false (hf 1 _ rfl)
        have r3 := jmp_after prog _ o0 x0 _ y2 r2 (o + 5) (hf 2 _ rfl)
        refine Exists.intro y2 (And.intro r3 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
        · rw [f2 13 rfl, upd_same]
        · rw [a65, upd_other _ 13 65 _ rfl, y65]
        · rw [f2 62 rfl, upd_other _ 13 62 _ rfl, y62]
        · intro j p q'
          rw [f2 j q', upd_other _ 13 j _ p]
      | true =>
        obtain ⟨y2, r2, a65, f2⟩ := push_step prog _ o0 x0 (o + 3) _ r1 65 true (hf 3 _ rfl)
        have r3 := jmp_after prog _ o0 x0 _ y2 r2 (o + 5) (hf 4 _ rfl)
        refine Exists.intro y2 (And.intro r3 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
        · rw [f2 13 rfl, upd_same]
        · rw [a65, upd_other _ 13 65 _ rfl, y65]
        · rw [f2 62 rfl, upd_other _ 13 62 _ rfl, y62]
        · intro j p q'
          rw [f2 j q', upd_other _ 13 j _ p]
    obtain ⟨y2, r3, b13, b65, b62, f2⟩ := hstep
    cases t with
    | zero =>
      have r4 := runs_seq _ _ _ _ _ _ _ _ _ r3
        (Found.Pnp70.run1_pop_nil prog (o + 5) 62 (o + xB) (o + 0) (o + 0) (hf 5 _ rfl) y2 b62)
      show Exists fun M => Exists fun y' => M <= N + 4 * 0 + 4 /\ Runs prog M o0 x0 (o + xB) y' /\
        (forall j, Nat.beq j 13 = false -> Nat.beq j 62 = false -> Nat.beq j 65 = false -> y' j = y j)
      exact Exists.intro _ (Exists.intro y2 (And.intro (Nat.le_refl _) (And.intro r4 (fun j p _ r' => f2 j p r'))))
    | succ t' =>
      have r4 := pop_after prog _ o0 x0 (o + 5) y2 r3 62 (o + xB) (o + 0) (o + 0) (hf 5 _ rfl) true (tr t') b62
      have c13 : upd y2 62 (tr t') 13 = w := by rw [upd_other _ 62 13 _ rfl, b13]
      have c65 : upd y2 62 (tr t') 65 = b :: q := by rw [upd_other _ 62 65 _ rfl, b65]
      have ih := lz_loop prog o xB hf o0 x0 w (b :: q) t' _ _ r4 c13 (upd_same _ _ _) c65
      show match Nat.ble w.length t' with
        | true => Exists fun M => Exists fun y' => M <= N + 4 * (w.length + 1) + 1 /\ Runs prog M o0 x0 (o + 6) y' /\
            y' 13 = [] /\ y' 65 = revApp (b :: w) q /\ (Exists fun d => t' + 1 = (w.length + 1) + d /\ y' 62 = tr d) /\
            (forall j, Nat.beq j 13 = false -> Nat.beq j 62 = false -> Nat.beq j 65 = false -> y' j = y j)
        | false => Exists fun M => Exists fun y' => M <= N + 4 * (t' + 1) + 4 /\ Runs prog M o0 x0 (o + xB) y' /\
            (forall j, Nat.beq j 13 = false -> Nat.beq j 62 = false -> Nat.beq j 65 = false -> y' j = y j)
      cases hb : Nat.ble w.length t' with
      | true =>
        rw [hb] at ih
        obtain ⟨M, y', bM, rM, d13, d65, ⟨d, ed, d62⟩, fz⟩ := ih
        refine Exists.intro M (Exists.intro y' (And.intro ?_ (And.intro rM (And.intro d13 (And.intro d65
          (And.intro (Exists.intro d (And.intro ?_ d62)) ?_))))))
        · have e : N + 4 * (w.length + 1) + 1 = N + 1 + 1 + 1 + 1 + 4 * w.length + 1 := by lib_nat
          rw [e]
          exact bM
        · rw [ed]
          lib_nat
        · intro j p q' r'
          rw [fz j p q' r', upd_other _ 62 j _ q', f2 j p r']
      | false =>
        rw [hb] at ih
        obtain ⟨M, y', bM, rM, fz⟩ := ih
        have fr : forall j, Nat.beq j 13 = false -> Nat.beq j 62 = false -> Nat.beq j 65 = false -> y' j = y j := by
          intro j p q' r'
          rw [fz j p q' r', upd_other _ 62 j _ q', f2 j p r']
        refine Exists.intro M (Exists.intro y' (And.intro ?_ (And.intro rM fr)))
        have e : N + 4 * (t' + 1) + 4 = N + 1 + 1 + 1 + 1 + 4 * t' + 4 := by lib_nat
        rw [e]
        exact bM

theorem lz_b (N N' w d : Nat) (h : N' <= N + 4 * w + 1) : N' + (3 * w + 1) + (d + 1) <= N + 7 * (w + d) + 4 := by
  have e : N + 7 * (w + d) + 4 = N + 4 * w + 1 + (3 * w + 1) + (d + 1) + (6 * d + 1) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h _) _) (Nat.le_add_right _ _)

theorem lz_run (prog : List Ins) (o xB : Nat) (hf : Frag prog o (lzP xB)) (w : List Bool) (t N o0 : Nat)
    (x0 y : Nat -> List Bool) (h : Runs prog N o0 x0 o y) (y13 : y 13 = w) (y62 : y 62 = tr t) (y65 : y 65 = []) :
    match Nat.ble w.length t with
    | true => Exists fun M => Exists fun z => M <= N + 7 * t + 4 /\ Runs prog M o0 x0 (o + 12) z /\ z 13 = w /\
        z 62 = [] /\ z 65 = [] /\ (forall j, memN j [13, 62, 65] = false -> z j = y j)
    | false => Exists fun M => Exists fun z => M <= N + 7 * t + 4 /\ Runs prog M o0 x0 (o + xB) z /\
        (forall j, memN j [13, 62, 65] = false -> z j = y j) := by
  have fm : Frag prog (o + 6) (mvallP 65 13) :=
    frag_mid prog o [Ins.pop 13 6 1 3, Ins.push 65 false, Ins.jmp 5, Ins.push 65 true, Ins.jmp 5, Ins.pop 62 xB 0 0]
      (mvallP 65 13) _ hf
  have fc : Frag prog (o + 11) (clr 62) :=
    frag_mid prog o ([Ins.pop 13 6 1 3, Ins.push 65 false, Ins.jmp 5, Ins.push 65 true, Ins.jmp 5,
      Ins.pop 62 xB 0 0] ++ (mvallP 65 13).map (shift 6)) (clr 62) _ hf
  have lp := lz_loop prog o xB hf o0 x0 w [] t N y h y13 y62 y65
  cases hb : Nat.ble w.length t with
  | true =>
    rw [hb] at lp
    obtain ⟨M, y1, bM, r1, a13, a65, ⟨d, ed, a62⟩, f1⟩ := lp
    obtain ⟨y2, r2, b65, b13, f2⟩ := mv_step prog M o0 x0 (o + 6) y1 r1 65 13 fm rfl
    have r3 := clr_after prog _ o0 x0 (o + 6 + 5) y2 r2 62 fc
    have l65 : (y1 65).length = w.length := by
      rw [a65, len_rev]
      rfl
    have l62 : (y2 62).length = d := by rw [f2 62 rfl rfl, a62, tr_len]
    rw [l65, l62] at r3
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r3 (And.intro ?_ (And.intro (upd_same _ _ _)
      (And.intro ?_ ?_))))))
    · rw [ed]
      exact lz_b N M w.length d bM
    · rw [upd_other _ 62 13 _ rfl, b13, a65, a13, rev_rev, app_nil2]
      rfl
    · rw [upd_other _ 62 65 _ rfl, b65]
    · intro j hj
      have q0 := memN_false j 13 _ hj
      have q1 := memN_false j 62 _ q0.2
      have q2 := memN_false j 65 _ q1.2
      rw [upd_other _ 62 j _ q1.1, f2 j q2.1 q0.1, f1 j q0.1 q1.1 q2.1]
  | false =>
    rw [hb] at lp
    obtain ⟨M, y1, bM, r1, f1⟩ := lp
    have fr : forall j, memN j [13, 62, 65] = false -> y1 j = y j := by
      intro j hj
      have q0 := memN_false j 13 _ hj
      have q1 := memN_false j 62 _ q0.2
      have q2 := memN_false j 65 _ q1.2
      exact f1 j q0.1 q1.1 q2.1
    refine Exists.intro M (Exists.intro y1 (And.intro ?_ (And.intro r1 fr)))
    have e : N + 7 * t + 4 = N + 4 * t + 4 + 3 * t := by lib_nat
    rw [e]
    exact Nat.le_trans bM (Nat.le_add_right _ _)

end Found.Pnp2396

#print axioms Found.Pnp2396.lz_loop
#print axioms Found.Pnp2396.lz_b
#print axioms Found.Pnp2396.lz_run
