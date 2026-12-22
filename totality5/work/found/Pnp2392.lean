/-
  T330 piece 2392. found/Pnp2392 -- the length test |W| <= |T| (cell 3, step (S0')).

  leP W xB (18 instructions): COPY W -> 65, 66 and MVALL 66 -> W (W is kept), then pop 65 and the clock T = 62 in
  step; when 65 runs out first the rest of T is cleared and the run ends at o + 16, and when T runs out first it goes
  to o + xB. le_run: started with 62 = 1^t and 65, 66 empty, the run ends at o + 16 with W unchanged and 62, 65, 66
  empty when |W| <= t, and at o + xB otherwise, within (7|W| + 2) + 3|W| + t + 2 steps.
    * leP, le_loop, le_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2391
import lib.Semi

namespace Found.Pnp2392

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len)
open Found.Pnp77 (clr)
open Found.Pnp78 (copyP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2352 (rev_rev)
open Found.Pnp2377 (mv_step)
open Found.Pnp2386 (nb)
open Found.Pnp2389 (len_rev)
open Found.Pnp2390 (copy_step)

def leP (W xB : Nat) : List Ins :=
  copyP W 65 66 ++ ((mvallP 66 W).map (shift 7) ++ ([Ins.pop 65 15 13 13, Ins.pop 62 17 14 14, Ins.jmp 12] ++
  ((clr 62).map (shift 15) ++ [Ins.jmp 16, Ins.jmp xB])))

theorem le_loop (prog : List Ins) (o W xB : Nat) (hf : Frag prog o (leP W xB)) (o0 : Nat) (x0 : Nat -> List Bool) :
    forall (q : List Bool) (t N : Nat) (y : Nat -> List Bool), Runs prog N o0 x0 (o + 12) y -> y 65 = q ->
    y 62 = tr t -> match Nat.ble q.length t with
      | true => Exists fun M => Exists fun z => M <= N + 3 * q.length + t + 2 /\ Runs prog M o0 x0 (o + 16) z /\
          z 65 = [] /\ z 62 = [] /\ (forall j, Nat.beq j 65 = false -> Nat.beq j 62 = false -> z j = y j)
      | false => Exists fun M => Exists fun z => M <= N + 3 * q.length + t + 2 /\ Runs prog M o0 x0 (o + xB) z
  | [], t, N, y, h, y65, y62 => by
    have fc : Frag prog (o + 15) (clr 62) :=
      frag_mid prog o (copyP W 65 66 ++ ((mvallP 66 W).map (shift 7) ++
        [Ins.pop 65 15 13 13, Ins.pop 62 17 14 14, Ins.jmp 12])) (clr 62) _ hf
    have r1 := runs_seq _ _ _ _ _ _ _ _ _ h
      (Found.Pnp70.run1_pop_nil prog (o + 12) 65 (o + 15) (o + 13) (o + 13) (hf 12 _ rfl) y y65)
    have r2 := Found.Pnp2349.clr_after prog _ o0 x0 _ y r1 62 fc
    rw [y62, tr_len] at r2
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro r2 (And.intro ?_ (And.intro (upd_same _ _ _) ?_)))))
    · have e : N + 3 * 0 + t + 2 = N + 1 + (t + 1) := by lib_nat
      show N + 1 + (t + 1) <= N + 3 * 0 + t + 2
      rw [e]
      exact Nat.le_refl _
    · rw [upd_other _ 62 65 _ rfl, y65]
    · intro j _ b
      rw [upd_other _ 62 j _ b]
  | b :: q, t, N, y, h, y65, y62 => by
    have r1 := Found.Pnp2345.pop_after prog N o0 x0 (o + 12) y h 65 (o + 15) (o + 13) (o + 13) (hf 12 _ rfl) b q y65
    have e1 : Found.Pnp70.bsel b (o + 13) (o + 13) = o + 13 := by cases b <;> rfl
    rw [e1] at r1
    have z62 : upd y 65 q 62 = tr t := by rw [upd_other _ 65 62 _ rfl, y62]
    cases t with
    | zero =>
      have r2 := runs_seq _ _ _ _ _ _ _ _ _ r1
        (Found.Pnp70.run1_pop_nil prog (o + 13) 62 (o + 17) (o + 14) (o + 14) (hf 13 _ rfl) _ z62)
      have r3 := Found.Pnp2345.jmp_after prog _ o0 x0 _ _ r2 (o + xB) (hf 17 _ rfl)
      show Exists fun M => Exists fun z => M <= N + 3 * (q.length + 1) + 0 + 2 /\ Runs prog M o0 x0 (o + xB) z
      refine Exists.intro _ (Exists.intro _ (And.intro ?_ r3))
      have e : N + 3 * (q.length + 1) + 0 + 2 = N + 1 + 1 + 1 + (3 * q.length + 2) := by lib_nat
      rw [e]
      exact Nat.le_add_right _ _
    | succ t' =>
      have r2 := Found.Pnp2345.pop_after prog _ o0 x0 (o + 13) _ r1 62 (o + 17) (o + 14) (o + 14) (hf 13 _ rfl)
        true (tr t') z62
      have r3 := Found.Pnp2345.jmp_after prog _ o0 x0 _ _ r2 (o + 12) (hf 14 _ rfl)
      have ih := le_loop prog o W xB hf o0 x0 q t' _ _ r3 (by rw [upd_other _ 62 65 _ rfl, upd_same]) (upd_same _ _ _)
      show match Nat.ble q.length t' with
        | true => Exists fun M => Exists fun z => M <= N + 3 * (q.length + 1) + (t' + 1) + 2 /\
            Runs prog M o0 x0 (o + 16) z /\ z 65 = [] /\ z 62 = [] /\
            (forall j, Nat.beq j 65 = false -> Nat.beq j 62 = false -> z j = y j)
        | false => Exists fun M => Exists fun z => M <= N + 3 * (q.length + 1) + (t' + 1) + 2 /\
            Runs prog M o0 x0 (o + xB) z
      have e : N + 3 * (q.length + 1) + (t' + 1) + 2 = N + 1 + 1 + 1 + 3 * q.length + t' + 2 + 1 := by lib_nat
      cases hb : Nat.ble q.length t' with
      | false =>
        rw [hb] at ih
        obtain ⟨M, z, bz, rz⟩ := ih
        exact Exists.intro M (Exists.intro z (And.intro (by rw [e]; exact Nat.le_succ_of_le bz) rz))
      | true =>
        rw [hb] at ih
        obtain ⟨M, z, bz, rz, z65, z62', fz⟩ := ih
        refine Exists.intro M (Exists.intro z (And.intro (by rw [e]; exact Nat.le_succ_of_le bz)
          (And.intro rz (And.intro z65 (And.intro z62' ?_)))))
        intro j a c
        rw [fz j a c, upd_other _ 62 j _ c, upd_other _ 65 j _ a]

theorem le_run (prog : List Ins) (o W xB : Nat) (hf : Frag prog o (leP W xB)) (hW : memN W [62, 65, 66] = false)
    (w : List Bool) (t N o0 : Nat) (x0 y : Nat -> List Bool) (h : Runs prog N o0 x0 o y) (yW : y W = w)
    (y62 : y 62 = tr t) (y65 : y 65 = []) (y66 : y 66 = []) :
    match Nat.ble w.length t with
    | true => Exists fun M => Exists fun z => M <= N + (7 * w.length + 2) + 3 * w.length + t + 2 /\
        Runs prog M o0 x0 (o + 16) z /\ z W = w /\ z 62 = [] /\ z 65 = [] /\ z 66 = [] /\
        (forall j, memN j [62, 65, 66] = false -> Nat.beq j W = false -> z j = y j)
    | false => Exists fun M => Exists fun z => M <= N + (7 * w.length + 2) + 3 * w.length + t + 2 /\
        Runs prog M o0 x0 (o + xB) z := by
  have q0 := memN_false W 62 _ hW
  have q1 := memN_false W 65 _ q0.2
  have q2 := memN_false W 66 _ q1.2
  have fc : Frag prog o (copyP W 65 66) := frag_pre prog o (copyP W 65 66) _ hf
  have fm : Frag prog (o + 7) (mvallP 66 W) := frag_mid prog o (copyP W 65 66) (mvallP 66 W) _ hf
  obtain ⟨y1, r1, a1W, a165, a166, f1⟩ := copy_step prog N o0 x0 o y h W 65 66 fc q1.1 q2.1 rfl
  obtain ⟨y2, r2, a266, a2W, f2⟩ := mv_step prog _ o0 x0 (o + 7) y1 r1 66 W fm (nb _ _ q2.1)
  have el : (revApp w []).length = w.length := len_rev w []
  rw [a166, yW, y66, el] at r2
  have e2W : y2 W = w := by
    rw [a2W, a166, a1W, yW, y66, rev_rev]
    exact Found.Pnp2360.app_nil2 w
  have e265 : y2 65 = revApp w [] := by rw [f2 65 rfl (nb _ _ q1.1), a165, yW, y65]
  have e262 : y2 62 = tr t := by rw [f2 62 rfl (nb _ _ q0.1), f1 62 (nb _ _ q0.1) rfl rfl, y62]
  have lp := le_loop prog o W xB hf o0 x0 (revApp w []) t _ y2 r2 e265 e262
  rw [el] at lp
  have e : N + (4 * w.length + 1) + (3 * w.length + 1) = N + (7 * w.length + 2) := by lib_nat
  rw [e] at lp
  cases hb : Nat.ble w.length t with
  | false =>
    rw [hb] at lp
    exact lp
  | true =>
    rw [hb] at lp
    obtain ⟨M, z, bz, rz, z65, z62, fz⟩ := lp
    refine Exists.intro M (Exists.intro z (And.intro bz (And.intro rz (And.intro ?_ (And.intro z62
      (And.intro z65 (And.intro ?_ ?_)))))))
    · rw [fz W q1.1 q0.1, e2W]
    · rw [fz 66 rfl rfl, a266]
    · intro j hj hjW
      have p0 := memN_false j 62 _ hj
      have p1 := memN_false j 65 _ p0.2
      have p2 := memN_false j 66 _ p1.2
      rw [fz j p1.1 p0.1, f2 j p2.1 hjW, f1 j hjW p1.1 p2.1]

end Found.Pnp2392

#print axioms Found.Pnp2392.le_loop
#print axioms Found.Pnp2392.le_run
