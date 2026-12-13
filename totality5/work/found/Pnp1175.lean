/-
  T330 piece 1175. found/Pnp1175 -- spending a budget register by the length of another (route
  (a)-2, PNP_MAP note 91 progress 11, step (s3): the unit of the bounded product of the pre-check.
  ConsAt q o r s L Fail Ok: at o a pop of r (empty goes to o + 4), a push of 1 on s at o + 1, a pop
  of the budget L at o + 2 (empty goes to Fail), a jump back to o at o + 3; at o + 4 a pop of s
  (empty goes to Ok), a push of 1 on r at o + 5, a jump back to o + 4 at o + 6. From r = a ones and
  s empty: if L holds a + e ones the run reaches Ok within 7 a + 2 steps with r restored, s empty
  and e ones left on L (cons_ok); if L holds e < a ones it reaches Fail within 4 e + 3 steps
  (cons_fail). Every other register is kept).

  ConsAt, drain_ok, drain_fail, fill, cons_ok, cons_fail.
    * ConsAt; drain_ok, drain_fail, fill, cons_ok, cons_fail.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1174

namespace Found.Pnp1175

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_push irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)

structure ConsAt (q : List IIns) (o r s L Fail Ok : Nat) : Prop where
  p1 : inthI q o = some (.base (.pop r (o + 4) (o + 1) (o + 1)))
  p2 : inthI q (o + 1) = some (.base (.push s true))
  p3 : inthI q (o + 2) = some (.base (.pop L Fail (o + 3) (o + 3)))
  p4 : inthI q (o + 3) = some (.base (.jmp o))
  p5 : inthI q (o + 4) = some (.base (.pop s Ok (o + 5) (o + 5)))
  p6 : inthI q (o + 5) = some (.base (.push r true))
  p7 : inthI q (o + 6) = some (.base (.jmp (o + 4)))

section
variable (xs : List (List Bool)) (q : List IIns) (o r s L Fail Ok : Nat) (h : ConsAt q o r s L Fail Ok)
  (hrs : Nat.beq r s = false) (hrL : Nat.beq r L = false) (hsL : Nat.beq s L = false)

include h hrs hrL hsL in
theorem drain_ok : forall (a e : Nat) (S : List Bool) (x : Nat -> List Bool), x r = trs a -> x L = trs (a + e) -> x s = S ->
    Exists fun y => IRuns xs q (4 * a + 1) o x (o + 4) y /\ y r = [] /\ y s = trs a ++ S /\ y L = trs e /\
      forall j, Nat.beq j r = false -> Nat.beq j s = false -> Nat.beq j L = false -> y j = x j
  | 0, e, S, x, hr, hL, hs => ⟨x, irun1_pop_nil xs q o r (o + 4) (o + 1) (o + 1) h.p1 x hr, hr, hs,
      by rw [hL, Nat.zero_add], fun _ _ _ _ => rfl⟩
  | a + 1, e, S, x, hr, hL, hs => by
    have R1 := irun1_pop_cons xs q o r (o + 4) (o + 1) (o + 1) h.p1 x true (trs a) hr
    let x1 := upd x r (trs a)
    have R2 := irun1_push xs q (o + 1) s true h.p2 x1
    let x2 := upd x1 s (true :: x1 s)
    have x1s : x1 s = S := (upd_other x r s _ (beq_symm r s hrs)).trans hs
    have x2L : x2 L = true :: trs (a + e) := (upd_other x1 s L _ (beq_symm s L hsL)).trans
      ((upd_other x r L _ (beq_symm r L hrL)).trans (hL.trans (Found.Pnp832.trs_add a e)))
    have R3 := irun1_pop_cons xs q (o + 2) L Fail (o + 3) (o + 3) h.p3 x2 true (trs (a + e)) x2L
    let x3 := upd x2 L (trs (a + e))
    have R4 := irun1_jmp xs q (o + 3) o h.p4 x3
    have x3r : x3 r = trs a := (upd_other x2 L r _ hrL).trans ((upd_other x1 s r _ hrs).trans (upd_same x r _))
    have x3s : x3 s = true :: S := (upd_other x2 L s _ hsL).trans ((upd_same x1 s _).trans (congrArg (List.cons true) x1s))
    have x3L : x3 L = trs (a + e) := upd_same x2 L _
    obtain ⟨y, R, yr, ys, yL, yk⟩ := drain_ok a e (true :: S) x3 x3r x3L x3s
    refine ⟨y, ?_, yr, ?_, yL, ?_⟩
    · have T := iruns_seq xs q _ _ o o (o + 4) x x3 y
        (iruns_seq xs q _ 1 o (o + 3) o x x3 x3 (iruns_seq xs q _ 1 o (o + 2) (o + 3) x x2 x3
          (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 R1 R2) R3) R4) R
      have e1 : 1 + 1 + 1 + 1 + (4 * a + 1) = 4 * (a + 1) + 1 := by lib_nat
      rw [e1] at T
      exact T
    · rw [ys]
      exact Found.Pnp1113.trs_app a 1 S
    · intro j jr js jL
      exact (yk j jr js jL).trans ((upd_other x2 L j _ jL).trans ((upd_other x1 s j _ js).trans (upd_other x r j _ jr)))

include h hrs hrL hsL in
theorem drain_fail : forall (e d : Nat) (x : Nat -> List Bool), x r = trs (e + 1 + d) -> x L = trs e ->
    Exists fun y => IRuns xs q (4 * e + 3) o x Fail y
  | 0, d, x, hr, hL => by
    have R1 := irun1_pop_cons xs q o r (o + 4) (o + 1) (o + 1) h.p1 x true (trs (0 + d)) (hr.trans (Found.Pnp832.trs_add 0 d))
    let x1 := upd x r (trs (0 + d))
    have R2 := irun1_push xs q (o + 1) s true h.p2 x1
    let x2 := upd x1 s (true :: x1 s)
    have x2L : x2 L = [] := (upd_other x1 s L _ (beq_symm s L hsL)).trans ((upd_other x r L _ (beq_symm r L hrL)).trans hL)
    have R3 := irun1_pop_nil xs q (o + 2) L Fail (o + 3) (o + 3) h.p3 x2 x2L
    exact ⟨x2, iruns_seq xs q _ 1 o (o + 2) Fail x x2 x2 (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 R1 R2) R3⟩
  | e + 1, d, x, hr, hL => by
    have R1 := irun1_pop_cons xs q o r (o + 4) (o + 1) (o + 1) h.p1 x true (trs (e + 1 + d))
      (hr.trans (Found.Pnp832.trs_add (e + 1) d))
    let x1 := upd x r (trs (e + 1 + d))
    have R2 := irun1_push xs q (o + 1) s true h.p2 x1
    let x2 := upd x1 s (true :: x1 s)
    have x2L : x2 L = true :: trs e := (upd_other x1 s L _ (beq_symm s L hsL)).trans ((upd_other x r L _ (beq_symm r L hrL)).trans hL)
    have R3 := irun1_pop_cons xs q (o + 2) L Fail (o + 3) (o + 3) h.p3 x2 true (trs e) x2L
    let x3 := upd x2 L (trs e)
    have R4 := irun1_jmp xs q (o + 3) o h.p4 x3
    have x3r : x3 r = trs (e + 1 + d) := (upd_other x2 L r _ hrL).trans ((upd_other x1 s r _ hrs).trans (upd_same x r _))
    have x3L : x3 L = trs e := upd_same x2 L _
    obtain ⟨y, R⟩ := drain_fail e d x3 x3r x3L
    have T := iruns_seq xs q _ _ o o Fail x x3 y
      (iruns_seq xs q _ 1 o (o + 3) o x x3 x3 (iruns_seq xs q _ 1 o (o + 2) (o + 3) x x2 x3
        (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 R1 R2) R3) R4) R
    have e1 : 1 + 1 + 1 + 1 + (4 * e + 3) = 4 * (e + 1) + 3 := by lib_nat
    rw [e1] at T
    exact ⟨y, T⟩

include h hrs in
theorem fill : forall (a : Nat) (R : List Bool) (x : Nat -> List Bool), x s = trs a -> x r = R ->
    Exists fun y => IRuns xs q (3 * a + 1) (o + 4) x Ok y /\ y s = [] /\ y r = trs a ++ R /\
      forall j, Nat.beq j r = false -> Nat.beq j s = false -> y j = x j
  | 0, R, x, hs, hr => ⟨x, irun1_pop_nil xs q (o + 4) s Ok (o + 5) (o + 5) h.p5 x hs, hs, hr, fun _ _ _ => rfl⟩
  | a + 1, R, x, hs, hr => by
    have R1 := irun1_pop_cons xs q (o + 4) s Ok (o + 5) (o + 5) h.p5 x true (trs a) hs
    let x1 := upd x s (trs a)
    have R2 := irun1_push xs q (o + 5) r true h.p6 x1
    let x2 := upd x1 r (true :: x1 r)
    have R3 := irun1_jmp xs q (o + 6) (o + 4) h.p7 x2
    have x2s : x2 s = trs a := (upd_other x1 r s _ (beq_symm r s hrs)).trans (upd_same x s _)
    have x2r : x2 r = true :: R := (upd_same x1 r _).trans (congrArg (List.cons true) ((upd_other x s r _ hrs).trans hr))
    obtain ⟨y, Ry, ys, yr, yk⟩ := fill a (true :: R) x2 x2s x2r
    refine ⟨y, ?_, ys, yr.trans (Found.Pnp1113.trs_app a 1 R), fun j jr js =>
      (yk j jr js).trans ((upd_other x1 r j _ jr).trans (upd_other x s j _ js))⟩
    have T := iruns_seq xs q _ _ (o + 4) (o + 4) Ok x x2 y
      (iruns_seq xs q _ 1 (o + 4) (o + 6) (o + 4) x x2 x2 (iruns_seq xs q 1 1 (o + 4) (o + 5) (o + 6) x x1 x2 R1 R2) R3) Ry
    have e1 : 1 + 1 + 1 + (3 * a + 1) = 3 * (a + 1) + 1 := by lib_nat
    rw [e1] at T
    exact T

include h hrs hrL hsL in
/-- With enough budget: r restored, s empty, a ones taken from L. -/
theorem cons_ok (a e : Nat) (x : Nat -> List Bool) (hr : x r = trs a) (hs : x s = []) (hL : x L = trs (a + e)) :
    Exists fun y => IRuns xs q (7 * a + 2) o x Ok y /\ y r = trs a /\ y s = [] /\ y L = trs e /\
      forall j, Nat.beq j r = false -> Nat.beq j s = false -> Nat.beq j L = false -> y j = x j := by
  obtain ⟨y1, R1, y1r, y1s, y1L, k1⟩ := drain_ok xs q o r s L Fail Ok h hrs hrL hsL a e [] x hr hL hs
  obtain ⟨y, R2, ys, yr, k2⟩ := fill xs q o r s L Fail Ok h hrs a [] y1 (y1s.trans (Found.Pnp785.app_nil' _)) y1r
  refine ⟨y, ?_, yr.trans (Found.Pnp785.app_nil' _), ys, (k2 L (beq_symm r L hrL) (beq_symm s L hsL)).trans y1L,
    fun j jr js jL => (k2 j jr js).trans (k1 j jr js jL)⟩
  have T := iruns_seq xs q _ _ o (o + 4) Ok x y1 y R1 R2
  have e1 : 4 * a + 1 + (3 * a + 1) = 7 * a + 2 := by lib_nat
  rw [e1] at T
  exact T

include h hrs hrL hsL in
/-- Without enough budget: the run reaches Fail. -/
theorem cons_fail (e d : Nat) (x : Nat -> List Bool) (hr : x r = trs (e + 1 + d)) (hL : x L = trs e) :
    Exists fun y => IRuns xs q (4 * e + 3) o x Fail y :=
  drain_fail xs q o r s L Fail Ok h hrs hrL hsL e d x hr hL

end

end Found.Pnp1175

#print axioms Found.Pnp1175.drain_ok
#print axioms Found.Pnp1175.drain_fail
#print axioms Found.Pnp1175.fill
#print axioms Found.Pnp1175.cons_ok
#print axioms Found.Pnp1175.cons_fail

