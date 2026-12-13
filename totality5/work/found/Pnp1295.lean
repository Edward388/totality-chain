/-
  T330 piece 1295. found/Pnp1295 -- copying the top m bits of a register (route (a)-2, step (viii),
  part (b3-1), PNP_MAP note 91 progress 39: the window read of the block simulator reads the input at
  the value of the top m bits of the index register, tk m. The gadget TkAt q o c i d t e is thirteen
  instructions: pass one pops the counter c (m ones) and the source i together, moving up to m bits of
  i onto t reversed (tk_run1); pass two pops t and pushes each bit on both i and d (P2At, p2_run).
  tk_run: from l in i, m ones in c, ld in d and t empty it ends at e with i = l, d = tk m l ++ ld, t
  empty, within 4 m + 4 |tk m l| + 3 steps, keeping every register but c, i, d, t).

  P2At, P1At, TkAt; e4, p2_run, len_ones, e_p1, le12, tk_run1, e_tk, tk_run.
    * TkAt; tk_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1294
import found.Pnp1234

namespace Found.Pnp1295

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA rA_rA len_rA)
open Found.Pnp1234 (tk dp tk_dp)

/-- Pass two at o: pop t, push each bit on a and b. -/
structure P2At (q : List IIns) (o a b t e : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop t e (o + 1) (o + 4)))
  i1 : inthI q (o + 1) = some (.base (.push a false))
  i2 : inthI q (o + 2) = some (.base (.push b false))
  i3 : inthI q (o + 3) = some (.base (.jmp o))
  i4 : inthI q (o + 4) = some (.base (.push a true))
  i5 : inthI q (o + 5) = some (.base (.push b true))
  i6 : inthI q (o + 6) = some (.base (.jmp o))

/-- Pass one at o: pop the counter c and the source i together, bits onto t; exit o + 6. -/
structure P1At (q : List IIns) (o c i t : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop c (o + 6) (o + 1) (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.pop i (o + 6) (o + 2) (o + 4)))
  i2 : inthI q (o + 2) = some (.base (.push t false))
  i3 : inthI q (o + 3) = some (.base (.jmp o))
  i4 : inthI q (o + 4) = some (.base (.push t true))
  i5 : inthI q (o + 5) = some (.base (.jmp o))

structure TkAt (q : List IIns) (o c i d t e : Nat) : Prop where
  p1 : P1At q o c i t
  p2 : P2At q (o + 6) i d t e

theorem e4 (n N : Nat) (h : N <= 4 * n + 1) : 1 + (1 + (1 + (1 + N))) <= 4 * (n + 1) + 1 := by
  have e : 4 * (n + 1) + 1 = 1 + (1 + (1 + (1 + (4 * n + 1)))) := by lib_nat
  rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left h 1) 1) 1) 1

theorem p2_run (xs : List (List Bool)) (q : List IIns) (o a b t e : Nat) (he : P2At q o a b t e)
    (hat : Nat.beq a t = false) (hbt : Nat.beq b t = false) (hab : Nat.beq a b = false) (hba : Nat.beq b a = false) :
    forall (lt la lb : List Bool) (x : Nat -> List Bool), x t = lt -> x a = la -> x b = lb ->
      Exists fun N => Exists fun y => N <= 4 * lt.length + 1 /\ IRuns xs q N o x e y /\
        y t = [] /\ y a = rA lt la /\ y b = rA lt lb /\
        forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i t = false -> y i = x i
  | [], la, lb, x, ht, ha, hb => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q o t e (o + 1) (o + 4) he.i0 x ht, ht, ha, hb,
      fun _ _ _ _ => rfl⟩
  | c :: lt, la, lb, x, ht, ha, hb => by
    have s1 := irun1_pop_cons xs q o t e (o + 1) (o + 4) he.i0 x c lt ht
    let x1 := upd x t lt
    have a1 : x1 a = la := by show upd x t lt a = la; rw [upd_other x t a lt hat]; exact ha
    have b1 : x1 b = lb := by show upd x t lt b = lb; rw [upd_other x t b lt hbt]; exact hb
    let x2 := upd x1 a (c :: la)
    let x3 := upd x2 b (c :: lb)
    have b2 : x2 b = lb := by show upd x1 a _ b = lb; rw [upd_other x1 a b _ hba]; exact b1
    have t3 : x3 t = lt := by
      show upd x2 b _ t = lt; rw [upd_other x2 b t _ (hcd' t b hbt)]
      show upd x1 a _ t = lt; rw [upd_other x1 a t _ (hcd' t a hat)]; exact upd_same x t lt
    have a3 : x3 a = c :: la := by show upd x2 b _ a = _; rw [upd_other x2 b a _ hab]; exact upd_same x1 a _
    have b3 : x3 b = c :: lb := upd_same x2 b _
    have k3 : forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i t = false -> x3 i = x i :=
      fun i h1 h2 h3 => by
        show upd x2 b _ i = x i; rw [upd_other x2 b i _ h2]
        show upd x1 a _ i = x i; rw [upd_other x1 a i _ h1]; exact upd_other x t i lt h3
    have mid : IRuns xs q (1 + (1 + (1 + 1))) o x o x3 := by
      cases c with
      | false =>
        have s2 := irun1_push xs q (o + 1) a false he.i1 x1
        rw [a1] at s2
        have s3 := irun1_push xs q (o + 2) b false he.i2 x2
        rw [b2] at s3
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
          (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 (irun1_jmp xs q (o + 3) o he.i3 x3)))
      | true =>
        have s2 := irun1_push xs q (o + 4) a true he.i4 x1
        rw [a1] at s2
        have s3 := irun1_push xs q (o + 5) b true he.i5 x2
        rw [b2] at s3
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
          (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 (irun1_jmp xs q (o + 6) o he.i6 x3)))
    obtain ⟨N, y, hN, R, yt, ya, yb, yk⟩ := p2_run xs q o a b t e he hat hbt hab hba lt (c :: la) (c :: lb) x3 t3 a3 b3
    refine ⟨1 + (1 + (1 + (1 + N))), y, e4 _ N hN, ?_, yt, ya, yb, fun i h1 h2 h3 => by rw [yk i h1 h2 h3]; exact k3 i h1 h2 h3⟩
    have q1 := iruns_seq xs q _ N _ _ _ _ _ _ mid R
    have e : 1 + (1 + (1 + 1)) + N = 1 + (1 + (1 + (1 + N))) := by lib_nat
    rw [e] at q1; exact q1

theorem len_ones : forall m : Nat, (onesL m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (len_ones m)

theorem e_p1 (m N : Nat) (h : N <= 4 * m + 2) : 1 + (1 + (1 + (1 + N))) <= 4 * (m + 1) + 2 := by
  have e : 4 * (m + 1) + 2 = 1 + (1 + (1 + (1 + (4 * m + 2)))) := by lib_nat
  rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left h 1) 1) 1) 1

theorem le12 (m : Nat) : 1 + 1 <= 4 * m + 2 := Nat.le_add_left 2 (4 * m)

/-- Pass one: up to m bits of i moved onto t reversed. -/
theorem tk_run1 (xs : List (List Bool)) (q : List IIns) (o c i t : Nat) (he : P1At q o c i t)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hti : Nat.beq t i = false) (hct : Nat.beq c t = false)
    (hit : Nat.beq i t = false) :
    forall (m : Nat) (l lt : List Bool) (x : Nat -> List Bool), x c = onesL m -> x i = l -> x t = lt ->
      Exists fun N => Exists fun y => N <= 4 * m + 2 /\ IRuns xs q N o x (o + 6) y /\
        y i = dp m l /\ y t = rA (tk m l) lt /\ (y c).length <= m /\
        forall r, Nat.beq r c = false -> Nat.beq r i = false -> Nat.beq r t = false -> y r = x r
  | 0, l, lt, x, hc, hi, ht => ⟨1, x, Nat.le_succ 1, irun1_pop_nil xs q o c (o + 6) (o + 1) (o + 1) he.i0 x hc,
      hi, ht, by rw [hc]; exact Nat.le_refl 0, fun _ _ _ _ => rfl⟩
  | m + 1, l, lt, x, hc, hi, ht => by
    have s1 := irun1_pop_cons xs q o c (o + 6) (o + 1) (o + 1) he.i0 x true (onesL m) hc
    let x1 := upd x c (onesL m)
    have i1 : x1 i = l := by show upd x c _ i = l; rw [upd_other x c i _ hic]; exact hi
    have t1 : x1 t = lt := by show upd x c _ t = lt; rw [upd_other x c t _ htc]; exact ht
    have k1 : forall r, Nat.beq r c = false -> x1 r = x r := fun r h => upd_other x c r _ h
    cases l with
    | nil =>
      have s2 := irun1_pop_nil xs q (o + 1) i (o + 6) (o + 2) (o + 4) he.i1 x1 i1
      exact ⟨1 + 1, x1, le12 (m + 1), iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2, i1, t1,
        by show (upd x c (onesL m) c).length <= m + 1; rw [upd_same, len_ones]; exact Nat.le_succ m, fun r h1 _ _ => k1 r h1⟩
    | cons b l =>
      have s2 := irun1_pop_cons xs q (o + 1) i (o + 6) (o + 2) (o + 4) he.i1 x1 b l i1
      let x2 := upd x1 i l
      have t2 : x2 t = lt := by show upd x1 i l t = lt; rw [upd_other x1 i t l hti]; exact t1
      let x3 := upd x2 t (b :: lt)
      have c3 : x3 c = onesL m := by
        show upd x2 t _ c = _; rw [upd_other x2 t c _ hct]
        show upd x1 i l c = _; rw [upd_other x1 i c l (hcd' c i hic)]; exact upd_same x c _
      have i3 : x3 i = l := by show upd x2 t _ i = l; rw [upd_other x2 t i _ hit]; exact upd_same x1 i l
      have t3 : x3 t = b :: lt := upd_same x2 t _
      have k3 : forall r, Nat.beq r c = false -> Nat.beq r i = false -> Nat.beq r t = false -> x3 r = x r :=
        fun r h1 h2 h3 => by
          show upd x2 t _ r = x r; rw [upd_other x2 t r _ h3]
          show upd x1 i l r = x r; rw [upd_other x1 i r l h2]; exact k1 r h1
      have mid : IRuns xs q (1 + (1 + (1 + 1))) o x o x3 := by
        cases b with
        | false =>
          have s3 := irun1_push xs q (o + 2) t false he.i2 x2
          rw [t2] at s3
          exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
            (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 (irun1_jmp xs q (o + 3) o he.i3 x3)))
        | true =>
          have s3 := irun1_push xs q (o + 4) t true he.i4 x2
          rw [t2] at s3
          exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
            (iruns_seq xs q 1 1 _ _ _ _ _ _ s3 (irun1_jmp xs q (o + 5) o he.i5 x3)))
      obtain ⟨N, y, hN, R, yi, yt, yc, yk⟩ := tk_run1 xs q o c i t he hic htc hti hct hit m l (b :: lt) x3 c3 i3 t3
      refine ⟨1 + (1 + (1 + (1 + N))), y, e_p1 m N hN, ?_, yi, yt, Nat.le_trans yc (Nat.le_succ m),
        fun r h1 h2 h3 => by rw [yk r h1 h2 h3]; exact k3 r h1 h2 h3⟩
      have q1 := iruns_seq xs q _ N _ _ _ _ _ _ mid R
      have e : 1 + (1 + (1 + 1)) + N = 1 + (1 + (1 + (1 + N))) := by lib_nat
      rw [e] at q1; exact q1

theorem e_tk (m n N1 N2 : Nat) (h1 : N1 <= 4 * m + 2) (h2 : N2 <= 4 * (n + 0) + 1) : N1 + N2 <= 4 * m + 4 * n + 3 := by
  have e : 4 * m + 4 * n + 3 = (4 * m + 2) + (4 * (n + 0) + 1) := by lib_nat
  rw [e]; exact Nat.add_le_add h1 h2

/-- The whole gadget: d gets the top m bits of i in front, i is kept. -/
theorem tk_run (xs : List (List Bool)) (q : List IIns) (o c i d t e : Nat) (he : TkAt q o c i d t e)
    (hic : Nat.beq i c = false) (htc : Nat.beq t c = false) (hti : Nat.beq t i = false) (hct : Nat.beq c t = false)
    (hit : Nat.beq i t = false) (hdt : Nat.beq d t = false) (hid : Nat.beq i d = false) (hdi : Nat.beq d i = false)
    (hdc : Nat.beq d c = false)
    (m : Nat) (l ld : List Bool) (x : Nat -> List Bool) (hc : x c = onesL m) (hi : x i = l) (hd : x d = ld) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 4 * m + 4 * (tk m l).length + 3 /\ IRuns xs q N o x e y /\
      y i = l /\ y d = tk m l ++ ld /\ y t = [] /\ (y c).length <= m /\
      forall r, Nat.beq r c = false -> Nat.beq r i = false -> Nat.beq r d = false -> Nat.beq r t = false -> y r = x r := by
  obtain ⟨N1, y1, h1, R1, i1, t1, c1, k1⟩ := tk_run1 xs q o c i t he.p1 hic htc hti hct hit m l [] x hc hi ht
  have d1 : y1 d = ld := by rw [k1 d hdc hdi hdt]; exact hd
  obtain ⟨N2, y, h2, R2, yt, yi, yd, yk⟩ := p2_run xs q (o + 6) i d t e he.p2 hit hdt hid hdi (rA (tk m l) []) (dp m l) ld y1 t1 i1 d1
  rw [len_rA] at h2
  refine ⟨N1 + N2, y, e_tk m _ N1 N2 h1 h2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, ?_, ?_, yt,
    by rw [yk c (hcd' c i hic) (hcd' c d hdc) hct]; exact c1, ?_⟩
  · rw [yi, rA_rA]; exact tk_dp m l
  · rw [yd, rA_rA]; rfl
  · intro r a b c' d'
    rw [yk r b c' d', k1 r a b d']

end Found.Pnp1295

#print axioms Found.Pnp1295.e4
#print axioms Found.Pnp1295.p2_run
#print axioms Found.Pnp1295.len_ones
#print axioms Found.Pnp1295.e_p1
#print axioms Found.Pnp1295.le12
#print axioms Found.Pnp1295.tk_run1
#print axioms Found.Pnp1295.e_tk
#print axioms Found.Pnp1295.tk_run
