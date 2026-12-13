/-
  T330 piece 1313. found/Pnp1313 -- setting the counters of a loaded register (route (a)-2, step
  (viii), PNP_MAP note 91 progress 43, part (b3-8): before the checker runs a block of the clocked
  short-read translation (Pnp1304-1306) on a window, each simulated register r needs its counters,
  a ones above m and b ones below m with b + |r| = m + a and a = 0 or b = 0 (Pnp1305.Cnt). The gadget
  CntAt q o r t u A B e is sixteen instructions: pass one moves r onto t and, for each bit, takes a one
  from u (which starts with m ones) or, when u is empty, adds a one to A (ph1); pass two moves the
  ones left in u to B (ph2); pass three moves t back onto r (ph3). cnt_run: from l in r, m ones in u
  and t, A, B empty it ends at e with r = l, u and t empty and Cnt m l (A) (B), within
  9 |l| + 3 m + 3 steps, keeping every other register).

  CntAt, Dist5; ones_add, ph1, ph2, ph3, e_cnt, cnt_run.
    * CntAt; cnt_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1305
import found.Pnp1294

namespace Found.Pnp1313

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA rA_rA len_rA app_nil2)
open Found.Pnp1305 (Cnt)

structure CntAt (q : List IIns) (o r t u A B e : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop r (o + 8) (o + 1) (o + 3)))
  i1 : inthI q (o + 1) = some (.base (.push t false))
  i2 : inthI q (o + 2) = some (.base (.jmp (o + 5)))
  i3 : inthI q (o + 3) = some (.base (.push t true))
  i4 : inthI q (o + 4) = some (.base (.jmp (o + 5)))
  i5 : inthI q (o + 5) = some (.base (.pop u (o + 6) o o))
  i6 : inthI q (o + 6) = some (.base (.push A true))
  i7 : inthI q (o + 7) = some (.base (.jmp o))
  i8 : inthI q (o + 8) = some (.base (.pop u (o + 11) (o + 9) (o + 9)))
  i9 : inthI q (o + 9) = some (.base (.push B true))
  i10 : inthI q (o + 10) = some (.base (.jmp (o + 8)))
  i11 : inthI q (o + 11) = some (.base (.pop t e (o + 12) (o + 14)))
  i12 : inthI q (o + 12) = some (.base (.push r false))
  i13 : inthI q (o + 13) = some (.base (.jmp (o + 11)))
  i14 : inthI q (o + 14) = some (.base (.push r true))
  i15 : inthI q (o + 15) = some (.base (.jmp (o + 11)))

/-- The five registers of the gadget are distinct (both orders). -/
structure Dist5 (r t u A B : Nat) : Prop where
  rt : Nat.beq r t = false
  ru : Nat.beq r u = false
  rA' : Nat.beq r A = false
  rB : Nat.beq r B = false
  tu : Nat.beq t u = false
  tA : Nat.beq t A = false
  tB : Nat.beq t B = false
  uA : Nat.beq u A = false
  uB : Nat.beq u B = false
  AB : Nat.beq A B = false

theorem ones_add : forall (n k : Nat), true :: onesL (n + k) = onesL (n + (k + 1))
  | _, _ => rfl

theorem e6 (n N : Nat) (h : N <= 6 * n + 1) (s : Nat) (hs : s <= 6) : s + N <= 6 * (n + 1) + 1 := by
  have e : 6 * (n + 1) + 1 = 6 + (6 * n + 1) := by lib_nat
  rw [e]; exact Nat.add_le_add hs h

/-- Pass one: r moved onto t; each bit takes a one from u, or adds one to A when u is empty. -/
theorem ph1 (xs : List (List Bool)) (q : List IIns) (o r t u A B e : Nat) (he : CntAt q o r t u A B e)
    (hd : Dist5 r t u A B) :
    forall (l lt : List Bool) (au bu : Nat) (x : Nat -> List Bool), x r = l -> x t = lt -> x u = onesL bu ->
      x A = onesL au -> (au = 0 \/ bu = 0) ->
      Exists fun N => Exists fun y => Exists fun au' => Exists fun bu' => N <= 6 * l.length + 1 /\
        IRuns xs q N o x (o + 8) y /\ y r = [] /\ y t = rA l lt /\ y u = onesL bu' /\ y A = onesL au' /\
        bu' + l.length + au = bu + au' /\ (au' = 0 \/ bu' = 0) /\
        forall i, Nat.beq i r = false -> Nat.beq i t = false -> Nat.beq i u = false -> Nat.beq i A = false -> y i = x i
  | [], lt, au, bu, x, hr, ht, hu, hA, hz => ⟨1, x, au, bu, Nat.le_refl 1,
      irun1_pop_nil xs q o r (o + 8) (o + 1) (o + 3) he.i0 x hr, hr, ht, hu, hA, rfl, hz, fun _ _ _ _ _ => rfl⟩
  | c :: l, lt, au, bu, x, hr, ht, hu, hA, hz => by
    have s1 := irun1_pop_cons xs q o r (o + 8) (o + 1) (o + 3) he.i0 x c l hr
    let x1 := upd x r l
    have t1 : x1 t = lt := by show upd x r l t = lt; rw [upd_other x r t l (hcd' t r hd.rt)]; exact ht
    let x2 := upd x1 t (c :: lt)
    have r2 : x2 r = l := by show upd x1 t _ r = l; rw [upd_other x1 t r _ hd.rt]; exact upd_same x r l
    have t2 : x2 t = c :: lt := upd_same x1 t _
    have u2 : x2 u = onesL bu := by
      show upd x1 t _ u = _; rw [upd_other x1 t u _ (hcd' u t hd.tu)]
      show upd x r l u = _; rw [upd_other x r u l (hcd' u r hd.ru)]; exact hu
    have A2 : x2 A = onesL au := by
      show upd x1 t _ A = _; rw [upd_other x1 t A _ (hcd' A t hd.tA)]
      show upd x r l A = _; rw [upd_other x r A l (hcd' A r hd.rA')]; exact hA
    have k2 : forall i, Nat.beq i r = false -> Nat.beq i t = false -> x2 i = x i := fun i h1 h2 => by
      show upd x1 t _ i = x i; rw [upd_other x1 t i _ h2]; exact upd_other x r i l h1
    have mid : IRuns xs q (1 + (1 + 1)) o x (o + 5) x2 := by
      cases c with
      | false =>
        have s2 := irun1_push xs q (o + 1) t false he.i1 x1
        rw [t1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 2) (o + 5) he.i2 x2))
      | true =>
        have s2 := irun1_push xs q (o + 3) t true he.i3 x1
        rw [t1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 4) (o + 5) he.i4 x2))
    cases bu with
    | succ bu =>
      have s3 := irun1_pop_cons xs q (o + 5) u (o + 6) o o he.i5 x2 true (onesL bu) u2
      let x3 := upd x2 u (onesL bu)
      have r3 : x3 r = l := by show upd x2 u _ r = l; rw [upd_other x2 u r _ hd.ru]; exact r2
      have t3 : x3 t = c :: lt := by show upd x2 u _ t = _; rw [upd_other x2 u t _ hd.tu]; exact t2
      have A3 : x3 A = onesL au := by show upd x2 u _ A = _; rw [upd_other x2 u A _ (hcd' A u hd.uA)]; exact A2
      have hz' : au = 0 \/ bu = 0 := match hz with
        | Or.inl q => Or.inl q
        | Or.inr q => nomatch q
      obtain ⟨N, y, au', bu', hN, R, yr, yt, yu, yA, he', hz2, yk⟩ :=
        ph1 xs q o r t u A B e he hd l (c :: lt) au bu x3 r3 t3 (upd_same x2 u _) A3 hz'
      refine ⟨(1 + (1 + 1)) + (1 + N), y, au', bu', ?_,
        iruns_seq xs q _ _ _ _ _ _ _ _ mid (iruns_seq xs q 1 N _ _ _ _ _ _ s3 R), yr, yt, yu, yA, ?_, hz2, ?_⟩
      · have e : 6 * (l.length + 1) + 1 = 6 + (6 * l.length + 1) := by lib_nat
        show 3 + (1 + N) <= 6 * (l.length + 1) + 1
        rw [e, <- Nat.add_assoc]; exact Nat.add_le_add (Nat.le_of_ble_eq_true rfl) hN
      · show bu' + (l.length + 1) + au = bu + 1 + au'
        have e1 : bu' + (l.length + 1) + au = (bu' + l.length + au) + 1 := by lib_nat
        have e2 : bu + 1 + au' = (bu + au') + 1 := by lib_nat
        rw [e1, e2, he']
      · intro i h1 h2 h3 h4
        rw [yk i h1 h2 h3 h4]
        show upd x2 u _ i = x i; rw [upd_other x2 u i _ h3]; exact k2 i h1 h2
    | zero =>
      have s3 := irun1_pop_nil xs q (o + 5) u (o + 6) o o he.i5 x2 u2
      have s4 := irun1_push xs q (o + 6) A true he.i6 x2
      let x3 := upd x2 A (true :: x2 A)
      have s5 := irun1_jmp xs q (o + 7) o he.i7 x3
      have r3 : x3 r = l := by show upd x2 A _ r = l; rw [upd_other x2 A r _ hd.rA']; exact r2
      have t3 : x3 t = c :: lt := by show upd x2 A _ t = _; rw [upd_other x2 A t _ hd.tA]; exact t2
      have u3 : x3 u = onesL 0 := by show upd x2 A _ u = _; rw [upd_other x2 A u _ hd.uA]; exact u2
      have A3 : x3 A = onesL (au + 1) := by show upd x2 A _ A = _; rw [upd_same, A2]; rfl
      obtain ⟨N, y, au', bu', hN, R, yr, yt, yu, yA, he', hz2, yk⟩ :=
        ph1 xs q o r t u A B e he hd l (c :: lt) (au + 1) 0 x3 r3 t3 u3 A3 (Or.inr rfl)
      refine ⟨(1 + (1 + 1)) + (1 + (1 + (1 + N))), y, au', bu', ?_,
        iruns_seq xs q _ _ _ _ _ _ _ _ mid (iruns_seq xs q 1 _ _ _ _ _ _ _ s3 (iruns_seq xs q 1 _ _ _ _ _ _ _ s4
          (iruns_seq xs q 1 N _ _ _ _ _ _ s5 R))), yr, yt, yu, yA, ?_, hz2, ?_⟩
      · have e : 6 * (l.length + 1) + 1 = 6 + (6 * l.length + 1) := by lib_nat
        have e2 : 1 + (1 + 1) + (1 + (1 + (1 + N))) = 6 + N := by lib_nat
        show 1 + (1 + 1) + (1 + (1 + (1 + N))) <= 6 * (l.length + 1) + 1
        rw [e2, e]; exact Nat.add_le_add_left hN 6
      · show bu' + (l.length + 1) + au = 0 + au'
        have e1 : bu' + (l.length + 1) + au = bu' + l.length + (au + 1) := by lib_nat
        rw [e1]; exact he'
      · intro i h1 h2 h3 h4
        rw [yk i h1 h2 h3 h4]
        show upd x2 A _ i = x i; rw [upd_other x2 A i _ h4]; exact k2 i h1 h2

/-- Pass two: the ones left in u moved to B. -/
theorem ph2 (xs : List (List Bool)) (q : List IIns) (o r t u A B e : Nat) (he : CntAt q o r t u A B e)
    (hd : Dist5 r t u A B) :
    forall (bu k : Nat) (x : Nat -> List Bool), x u = onesL bu -> x B = onesL k ->
      Exists fun N => Exists fun y => N <= 3 * bu + 1 /\ IRuns xs q N (o + 8) x (o + 11) y /\
        y u = [] /\ y B = onesL (bu + k) /\ forall i, Nat.beq i u = false -> Nat.beq i B = false -> y i = x i
  | 0, k, x, hu, hB => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q (o + 8) u (o + 11) (o + 9) (o + 9) he.i8 x hu, hu,
      by rw [hB, Nat.zero_add], fun _ _ _ => rfl⟩
  | bu + 1, k, x, hu, hB => by
    have s1 := irun1_pop_cons xs q (o + 8) u (o + 11) (o + 9) (o + 9) he.i8 x true (onesL bu) hu
    let x1 := upd x u (onesL bu)
    have B1 : x1 B = onesL k := by show upd x u _ B = _; rw [upd_other x u B _ (hcd' B u hd.uB)]; exact hB
    have s2 := irun1_push xs q (o + 9) B true he.i9 x1
    let x2 := upd x1 B (true :: x1 B)
    have s3 := irun1_jmp xs q (o + 10) (o + 8) he.i10 x2
    have u2 : x2 u = onesL bu := by show upd x1 B _ u = _; rw [upd_other x1 B u _ hd.uB]; exact upd_same x u _
    have B2 : x2 B = onesL (k + 1) := by show upd x1 B _ B = _; rw [upd_same, B1]; rfl
    obtain ⟨N, y, hN, R, yu, yB, yk⟩ := ph2 xs q o r t u A B e he hd bu (k + 1) x2 u2 B2
    refine ⟨1 + (1 + (1 + N)), y, ?_, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
      (iruns_seq xs q 1 N _ _ _ _ _ _ s3 R)), yu, ?_, ?_⟩
    · have e : 3 * (bu + 1) + 1 = 1 + (1 + (1 + (3 * bu + 1))) := by lib_nat
      rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hN 1) 1) 1
    · rw [yB, Nat.add_right_comm bu 1 k]; rfl
    · intro i h1 h2
      rw [yk i h1 h2]
      show upd x1 B _ i = x i; rw [upd_other x1 B i _ h2]; exact upd_other x u i _ h1

/-- Pass three: t moved back onto r. -/
theorem ph3 (xs : List (List Bool)) (q : List IIns) (o r t u A B e : Nat) (he : CntAt q o r t u A B e)
    (hd : Dist5 r t u A B) :
    forall (lt lr : List Bool) (x : Nat -> List Bool), x t = lt -> x r = lr ->
      Exists fun N => Exists fun y => N <= 3 * lt.length + 1 /\ IRuns xs q N (o + 11) x e y /\
        y t = [] /\ y r = rA lt lr /\ forall i, Nat.beq i r = false -> Nat.beq i t = false -> y i = x i
  | [], lr, x, ht, hr => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q (o + 11) t e (o + 12) (o + 14) he.i11 x ht, ht, hr,
      fun _ _ _ => rfl⟩
  | c :: lt, lr, x, ht, hr => by
    have s1 := irun1_pop_cons xs q (o + 11) t e (o + 12) (o + 14) he.i11 x c lt ht
    let x1 := upd x t lt
    have r1 : x1 r = lr := by show upd x t lt r = lr; rw [upd_other x t r lt hd.rt]; exact hr
    let x2 := upd x1 r (c :: lr)
    have t2 : x2 t = lt := by show upd x1 r _ t = lt; rw [upd_other x1 r t _ (hcd' t r hd.rt)]; exact upd_same x t lt
    have r2 : x2 r = c :: lr := upd_same x1 r _
    have k2 : forall i, Nat.beq i r = false -> Nat.beq i t = false -> x2 i = x i := fun i h1 h2 => by
      show upd x1 r _ i = x i; rw [upd_other x1 r i _ h1]; exact upd_other x t i lt h2
    have mid : IRuns xs q (1 + (1 + 1)) (o + 11) x (o + 11) x2 := by
      cases c with
      | false =>
        have s2 := irun1_push xs q (o + 12) r false he.i12 x1
        rw [r1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 13) (o + 11) he.i13 x2))
      | true =>
        have s2 := irun1_push xs q (o + 14) r true he.i14 x1
        rw [r1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 15) (o + 11) he.i15 x2))
    obtain ⟨N, y, hN, R, yt, yr, yk⟩ := ph3 xs q o r t u A B e he hd lt (c :: lr) x2 t2 r2
    refine ⟨(1 + (1 + 1)) + N, y, ?_, iruns_seq xs q _ N _ _ _ _ _ _ mid R, yt, yr, fun i h1 h2 => by rw [yk i h1 h2]; exact k2 i h1 h2⟩
    have e : 3 * (lt.length + 1) + 1 = 3 + (3 * lt.length + 1) := by lib_nat
    show 1 + (1 + 1) + N <= 3 * (lt.length + 1) + 1
    rw [e]; exact Nat.add_le_add_left hN 3

theorem e_cnt (n m N1 N2 N3 : Nat) (h1 : N1 <= 6 * n + 1) (h2 : N2 <= 3 * m + 1) (h3 : N3 <= 3 * n + 1) :
    N1 + (N2 + N3) <= 9 * n + 3 * m + 3 := by
  have e : 9 * n + 3 * m + 3 = (6 * n + 1) + ((3 * m + 1) + (3 * n + 1)) := by lib_nat
  rw [e]; exact Nat.add_le_add h1 (Nat.add_le_add h2 h3)

/-- The counters of a register, set from m ones. -/
theorem cnt_run (xs : List (List Bool)) (q : List IIns) (o r t u A B e : Nat) (he : CntAt q o r t u A B e)
    (hd : Dist5 r t u A B) (m : Nat) (l : List Bool) (x : Nat -> List Bool) (hr : x r = l) (ht : x t = [])
    (hu : x u = onesL m) (hA : x A = []) (hB : x B = []) :
    Exists fun N => Exists fun y => N <= 9 * l.length + 3 * m + 3 /\ IRuns xs q N o x e y /\
      y r = l /\ y t = [] /\ y u = [] /\ Cnt m l (y A) (y B) /\
      forall i, Nat.beq i r = false -> Nat.beq i t = false -> Nat.beq i u = false -> Nat.beq i A = false ->
        Nat.beq i B = false -> y i = x i := by
  obtain ⟨N1, y1, au, bu, h1, R1, r1, t1, u1, A1, he1, hz1, k1⟩ :=
    ph1 xs q o r t u A B e he hd l [] 0 m x hr ht hu hA (Or.inl rfl)
  have B1 : y1 B = onesL 0 := by rw [k1 B (hcd' B r hd.rB) (hcd' B t hd.tB) (hcd' B u hd.uB) (hcd' B A hd.AB)]; exact hB
  obtain ⟨N2, y2, h2, R2, u2, B2, k2⟩ := ph2 xs q o r t u A B e he hd bu 0 y1 u1 B1
  have t2 : y2 t = rA l [] := by rw [k2 t hd.tu hd.tB]; exact t1
  have r2 : y2 r = [] := by rw [k2 r hd.ru hd.rB]; exact r1
  obtain ⟨N3, y3, h3, R3, t3, r3, k3⟩ := ph3 xs q o r t u A B e he hd (rA l []) [] y2 t2 r2
  have hbu : bu <= m := by
    cases hz1 with
    | inl q =>
      have q1 := he1
      rw [q] at q1
      exact Nat.le_trans (Nat.le_add_right bu l.length) (Nat.le_of_eq q1)
    | inr q => rw [q]; exact Nat.zero_le m
  refine ⟨N1 + (N2 + N3), y3, ?_, iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 N3 _ _ _ _ _ _ R2 R3),
    ?_, t3, ?_, ?_, ?_⟩
  · rw [len_rA] at h3
    exact e_cnt l.length m N1 N2 N3 h1 (Nat.le_trans h2 (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hbu) 1))
      (by rw [Nat.add_zero] at h3; exact h3)
  · rw [r3, rA_rA, app_nil2]; rfl
  · rw [k3 u (hcd' u r hd.ru) (hcd' u t hd.tu)]; exact u2
  · rw [k3 A (hcd' A r hd.rA') (hcd' A t hd.tA), k3 B (hcd' B r hd.rB) (hcd' B t hd.tB),
      k2 A (hcd' A u hd.uA) hd.AB, B2, A1]
    exact ⟨au, bu + 0, rfl, rfl, he1, hz1⟩
  · intro i h1' h2' h3' h4' h5'
    rw [k3 i h1' h2', k2 i h3' h5', k1 i h1' h2' h3' h4']

end Found.Pnp1313

#print axioms Found.Pnp1313.ones_add
#print axioms Found.Pnp1313.e6
#print axioms Found.Pnp1313.ph1
#print axioms Found.Pnp1313.ph2
#print axioms Found.Pnp1313.ph3
#print axioms Found.Pnp1313.e_cnt
#print axioms Found.Pnp1313.cnt_run
