/-
  T330 piece 1346. found/Pnp1346 -- comparing a padded slot with a register (route (a)-2, step (viii),
  PNP_MAP note 91 progress 48, part (iv)): node values sit in slots of fixed width W, the cell codes
  followed by 00 codes (none cells). CmpRAtP is the gadget of Pnp1330 whose last instruction loops on
  false bits instead of asking for an empty register, so after the bits of the register any number of
  none cells is accepted. allN l says every cell is none, eqSP bs l says l is mapS bs followed by none
  cells (eqSP_sound, eqSP_comp with nN k the k none cells and appO the append of cell lists). crP_run:
  from bits u in r it ends at Y when eqSP (rA u []) l holds and at Nn otherwise, within 7 |u| + 2 |l| + 3
  steps, keeping the other registers but r, t and s, with t and s empty when it accepts. ChkAtP and
  chkP_run: the readout check of Pnp1332 with this comparison, within 5 n + 7 |u| + 2 |Lc| + 4 steps,
  at Y exactly when okCP holds; when it accepts c, s2, r and t are empty and s1 holds the rest of the
  source list).

  allN, eqSP, nN, appO, CmpRAtP, okCP, ChkAtP; allN_sound, eqSP_sound, eqSP_comp, rvP_run, tl_loop,
  crP_loop, crP_run, len_dropC', chkP_run.
    * allN, eqSP, nN, appO, CmpRAtP, okCP, ChkAtP; eqSP_sound, eqSP_comp, crP_run, chkP_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1332

namespace Found.Pnp1346

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA len_rA)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC)
open Found.Pnp1329 (cmpC CmpCAt cmpC_run)
open Found.Pnp1330 (mapS beqB beqB_eq)
open Found.Pnp70 (bsel)

/-- Every cell is none. -/
def allN : List (Option Bool) -> Bool
  | [] => true
  | none :: l => allN l
  | some _ :: _ => false

/-- The stored cells are some b for the bits, in order, followed by none cells. -/
def eqSP : List Bool -> List (Option Bool) -> Bool
  | [], l => allN l
  | _ :: _, [] => false
  | _ :: _, none :: _ => false
  | b :: bs, some c :: l => beqB b c && eqSP bs l

/-- k none cells. -/
def nN : Nat -> List (Option Bool)
  | 0 => []
  | k + 1 => none :: nN k

/-- Appending cell lists. -/
def appO : List (Option Bool) -> List (Option Bool) -> List (Option Bool)
  | [], m => m
  | c :: l, m => c :: appO l m

theorem allN_sound : forall l : List (Option Bool), allN l = true -> l = nN l.length
  | [], _ => rfl
  | none :: l, h => congrArg (List.cons none) (allN_sound l h)
  | some _ :: _, h => nomatch h

theorem eqSP_sound : forall (bs : List Bool) (l : List (Option Bool)), eqSP bs l = true ->
    Exists fun k => l = appO (mapS bs) (nN k)
  | [], l, h => ⟨l.length, allN_sound l h⟩
  | _ :: _, [], h => nomatch h
  | _ :: _, none :: _, h => nomatch h
  | b :: bs, some c :: l, h => by
    have h' : (beqB b c && eqSP bs l) = true := h
    cases hb : beqB b c with
    | false => rw [hb] at h'; exact nomatch h'
    | true =>
      rw [hb] at h'
      obtain ⟨k, hk⟩ := eqSP_sound bs l h'
      exact ⟨k, by rw [beqB_eq b c hb, hk]; rfl⟩

theorem allN_nN : forall k : Nat, allN (nN k) = true
  | 0 => rfl
  | k + 1 => allN_nN k

theorem eqSP_comp : forall (bs : List Bool) (k : Nat), eqSP bs (appO (mapS bs) (nN k)) = true
  | [], k => allN_nN k
  | b :: bs, k => by
    show (beqB b b && eqSP bs (appO (mapS bs) (nN k))) = true
    rw [Found.Pnp1332.beqB_refl, eqSP_comp bs k]; rfl

structure CmpRAtP (q : List IIns) (o r t s Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop r (o + 5) (o + 1) (o + 3)))
  i1 : inthI q (o + 1) = some (.base (.push t false))
  i2 : inthI q (o + 2) = some (.base (.jmp o))
  i3 : inthI q (o + 3) = some (.base (.push t true))
  i4 : inthI q (o + 4) = some (.base (.jmp o))
  i5 : inthI q (o + 5) = some (.base (.pop t (o + 10) (o + 6) (o + 8)))
  i6 : inthI q (o + 6) = some (.base (.pop s Nn Nn (o + 7)))
  i7 : inthI q (o + 7) = some (.base (.pop s Nn (o + 5) Nn))
  i8 : inthI q (o + 8) = some (.base (.pop s Nn Nn (o + 9)))
  i9 : inthI q (o + 9) = some (.base (.pop s Nn Nn (o + 5)))
  i10 : inthI q (o + 10) = some (.base (.pop s Y (o + 10) Nn))

/-- Reversing r onto t. -/
theorem rvP_run (xs : List (List Bool)) (q : List IIns) (o r t s Y Nn : Nat) (he : CmpRAtP q o r t s Y Nn)
    (hrt : Nat.beq r t = false) :
    forall (u lt : List Bool) (x : Nat -> List Bool), x r = u -> x t = lt ->
      Exists fun y => IRuns xs q (3 * u.length + 1) o x (o + 5) y /\ y r = [] /\ y t = rA u lt /\
        forall i, Nat.beq i r = false -> Nat.beq i t = false -> y i = x i
  | [], lt, x, hr, ht => ⟨x, irun1_pop_nil xs q o r (o + 5) _ _ he.i0 x hr, hr, ht, fun _ _ _ => rfl⟩
  | c :: u, lt, x, hr, ht => by
    have htr : Nat.beq t r = false := hcd' t r hrt
    have s1 := irun1_pop_cons xs q o r (o + 5) (o + 1) (o + 3) he.i0 x c u hr
    let x1 := upd x r u
    have t1 : x1 t = lt := by show upd x r _ t = _; rw [upd_other x r t _ htr]; exact ht
    let x2 := upd x1 t (c :: lt)
    have r2 : x2 r = u := by show upd x1 t _ r = _; rw [upd_other x1 t r _ hrt]; exact upd_same x r u
    have mid : IRuns xs q (1 + (1 + 1)) o x o x2 := by
      cases c with
      | false =>
        have s2 := irun1_push xs q (o + 1) t false he.i1 x1
        rw [t1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 2) o he.i2 x2))
      | true =>
        have s2 := irun1_push xs q (o + 3) t true he.i3 x1
        rw [t1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 4) o he.i4 x2))
    obtain ⟨y, R, yr, yt, yk⟩ := rvP_run xs q o r t s Y Nn he hrt u (c :: lt) x2 r2 (upd_same x1 t _)
    refine ⟨y, ?_, yr, yt, fun i h1 h2 => ?_⟩
    · have e : 3 * (u.length + 1) + 1 = (1 + (1 + 1)) + (3 * u.length + 1) := by lib_nat
      show IRuns xs q (3 * (u.length + 1) + 1) o x (o + 5) y
      rw [e]; exact iruns_seq xs q _ _ _ _ _ _ _ _ mid R
    · rw [yk i h1 h2]
      show upd x1 t _ i = x i; rw [upd_other x1 t i _ h2]; exact upd_other x r i _ h1

/-- The tail loop: the stored cells left must all be none. -/
theorem tl_loop (xs : List (List Bool)) (q : List IIns) (o r t s Y Nn : Nat) (he : CmpRAtP q o r t s Y Nn) :
    forall (l : List (Option Bool)) (x : Nat -> List Bool), x s = encC l ->
      Exists fun N => Exists fun y => N <= 2 * l.length + 1 /\ IRuns xs q N (o + 10) x (bsel (allN l) Y Nn) y /\
        (allN l = true -> y s = []) /\ forall i, Nat.beq i s = false -> y i = x i
  | [], x, hs => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q (o + 10) s Y _ _ he.i10 x hs, fun _ => hs, fun _ _ => rfl⟩
  | none :: l, x, hs => by
    have hs' : x s = false :: false :: encC l := hs
    have s1 := irun1_pop_cons xs q (o + 10) s Y _ _ he.i10 x false (false :: encC l) hs'
    have s2 := irun1_pop_cons xs q (o + 10) s Y _ _ he.i10 _ false (encC l) (upd_same x s _)
    obtain ⟨N, y, hN, R, ya, yk⟩ := tl_loop xs q o r t s Y Nn he l _ (upd_same _ s (encC l))
    refine ⟨1 + (1 + N), y, ?_, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
      fun h => ya h, fun i hi => by rw [yk i hi, upd_other _ s i _ hi, upd_other x s i _ hi]⟩
    have e : 2 * (l.length + 1) + 1 = 1 + (1 + (2 * l.length + 1)) := by lib_nat
    show 1 + (1 + N) <= 2 * (l.length + 1) + 1
    rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left hN 1) 1
  | some b :: l, x, hs => by
    have hs' : x s = true :: b :: encC l := hs
    exact ⟨1, _, Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_refl _),
      irun1_pop_cons xs q (o + 10) s Y _ _ he.i10 x true (b :: encC l) hs', (fun h => nomatch h),
      fun i hi => upd_other x s i _ hi⟩

/-- The checking loop: bits of t against the stored cells of s, then none cells. -/
theorem crP_loop (xs : List (List Bool)) (q : List IIns) (o r t s Y Nn : Nat) (he : CmpRAtP q o r t s Y Nn)
    (hts : Nat.beq t s = false) :
    forall (bs : List Bool) (l : List (Option Bool)) (x : Nat -> List Bool), x t = bs -> x s = encC l ->
      Exists fun N => Exists fun y => N <= 4 * bs.length + 2 * l.length + 2 /\
        IRuns xs q N (o + 5) x (bsel (eqSP bs l) Y Nn) y /\ (eqSP bs l = true -> y t = [] /\ y s = []) /\
        forall i, Nat.beq i t = false -> Nat.beq i s = false -> y i = x i
  | [], l, x, ht, hs => by
    have s1 := irun1_pop_nil xs q (o + 5) t (o + 10) _ _ he.i5 x ht
    obtain ⟨N, y, hN, R, ya, yk⟩ := tl_loop xs q o r t s Y Nn he l x hs
    refine ⟨1 + N, y, ?_, iruns_seq xs q 1 N _ _ _ _ _ _ s1 R, fun h => ⟨by rw [yk t hts]; exact ht, ya h⟩,
      fun i _ h2 => yk i h2⟩
    have e : 4 * 0 + 2 * l.length + 2 = 1 + (2 * l.length + 1) := by lib_nat
    show 1 + N <= 4 * 0 + 2 * l.length + 2
    rw [e]; exact Nat.add_le_add_left hN 1
  | b :: bs, l, x, ht, hs => by
    have hst : Nat.beq s t = false := hcd' s t hts
    have s1 := irun1_pop_cons xs q (o + 5) t (o + 10) (o + 6) (o + 8) he.i5 x b bs ht
    let x1 := upd x t bs
    have a1 : x1 s = encC l := by show upd x t _ s = _; rw [upd_other x t s _ hst]; exact hs
    have k1 : forall i, Nat.beq i t = false -> x1 i = x i := fun i h => upd_other x t i _ h
    have kk : forall (u v : List Bool) i, Nat.beq i t = false -> Nat.beq i s = false -> upd (upd x1 s u) s v i = x i :=
      fun u v i h1 h2 => by rw [upd_other _ s i _ h2, upd_other x1 s i _ h2]; exact k1 i h1
    have tt : forall u v : List Bool, upd (upd x1 s u) s v t = bs := fun u v => by
      rw [upd_other _ s t _ hts, upd_other x1 s t _ hts]; exact upd_same x t bs
    have e2 : 1 + 1 <= 4 * (bs.length + 1) + 2 * l.length + 2 :=
      Nat.le_trans (Nat.le_add_left 2 (4 * (bs.length + 1) + 2 * l.length)) (Nat.le_refl _)
    cases l with
    | nil =>
      refine ⟨1 + 1, x1, e2, ?_, (fun h => nomatch h), fun i h1 _ => k1 i h1⟩
      cases b with
      | false => exact iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_nil xs q (o + 6) s _ _ _ he.i6 x1 a1)
      | true => exact iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_nil xs q (o + 8) s _ _ _ he.i8 x1 a1)
    | cons c l =>
      have e4 : forall M, M <= 4 * bs.length + 2 * l.length + 2 ->
          1 + (1 + (1 + M)) <= 4 * (bs.length + 1) + 2 * (l.length + 1) + 2 := fun M hM => by
        have e : 4 * (bs.length + 1) + 2 * (l.length + 1) + 2 = 1 + (1 + (1 + (4 * bs.length + 2 * l.length + 2 + 3))) := by
          lib_nat
        rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_trans hM (Nat.le_add_right _ 3)) 1) 1) 1
      have f3 : 1 + (1 + 1) <= 4 * (bs.length + 1) + 2 * (l.length + 1) + 2 := e4 0 (Nat.zero_le _)
      have f2 : 1 + 1 <= 4 * (bs.length + 1) + 2 * (l.length + 1) + 2 := Nat.le_trans (Nat.le_succ _) f3
      cases c with
      | none =>
        refine ⟨1 + 1, upd x1 s (false :: encC l), f2, ?_, (fun h => nomatch h),
          fun i h1 h2 => by rw [upd_other x1 s i _ h2]; exact k1 i h1⟩
        cases b with
        | false => exact iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_cons xs q (o + 6) s _ _ _ he.i6 x1 false (false :: encC l) a1)
        | true => exact iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_cons xs q (o + 8) s _ _ _ he.i8 x1 false (false :: encC l) a1)
      | some c =>
        have a1' : x1 s = true :: c :: encC l := a1
        cases b with
        | false =>
          have s2 := irun1_pop_cons xs q (o + 6) s _ _ _ he.i6 x1 true (c :: encC l) a1'
          have s3 := irun1_pop_cons xs q (o + 7) s _ _ _ he.i7 _ c (encC l) (upd_same x1 s _)
          cases c with
          | false =>
            obtain ⟨N, y, hN, R, ya, yk⟩ := crP_loop xs q o r t s Y Nn he hts bs l _ (tt _ _) (upd_same _ s _)
            exact ⟨1 + (1 + (1 + N)), y, e4 N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
              (iruns_seq xs q 1 N _ _ _ _ _ _ s3 R)), fun h => ya h, fun i h1 h2 => by rw [yk i h1 h2]; exact kk _ _ i h1 h2⟩
          | true =>
            exact ⟨1 + (1 + 1), _, f3,
              iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 s3), (fun h => nomatch h),
              fun i h1 h2 => kk _ _ i h1 h2⟩
        | true =>
          have s2 := irun1_pop_cons xs q (o + 8) s _ _ _ he.i8 x1 true (c :: encC l) a1'
          have s3 := irun1_pop_cons xs q (o + 9) s _ _ _ he.i9 _ c (encC l) (upd_same x1 s _)
          cases c with
          | true =>
            obtain ⟨N, y, hN, R, ya, yk⟩ := crP_loop xs q o r t s Y Nn he hts bs l _ (tt _ _) (upd_same _ s _)
            exact ⟨1 + (1 + (1 + N)), y, e4 N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
              (iruns_seq xs q 1 N _ _ _ _ _ _ s3 R)), fun h => ya h, fun i h1 h2 => by rw [yk i h1 h2]; exact kk _ _ i h1 h2⟩
          | false =>
            exact ⟨1 + (1 + 1), _, f3,
              iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 s3), (fun h => nomatch h),
              fun i h1 h2 => kk _ _ i h1 h2⟩

/-- Comparing the padded stored cells with register r read bottom-up. -/
theorem crP_run (xs : List (List Bool)) (q : List IIns) (o r t s Y Nn : Nat) (he : CmpRAtP q o r t s Y Nn)
    (hrt : Nat.beq r t = false) (hts : Nat.beq t s = false) (hrs : Nat.beq r s = false)
    (u : List Bool) (l : List (Option Bool)) (x : Nat -> List Bool) (hr : x r = u) (ht : x t = []) (hs : x s = encC l) :
    Exists fun N => Exists fun y => N <= 7 * u.length + 2 * l.length + 3 /\
      IRuns xs q N o x (bsel (eqSP (rA u []) l) Y Nn) y /\ (eqSP (rA u []) l = true -> y t = [] /\ y s = []) /\
      y r = [] /\ forall i, Nat.beq i r = false -> Nat.beq i t = false -> Nat.beq i s = false -> y i = x i := by
  obtain ⟨y1, R1, y1r, y1t, y1k⟩ := rvP_run xs q o r t s Y Nn he hrt u [] x hr ht
  have y1s : y1 s = encC l := by rw [y1k s (hcd' s r hrs) (hcd' s t hts)]; exact hs
  obtain ⟨N, y, hN, R, ya, yk⟩ := crP_loop xs q o r t s Y Nn he hts (rA u []) l y1 y1t y1s
  refine ⟨3 * u.length + 1 + N, y, ?_, iruns_seq xs q _ N _ _ _ _ _ _ R1 R, ya, ?_, ?_⟩
  · rw [len_rA] at hN
    have e : 7 * u.length + 2 * l.length + 3 = 3 * u.length + 1 + (4 * (u.length + 0) + 2 * l.length + 2) := by lib_nat
    rw [e]; exact Nat.add_le_add_left hN _
  · rw [yk r hrt hrs]; exact y1r
  · intro i h1 h2 h3
    rw [yk i h2 h3]; exact y1k i h1 h2

/-- The readout check of one register against a padded slot. -/
def okCP (n : Nat) (l1 Lc : List (Option Bool)) (u : List Bool) : Bool :=
  cmpC n l1 Lc && eqSP (rA u []) (dropC n Lc)

structure ChkAtP (q : List IIns) (o c s1 s2 r t Y Nn : Nat) : Prop where
  cc : CmpCAt q o c s1 s2 (o + 10) Nn
  cr : CmpRAtP q (o + 10) r t s2 Y Nn

theorem len_dropC' : forall (n : Nat) (l : List (Option Bool)), (dropC n l).length <= l.length
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, _ :: l => Nat.le_trans (len_dropC' n l) (Nat.le_succ _)

/-- The readout check of one register against a padded slot. -/
theorem chkP_run (xs : List (List Bool)) (q : List IIns) (o c s1 s2 r t Y Nn : Nat) (he : ChkAtP q o c s1 s2 r t Y Nn)
    (h12 : Nat.beq s1 s2 = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hrt : Nat.beq r t = false) (hts : Nat.beq t s2 = false) (hrs : Nat.beq r s2 = false)
    (hcr : Nat.beq c r = false) (hct : Nat.beq c t = false) (h1r : Nat.beq s1 r = false) (h1t : Nat.beq s1 t = false)
    (n : Nat) (l1 Lc : List (Option Bool)) (u : List Bool) (x : Nat -> List Bool)
    (hc : x c = onesL n) (hs1 : x s1 = encC l1) (hs2 : x s2 = encC Lc) (hr : x r = u) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 5 * n + 7 * u.length + 2 * Lc.length + 4 /\
      IRuns xs q N o x (bsel (okCP n l1 Lc u) Y Nn) y /\
      (okCP n l1 Lc u = true -> y c = [] /\ y s1 = encC (dropC n l1) /\ y s2 = [] /\ y r = [] /\ y t = []) /\
      forall i, Nat.beq i c = false -> Nat.beq i s1 = false -> Nat.beq i s2 = false -> Nat.beq i r = false ->
        Nat.beq i t = false -> y i = x i := by
  obtain ⟨N1, y1, b1, R1, ok1, k1⟩ := cmpC_run xs q o c s1 s2 (o + 10) Nn he.cc h12 hc1 hc2 n l1 Lc x hc hs1 hs2
  cases hq : cmpC n l1 Lc with
  | false =>
    rw [hq] at R1
    refine ⟨N1, y1, Nat.le_trans b1 ?_, ?_, ?_, fun i a b c' _ _ => k1 i a b c'⟩
    · have e : 5 * n + 7 * u.length + 2 * Lc.length + 4 = 5 * n + 1 + (7 * u.length + 2 * Lc.length + 3) := by lib_nat
      rw [e]; exact Nat.le_add_right _ _
    · show IRuns xs q N1 o x (bsel (cmpC n l1 Lc && eqSP (rA u []) (dropC n Lc)) Y Nn) y1
      rw [hq]; exact R1
    · intro h
      have h' : (cmpC n l1 Lc && eqSP (rA u []) (dropC n Lc)) = true := h
      rw [hq] at h'; exact nomatch h'
  | true =>
    rw [hq] at R1
    have y1s2 : y1 s2 = encC (dropC n Lc) := (ok1 hq).2.1
    have y1r : y1 r = u := by rw [k1 r (hcd' r c hcr) (hcd' r s1 h1r) hrs]; exact hr
    have y1t : y1 t = [] := by rw [k1 t (hcd' t c hct) (hcd' t s1 h1t) hts]; exact ht
    obtain ⟨N2, y2, b2, R2, ya2, yr2, yk2⟩ := crP_run xs q (o + 10) r t s2 Y Nn he.cr hrt hts hrs u (dropC n Lc) y1 y1r y1t y1s2
    obtain ⟨_, _, y1c⟩ := ok1 hq
    have y1s1 : y1 s1 = encC (dropC n l1) := (ok1 hq).1
    refine ⟨N1 + N2, y2, ?_, ?_, ?_, ?_⟩
    · have e : 5 * n + 7 * u.length + 2 * Lc.length + 4 = 5 * n + 1 + (7 * u.length + 2 * Lc.length + 3) := by lib_nat
      rw [e]
      exact Nat.add_le_add b1 (Nat.le_trans b2 (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left 2 (len_dropC' n Lc)) _) 3))
    · show IRuns xs q _ o x (bsel (cmpC n l1 Lc && eqSP (rA u []) (dropC n Lc)) Y Nn) y2
      rw [hq]; exact iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
    · intro h
      have h' : (cmpC n l1 Lc && eqSP (rA u []) (dropC n Lc)) = true := h
      rw [hq] at h'
      obtain ⟨t2, s22⟩ := ya2 h'
      exact ⟨by rw [yk2 c hcr hct hc2]; exact y1c, by rw [yk2 s1 h1r h1t h12]; exact y1s1, s22, yr2, t2⟩
    · intro i a b c' d f
      rw [yk2 i d f c']; exact k1 i a b c'

end Found.Pnp1346

#print axioms Found.Pnp1346.allN_sound
#print axioms Found.Pnp1346.eqSP_sound
#print axioms Found.Pnp1346.allN_nN
#print axioms Found.Pnp1346.eqSP_comp
#print axioms Found.Pnp1346.rvP_run
#print axioms Found.Pnp1346.tl_loop
#print axioms Found.Pnp1346.crP_loop
#print axioms Found.Pnp1346.crP_run
#print axioms Found.Pnp1346.len_dropC'
#print axioms Found.Pnp1346.chkP_run
