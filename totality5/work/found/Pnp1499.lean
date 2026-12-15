/-
  T330 piece 1499. found/Pnp1499 -- the strict compare with its final registers (route (a)-2,
  PNP_MAP note 91 progress 129): the strict readout of the goal block (okOS, Pnp1498) runs the
  strict register compare CmpRAt (Pnp1330) inside ChkAt (Pnp1332), but cr_run and chk_run do not
  say what is left in the work registers after an accepting run, which the readout device needs to
  go on. crS_loop is the checking loop of Pnp1330.cr_loop with that conclusion added (t and s empty
  when eqS holds), crS_run the full compare (r, t and s empty), chkS_run the full strict readout
  check with the same conclusions as Pnp1346.chkP_run (counter, both cell registers, r and t).

  crS_loop, crS_run, chkS_run.
    * crS_run, chkS_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1498

namespace Found.Pnp1499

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
open Found.Pnp1330 (eqS CmpRAt rv_run)
open Found.Pnp1332 (okC ChkAt)
open Found.Pnp70 (bsel)

/-- The checking loop with the final registers t and s on acceptance. -/
theorem crS_loop (xs : List (List Bool)) (q : List IIns) (o r t s Y Nn : Nat) (he : CmpRAt q o r t s Y Nn)
    (hts : Nat.beq t s = false) :
    forall (bs : List Bool) (l : List (Option Bool)) (x : Nat -> List Bool), x t = bs -> x s = encC l ->
      Exists fun N => Exists fun y => N <= 4 * bs.length + 2 /\ IRuns xs q N (o + 5) x (bsel (eqS bs l) Y Nn) y /\
        (eqS bs l = true -> y t = [] /\ y s = []) /\
        forall i, Nat.beq i t = false -> Nat.beq i s = false -> y i = x i
  | [], l, x, ht, hs => by
    have s1 := irun1_pop_nil xs q (o + 5) t (o + 10) _ _ he.i5 x ht
    cases l with
    | nil =>
      exact ⟨1 + 1, x, Nat.le_refl 2,
        iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_nil xs q (o + 10) s Y _ _ he.i10 x hs), fun _ => ⟨ht, hs⟩,
        fun _ _ _ => rfl⟩
    | cons c l =>
      cases c with
      | none =>
        exact ⟨1 + 1, _, Nat.le_refl 2,
          iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_cons xs q (o + 10) s Y _ _ he.i10 x false (false :: encC l) hs),
          (fun h => nomatch h), fun i _ h2 => upd_other x s i _ h2⟩
      | some b =>
        exact ⟨1 + 1, _, Nat.le_refl 2,
          iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_cons xs q (o + 10) s Y _ _ he.i10 x true (b :: encC l) hs),
          (fun h => nomatch h), fun i _ h2 => upd_other x s i _ h2⟩
  | b :: bs, l, x, ht, hs => by
    have hst : Nat.beq s t = false := hcd' s t hts
    have s1 := irun1_pop_cons xs q (o + 5) t (o + 10) (o + 6) (o + 8) he.i5 x b bs ht
    let x1 := upd x t bs
    have a1 : x1 s = encC l := by show upd x t _ s = _; rw [upd_other x t s _ hst]; exact hs
    have k1 : forall i, Nat.beq i t = false -> x1 i = x i := fun i h => upd_other x t i _ h
    have kk : forall (u v : List Bool) i, Nat.beq i t = false -> Nat.beq i s = false -> upd (upd x1 s u) s v i = x i :=
      fun u v i h1 h2 => by rw [upd_other _ s i _ h2, upd_other x1 s i _ h2]; exact k1 i h1
    have e4 : forall M, M <= 4 * bs.length + 2 -> 1 + (1 + (1 + M)) <= 4 * (bs.length + 1) + 2 := fun M hM => by
      have e : 4 * (bs.length + 1) + 2 = 1 + (1 + (1 + (4 * bs.length + 2 + 1))) := by lib_nat
      rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_trans hM (Nat.le_succ _)) 1) 1) 1
    have tt : forall u v : List Bool, upd (upd x1 s u) s v t = bs := fun u v => by
      rw [upd_other _ s t _ hts, upd_other x1 s t _ hts]; exact upd_same x t bs
    have e2 : 1 + 1 <= 4 * (bs.length + 1) + 2 := Nat.le_trans (Nat.le_succ 2 |> fun _ => Nat.le_refl 2) (Nat.le_add_left 2 _)
    have e3 : 1 + (1 + 1) <= 4 * (bs.length + 1) + 2 := e4 0 (Nat.zero_le _)
    cases l with
    | nil =>
      refine ⟨1 + 1, x1, e2, ?_, (fun h => nomatch h),
        fun i h1 _ => k1 i h1⟩
      cases b with
      | false => exact iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_nil xs q (o + 6) s _ _ _ he.i6 x1 a1)
      | true => exact iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_nil xs q (o + 8) s _ _ _ he.i8 x1 a1)
    | cons c l =>
      cases c with
      | none =>
        refine ⟨1 + 1, upd x1 s (false :: encC l), e2, ?_, (fun h => nomatch h),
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
            obtain ⟨N, y, hN, R, ya, yk⟩ := crS_loop xs q o r t s Y Nn he hts bs l _ (tt _ _)
              (upd_same _ s _)
            exact ⟨1 + (1 + (1 + N)), y, e4 N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
              (iruns_seq xs q 1 N _ _ _ _ _ _ s3 R)), fun h => ya h, fun i h1 h2 => by rw [yk i h1 h2]; exact kk _ _ i h1 h2⟩
          | true =>
            exact ⟨1 + (1 + 1), _, Nat.le_trans (Nat.le_refl _) (e4 0 (Nat.zero_le _)) |> fun h => Nat.le_trans (Nat.le_of_eq rfl) h,
              iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 s3), (fun h => nomatch h),
              fun i h1 h2 => kk _ _ i h1 h2⟩
        | true =>
          have s2 := irun1_pop_cons xs q (o + 8) s _ _ _ he.i8 x1 true (c :: encC l) a1'
          have s3 := irun1_pop_cons xs q (o + 9) s _ _ _ he.i9 _ c (encC l) (upd_same x1 s _)
          cases c with
          | true =>
            obtain ⟨N, y, hN, R, ya, yk⟩ := crS_loop xs q o r t s Y Nn he hts bs l _ (tt _ _)
              (upd_same _ s _)
            exact ⟨1 + (1 + (1 + N)), y, e4 N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
              (iruns_seq xs q 1 N _ _ _ _ _ _ s3 R)), fun h => ya h, fun i h1 h2 => by rw [yk i h1 h2]; exact kk _ _ i h1 h2⟩
          | false =>
            exact ⟨1 + (1 + 1), _, Nat.le_trans (Nat.le_refl _) (e4 0 (Nat.zero_le _)) |> fun h => Nat.le_trans (Nat.le_of_eq rfl) h,
              iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 s3), (fun h => nomatch h),
              fun i h1 h2 => kk _ _ i h1 h2⟩

/-- The strict register compare with its final registers. -/
theorem crS_run (xs : List (List Bool)) (q : List IIns) (o r t s Y Nn : Nat) (he : CmpRAt q o r t s Y Nn)
    (hrt : Nat.beq r t = false) (hts : Nat.beq t s = false) (hrs : Nat.beq r s = false)
    (u : List Bool) (l : List (Option Bool)) (x : Nat -> List Bool) (hr : x r = u) (ht : x t = []) (hs : x s = encC l) :
    Exists fun N => Exists fun y => N <= 7 * u.length + 3 /\ IRuns xs q N o x (bsel (eqS (rA u []) l) Y Nn) y /\
      (eqS (rA u []) l = true -> y t = [] /\ y s = []) /\
      y r = [] /\ forall i, Nat.beq i r = false -> Nat.beq i t = false -> Nat.beq i s = false -> y i = x i := by
  obtain ⟨y1, R1, y1r, y1t, y1k⟩ := rv_run xs q o r t s Y Nn he hrt u [] x hr ht
  have y1s : y1 s = encC l := by rw [y1k s (hcd' s r hrs) (hcd' s t hts)]; exact hs
  obtain ⟨N, y, hN, R, ya, yk⟩ := crS_loop xs q o r t s Y Nn he hts (rA u []) l y1 y1t y1s
  refine ⟨3 * u.length + 1 + N, y, ?_, iruns_seq xs q _ N _ _ _ _ _ _ R1 R, ya, ?_, ?_⟩
  · rw [len_rA] at hN
    have e : 7 * u.length + 3 = 3 * u.length + 1 + (4 * (u.length + 0) + 2) := by lib_nat
    rw [e]; exact Nat.add_le_add_left hN _
  · rw [yk r hrt hrs]; exact y1r
  · intro i h1 h2 h3; rw [yk i h2 h3]; exact y1k i h1 h2

/-- The strict readout check of one register with its final registers. -/
theorem chkS_run (xs : List (List Bool)) (q : List IIns) (o c s1 s2 r t Y Nn : Nat) (he : ChkAt q o c s1 s2 r t Y Nn)
    (h12 : Nat.beq s1 s2 = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hrt : Nat.beq r t = false) (hts : Nat.beq t s2 = false) (hrs : Nat.beq r s2 = false)
    (hcr : Nat.beq c r = false) (hct : Nat.beq c t = false) (h1r : Nat.beq s1 r = false) (h1t : Nat.beq s1 t = false)
    (n : Nat) (l1 Lc : List (Option Bool)) (u : List Bool) (x : Nat -> List Bool)
    (hc : x c = onesL n) (hs1 : x s1 = encC l1) (hs2 : x s2 = encC Lc) (hr : x r = u) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 5 * n + 7 * u.length + 4 /\
      IRuns xs q N o x (bsel (okC n l1 Lc u) Y Nn) y /\
      (okC n l1 Lc u = true -> y c = [] /\ y s1 = encC (dropC n l1) /\ y s2 = [] /\ y r = [] /\ y t = []) /\
      forall i, Nat.beq i c = false -> Nat.beq i s1 = false -> Nat.beq i s2 = false -> Nat.beq i r = false ->
        Nat.beq i t = false -> y i = x i := by
  obtain ⟨N1, y1, b1, R1, ok1, k1⟩ := cmpC_run xs q o c s1 s2 (o + 10) Nn he.cc h12 hc1 hc2 n l1 Lc x hc hs1 hs2
  cases hq : cmpC n l1 Lc with
  | false =>
    rw [hq] at R1
    refine ⟨N1, y1, Nat.le_trans b1 ?_, ?_, ?_, fun i a b c' _ _ => k1 i a b c'⟩
    · have e : 5 * n + 7 * u.length + 4 = 5 * n + 1 + (7 * u.length + 3) := by lib_nat
      rw [e]; exact Nat.le_add_right _ _
    · show IRuns xs q N1 o x (bsel (cmpC n l1 Lc && eqS (rA u []) (dropC n Lc)) Y Nn) y1
      rw [hq]; exact R1
    · intro h
      have h' : (cmpC n l1 Lc && eqS (rA u []) (dropC n Lc)) = true := h
      rw [hq] at h'; exact nomatch h'
  | true =>
    rw [hq] at R1
    have y1s2 : y1 s2 = encC (dropC n Lc) := (ok1 hq).2.1
    have y1r : y1 r = u := by rw [k1 r (hcd' r c hcr) (hcd' r s1 h1r) hrs]; exact hr
    have y1t : y1 t = [] := by rw [k1 t (hcd' t c hct) (hcd' t s1 h1t) hts]; exact ht
    obtain ⟨N2, y2, b2, R2, ya2, yr2, yk2⟩ := crS_run xs q (o + 10) r t s2 Y Nn he.cr hrt hts hrs u (dropC n Lc) y1 y1r y1t y1s2
    obtain ⟨_, _, y1c⟩ := ok1 hq
    have y1s1 : y1 s1 = encC (dropC n l1) := (ok1 hq).1
    refine ⟨N1 + N2, y2, ?_, ?_, ?_, ?_⟩
    · have e : 5 * n + 7 * u.length + 4 = 5 * n + 1 + (7 * u.length + 3) := by lib_nat
      rw [e]; exact Nat.add_le_add b1 b2
    · show IRuns xs q _ o x (bsel (cmpC n l1 Lc && eqS (rA u []) (dropC n Lc)) Y Nn) y2
      rw [hq]; exact iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
    · intro h
      have h' : (cmpC n l1 Lc && eqS (rA u []) (dropC n Lc)) = true := h
      rw [hq] at h'
      obtain ⟨t2, s22⟩ := ya2 h'
      exact ⟨by rw [yk2 c hcr hct hc2]; exact y1c, by rw [yk2 s1 h1r h1t h12]; exact y1s1, s22, yr2, t2⟩
    · intro i a b c' d f
      rw [yk2 i d f c']; exact k1 i a b c'

end Found.Pnp1499

#print axioms Found.Pnp1499.crS_loop
#print axioms Found.Pnp1499.crS_run
#print axioms Found.Pnp1499.chkS_run
