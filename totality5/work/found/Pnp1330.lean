/-
  T330 piece 1330. found/Pnp1330 -- comparing stored cells with a register (route (a)-2, step (viii),
  PNP_MAP note 91 progress 45, part (c7): above the window bottom the claimed node value of a block is
  the final simulated register read bottom-up, each cell some b (outC, Pnp1259). The gadget CmpRAt
  q o r t s Y Nn is eleven instructions: it reverses r onto t (bottom first, rv_run), then pops t and
  checks each bit against the code some b of the next stored cell of s, and at the end checks that s
  is empty (cr_loop). eqS bs l is the pure check (l = mapS bs, eqS_sound). cr_run: from bits u in r it
  ends at Y when eqS (rA u []) l holds and at Nn otherwise, with r empty, within 7 |u| + 3 steps,
  keeping the other registers but t and s).

  mapS, beqB, eqS, CmpRAt; beqB_eq, eqS_sound, rv_run, cr_loop, cr_run.
    * mapS, eqS, CmpRAt; eqS_sound, cr_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1329

namespace Found.Pnp1330

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA len_rA)
open Found.Pnp1317 (encC)
open Found.Pnp70 (bsel)

def mapS : List Bool -> List (Option Bool)
  | [] => []
  | b :: bs => some b :: mapS bs

def beqB : Bool -> Bool -> Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

/-- The stored cells are some b for the bits, in order, and nothing more. -/
def eqS : List Bool -> List (Option Bool) -> Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | _ :: _, none :: _ => false
  | b :: bs, some c :: l => beqB b c && eqS bs l

theorem beqB_eq : forall (b c : Bool), beqB b c = true -> b = c
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => nomatch h
  | true, false, h => nomatch h

theorem eqS_sound : forall (bs : List Bool) (l : List (Option Bool)), eqS bs l = true -> l = mapS bs
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: _, none :: _, h => nomatch h
  | b :: bs, some c :: l, h => by
    cases hb : beqB b c with
    | false => rw [show eqS (b :: bs) (some c :: l) = (beqB b c && eqS bs l) from rfl, hb] at h; exact nomatch h
    | true =>
      rw [show eqS (b :: bs) (some c :: l) = (beqB b c && eqS bs l) from rfl, hb] at h
      rw [beqB_eq b c hb, eqS_sound bs l h]; rfl

structure CmpRAt (q : List IIns) (o r t s Y Nn : Nat) : Prop where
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
  i10 : inthI q (o + 10) = some (.base (.pop s Y Nn Nn))

/-- Reversing r onto t. -/
theorem rv_run (xs : List (List Bool)) (q : List IIns) (o r t s Y Nn : Nat) (he : CmpRAt q o r t s Y Nn)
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
    obtain ⟨y, R, yr, yt, yk⟩ := rv_run xs q o r t s Y Nn he hrt u (c :: lt) x2 r2 (upd_same x1 t _)
    refine ⟨y, ?_, yr, yt, fun i h1 h2 => ?_⟩
    · have e : 3 * (u.length + 1) + 1 = (1 + (1 + 1)) + (3 * u.length + 1) := by lib_nat
      show IRuns xs q (3 * (u.length + 1) + 1) o x (o + 5) y
      rw [e]; exact iruns_seq xs q _ _ _ _ _ _ _ _ mid R
    · rw [yk i h1 h2]
      show upd x1 t _ i = x i; rw [upd_other x1 t i _ h2]; exact upd_other x r i _ h1

/-- The checking loop: bits of t against the stored cells of s. -/
theorem cr_loop (xs : List (List Bool)) (q : List IIns) (o r t s Y Nn : Nat) (he : CmpRAt q o r t s Y Nn)
    (hts : Nat.beq t s = false) :
    forall (bs : List Bool) (l : List (Option Bool)) (x : Nat -> List Bool), x t = bs -> x s = encC l ->
      Exists fun N => Exists fun y => N <= 4 * bs.length + 2 /\ IRuns xs q N (o + 5) x (bsel (eqS bs l) Y Nn) y /\
        forall i, Nat.beq i t = false -> Nat.beq i s = false -> y i = x i
  | [], l, x, ht, hs => by
    have s1 := irun1_pop_nil xs q (o + 5) t (o + 10) _ _ he.i5 x ht
    cases l with
    | nil =>
      exact ⟨1 + 1, x, Nat.le_refl 2,
        iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_nil xs q (o + 10) s Y _ _ he.i10 x hs), fun _ _ _ => rfl⟩
    | cons c l =>
      cases c with
      | none =>
        exact ⟨1 + 1, _, Nat.le_refl 2,
          iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_cons xs q (o + 10) s Y _ _ he.i10 x false (false :: encC l) hs),
          fun i _ h2 => upd_other x s i _ h2⟩
      | some b =>
        exact ⟨1 + 1, _, Nat.le_refl 2,
          iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_cons xs q (o + 10) s Y _ _ he.i10 x true (b :: encC l) hs),
          fun i _ h2 => upd_other x s i _ h2⟩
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
      refine ⟨1 + 1, x1, e2, ?_,
        fun i h1 _ => k1 i h1⟩
      cases b with
      | false => exact iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_nil xs q (o + 6) s _ _ _ he.i6 x1 a1)
      | true => exact iruns_seq xs q 1 1 _ _ _ _ _ _ s1 (irun1_pop_nil xs q (o + 8) s _ _ _ he.i8 x1 a1)
    | cons c l =>
      cases c with
      | none =>
        refine ⟨1 + 1, upd x1 s (false :: encC l), e2, ?_,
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
            obtain ⟨N, y, hN, R, yk⟩ := cr_loop xs q o r t s Y Nn he hts bs l _ (tt _ _)
              (upd_same _ s _)
            exact ⟨1 + (1 + (1 + N)), y, e4 N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
              (iruns_seq xs q 1 N _ _ _ _ _ _ s3 R)), fun i h1 h2 => by rw [yk i h1 h2]; exact kk _ _ i h1 h2⟩
          | true =>
            exact ⟨1 + (1 + 1), _, Nat.le_trans (Nat.le_refl _) (e4 0 (Nat.zero_le _)) |> fun h => Nat.le_trans (Nat.le_of_eq rfl) h,
              iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 s3), fun i h1 h2 => kk _ _ i h1 h2⟩
        | true =>
          have s2 := irun1_pop_cons xs q (o + 8) s _ _ _ he.i8 x1 true (c :: encC l) a1'
          have s3 := irun1_pop_cons xs q (o + 9) s _ _ _ he.i9 _ c (encC l) (upd_same x1 s _)
          cases c with
          | true =>
            obtain ⟨N, y, hN, R, yk⟩ := cr_loop xs q o r t s Y Nn he hts bs l _ (tt _ _)
              (upd_same _ s _)
            exact ⟨1 + (1 + (1 + N)), y, e4 N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2
              (iruns_seq xs q 1 N _ _ _ _ _ _ s3 R)), fun i h1 h2 => by rw [yk i h1 h2]; exact kk _ _ i h1 h2⟩
          | false =>
            exact ⟨1 + (1 + 1), _, Nat.le_trans (Nat.le_refl _) (e4 0 (Nat.zero_le _)) |> fun h => Nat.le_trans (Nat.le_of_eq rfl) h,
              iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 s3), fun i h1 h2 => kk _ _ i h1 h2⟩

/-- Comparing the stored cells with register r read bottom-up. -/
theorem cr_run (xs : List (List Bool)) (q : List IIns) (o r t s Y Nn : Nat) (he : CmpRAt q o r t s Y Nn)
    (hrt : Nat.beq r t = false) (hts : Nat.beq t s = false) (hrs : Nat.beq r s = false)
    (u : List Bool) (l : List (Option Bool)) (x : Nat -> List Bool) (hr : x r = u) (ht : x t = []) (hs : x s = encC l) :
    Exists fun N => Exists fun y => N <= 7 * u.length + 3 /\ IRuns xs q N o x (bsel (eqS (rA u []) l) Y Nn) y /\
      y r = [] /\ forall i, Nat.beq i r = false -> Nat.beq i t = false -> Nat.beq i s = false -> y i = x i := by
  obtain ⟨y1, R1, y1r, y1t, y1k⟩ := rv_run xs q o r t s Y Nn he hrt u [] x hr ht
  have y1s : y1 s = encC l := by rw [y1k s (hcd' s r hrs) (hcd' s t hts)]; exact hs
  obtain ⟨N, y, hN, R, yk⟩ := cr_loop xs q o r t s Y Nn he hts (rA u []) l y1 y1t y1s
  refine ⟨3 * u.length + 1 + N, y, ?_, iruns_seq xs q _ N _ _ _ _ _ _ R1 R, ?_, ?_⟩
  · rw [len_rA] at hN
    have e : 7 * u.length + 3 = 3 * u.length + 1 + (4 * (u.length + 0) + 2) := by lib_nat
    rw [e]; exact Nat.add_le_add_left hN _
  · rw [yk r hrt hrs]; exact y1r
  · intro i h1 h2 h3; rw [yk i h2 h3]; exact y1k i h1 h2

end Found.Pnp1330

#print axioms Found.Pnp1330.beqB_eq
#print axioms Found.Pnp1330.eqS_sound
#print axioms Found.Pnp1330.rv_run
#print axioms Found.Pnp1330.cr_loop
#print axioms Found.Pnp1330.cr_run
