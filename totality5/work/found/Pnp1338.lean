/-
  T330 piece 1338. found/Pnp1338 -- checking the format of an inline cell list (route (a)-2, step
  (viii), PNP_MAP note 91 progress 47, part (c2): the source lists of a block record are stored in the
  witness as cell codes (none = 00, some b = 1b, Pnp1317), and the window loader and the readout check
  are specified only on such codes. A dishonest witness may store the unused code 01 or an odd number
  of bits, so the checker first checks the format. ValCAt q o s t Y Nn is seventeen instructions: it
  moves s onto t two bits at a time, leaving to Nn on a pair 01 or a lone last bit, then moves t back.
  val_run: from bits l in s and t empty it ends at bsel (validB l) Y Nn within 6 |l| + 2 steps; when
  it accepts, s holds l again, t is empty and l = encC (decC l) (enc_dec), so the lemmas on encC
  apply; every register but s and t is kept).

  validB, decC, ValCAt, VL; enc_dec, step2, val_loop, mv_run, val_run.
    * validB, decC, ValCAt; enc_dec, val_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1337

namespace Found.Pnp1338

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA rA_rA app_nil2)
open Found.Pnp1317 (encC)
open Found.Pnp70 (bsel)

/-- The bits are a list of cell codes. -/
def validB : List Bool -> Bool
  | [] => true
  | [false] => false
  | [true] => false
  | false :: false :: l => validB l
  | false :: true :: _ => false
  | true :: false :: l => validB l
  | true :: true :: l => validB l

/-- The cells the codes stand for. -/
def decC : List Bool -> List (Option Bool)
  | [] => []
  | [false] => []
  | [true] => []
  | false :: false :: l => none :: decC l
  | false :: true :: _ => []
  | true :: false :: l => some false :: decC l
  | true :: true :: l => some true :: decC l

theorem enc_dec : forall l : List Bool, validB l = true -> encC (decC l) = l
  | [], _ => rfl
  | [false], h => nomatch h
  | [true], h => nomatch h
  | false :: false :: l, h => by
    show false :: false :: encC (decC l) = _; rw [enc_dec l h]
  | false :: true :: _, h => nomatch h
  | true :: false :: l, h => by
    show true :: false :: encC (decC l) = _; rw [enc_dec l h]
  | true :: true :: l, h => by
    show true :: true :: encC (decC l) = _; rw [enc_dec l h]

structure ValCAt (q : List IIns) (o s t Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop s (o + 12) (o + 1) (o + 5)))
  i1 : inthI q (o + 1) = some (.base (.pop s Nn (o + 2) Nn))
  i2 : inthI q (o + 2) = some (.base (.push t false))
  i3 : inthI q (o + 3) = some (.base (.push t false))
  i4 : inthI q (o + 4) = some (.base (.jmp o))
  i5 : inthI q (o + 5) = some (.base (.pop s Nn (o + 6) (o + 9)))
  i6 : inthI q (o + 6) = some (.base (.push t true))
  i7 : inthI q (o + 7) = some (.base (.push t false))
  i8 : inthI q (o + 8) = some (.base (.jmp o))
  i9 : inthI q (o + 9) = some (.base (.push t true))
  i10 : inthI q (o + 10) = some (.base (.push t true))
  i11 : inthI q (o + 11) = some (.base (.jmp o))
  i12 : inthI q (o + 12) = some (.base (.pop t Y (o + 13) (o + 15)))
  i13 : inthI q (o + 13) = some (.base (.push s false))
  i14 : inthI q (o + 14) = some (.base (.jmp (o + 12)))
  i15 : inthI q (o + 15) = some (.base (.push s true))
  i16 : inthI q (o + 16) = some (.base (.jmp (o + 12)))

/-- What the checking pass gives for the bits l from accumulator acc. -/
def VL (xs : List (List Bool)) (q : List IIns) (o s t Nn : Nat) (l acc : List Bool) (x : Nat -> List Bool) : Prop :=
  Exists fun N => Exists fun y => N <= 3 * l.length + 1 /\ IRuns xs q N o x (bsel (validB l) (o + 12) Nn) y /\
    (validB l = true -> y s = [] /\ y t = rA l acc) /\
    forall i, Nat.beq i s = false -> Nat.beq i t = false -> y i = x i

/-- One honest pair: pop, pop, push, push, jump, then the rest. -/
theorem step2 (xs : List (List Bool)) (q : List IIns) (o s t Nn : Nat) (hst : Nat.beq s t = false)
    (b1 b2 : Bool) (l acc : List Bool) (x : Nat -> List Bool) (ht : x t = acc)
    (p1 p2 : Nat) (c1 c2 : Bool)
    (r1 : IRuns xs q 1 o x p1 (upd x s (b2 :: l)))
    (r2 : IRuns xs q 1 p1 (upd x s (b2 :: l)) p2 (upd (upd x s (b2 :: l)) s l))
    (i1 : inthI q p2 = some (.base (.push t c1))) (i2 : inthI q (p2 + 1) = some (.base (.push t c2)))
    (i3 : inthI q (p2 + 2) = some (.base (.jmp o)))
    (hv : validB (b1 :: b2 :: l) = validB l) (hr : rA (b1 :: b2 :: l) acc = rA l (c2 :: c1 :: acc))
    (IH : forall (acc' : List Bool) (x' : Nat -> List Bool), x' s = l -> x' t = acc' -> VL xs q o s t Nn l acc' x') :
    VL xs q o s t Nn (b1 :: b2 :: l) acc x := by
  have hts : Nat.beq t s = false := hcd' t s hst
  let x2 := upd (upd x s (b2 :: l)) s l
  have x2t : x2 t = acc := by
    show upd (upd x s _) s l t = acc; rw [upd_other _ s t _ hts, upd_other x s t _ hts]; exact ht
  have r3 := irun1_push xs q p2 t c1 i1 x2
  rw [x2t] at r3
  have r4 := irun1_push xs q (p2 + 1) t c2 i2 (upd x2 t (c1 :: acc))
  rw [upd_same x2 t] at r4
  have r5 := irun1_jmp xs q (p2 + 2) o i3 (upd (upd x2 t (c1 :: acc)) t (c2 :: c1 :: acc))
  let x5 := upd (upd x2 t (c1 :: acc)) t (c2 :: c1 :: acc)
  have x5s : x5 s = l := by
    show upd (upd x2 t _) t _ s = l; rw [upd_other _ t s _ hst, upd_other x2 t s _ hst]; exact upd_same _ s l
  obtain ⟨N, y, bN, R, yok, yk⟩ := IH (c2 :: c1 :: acc) x5 x5s (upd_same _ t _)
  refine ⟨1 + (1 + (1 + (1 + (1 + N)))), y, ?_, ?_, ?_, ?_⟩
  · have e : 3 * (b1 :: b2 :: l).length + 1 = 5 + (3 * l.length + 1) + 1 := by
      show 3 * (l.length + 1 + 1) + 1 = _; lib_nat
    rw [e]
    have e2 : 1 + (1 + (1 + (1 + (1 + N)))) = 5 + N := by lib_nat
    rw [e2]; exact Nat.le_trans (Nat.add_le_add_left bN 5) (Nat.le_succ _)
  · rw [hv]
    exact iruns_seq xs q 1 _ _ _ _ _ _ _ r1 (iruns_seq xs q 1 _ _ _ _ _ _ _ r2 (iruns_seq xs q 1 _ _ _ _ _ _ _ r3
      (iruns_seq xs q 1 _ _ _ _ _ _ _ r4 (iruns_seq xs q 1 N _ _ _ _ _ _ r5 R))))
  · intro h; rw [hv] at h; rw [hr]; exact yok h
  · intro i h1 h2
    rw [yk i h1 h2]
    show upd (upd x2 t _) t _ i = x i
    rw [upd_other _ t i _ h2, upd_other x2 t i _ h2]
    show upd (upd x s _) s l i = x i
    rw [upd_other _ s i _ h1]; exact upd_other x s i _ h1

/-- The checking pass: pairs of s onto t. -/
theorem val_loop (xs : List (List Bool)) (q : List IIns) (o s t Y Nn : Nat) (he : ValCAt q o s t Y Nn)
    (hst : Nat.beq s t = false) :
    forall (l acc : List Bool) (x : Nat -> List Bool), x s = l -> x t = acc -> VL xs q o s t Nn l acc x
  | [], acc, x, hs, ht => ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q o s (o + 12) _ _ he.i0 x hs,
      fun _ => ⟨hs, ht⟩, fun _ _ _ => rfl⟩
  | [false], acc, x, hs, ht => by
    have s1 := irun1_pop_cons xs q o s (o + 12) _ _ he.i0 x false [] hs
    have s2 := irun1_pop_nil xs q (o + 1) s Nn (o + 2) Nn he.i1 _ (upd_same x s [])
    exact ⟨1 + 1, _, Nat.le_of_ble_eq_true rfl, iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2, (fun h => nomatch h),
      fun i h1 _ => upd_other x s i _ h1⟩
  | [true], acc, x, hs, ht => by
    have s1 := irun1_pop_cons xs q o s (o + 12) _ _ he.i0 x true [] hs
    have s2 := irun1_pop_nil xs q (o + 5) s Nn (o + 6) (o + 9) he.i5 _ (upd_same x s [])
    exact ⟨1 + 1, _, Nat.le_of_ble_eq_true rfl, iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2, (fun h => nomatch h),
      fun i h1 _ => upd_other x s i _ h1⟩
  | false :: true :: l, acc, x, hs, ht => by
    have s1 := irun1_pop_cons xs q o s (o + 12) _ _ he.i0 x false (true :: l) hs
    have s2 := irun1_pop_cons xs q (o + 1) s Nn (o + 2) Nn he.i1 _ true l (upd_same x s _)
    refine ⟨1 + 1, _, ?_, iruns_seq xs q 1 1 _ _ _ _ _ _ s1 s2, (fun h => nomatch h),
      fun i h1 _ => by rw [upd_other _ s i _ h1]; exact upd_other x s i _ h1⟩
    have e : 3 * (false :: true :: l).length + 1 = 2 + (3 * l.length + 5) := by
      show 3 * (l.length + 1 + 1) + 1 = _; lib_nat
    rw [e]; exact Nat.le_add_right 2 _
  | false :: false :: l, acc, x, hs, ht =>
    step2 xs q o s t Nn hst false false l acc x ht (o + 1) (o + 2) false false
      (irun1_pop_cons xs q o s (o + 12) _ _ he.i0 x false (false :: l) hs)
      (irun1_pop_cons xs q (o + 1) s Nn (o + 2) Nn he.i1 _ false l (upd_same x s _)) he.i2 he.i3 he.i4 rfl rfl
      (fun acc' x' h1 h2 => val_loop xs q o s t Y Nn he hst l acc' x' h1 h2)
  | true :: false :: l, acc, x, hs, ht =>
    step2 xs q o s t Nn hst true false l acc x ht (o + 5) (o + 6) true false
      (irun1_pop_cons xs q o s (o + 12) _ _ he.i0 x true (false :: l) hs)
      (irun1_pop_cons xs q (o + 5) s Nn (o + 6) (o + 9) he.i5 _ false l (upd_same x s _)) he.i6 he.i7 he.i8 rfl rfl
      (fun acc' x' h1 h2 => val_loop xs q o s t Y Nn he hst l acc' x' h1 h2)
  | true :: true :: l, acc, x, hs, ht =>
    step2 xs q o s t Nn hst true true l acc x ht (o + 5) (o + 9) true true
      (irun1_pop_cons xs q o s (o + 12) _ _ he.i0 x true (true :: l) hs)
      (irun1_pop_cons xs q (o + 5) s Nn (o + 6) (o + 9) he.i5 _ true l (upd_same x s _)) he.i9 he.i10 he.i11 rfl rfl
      (fun acc' x' h1 h2 => val_loop xs q o s t Y Nn he hst l acc' x' h1 h2)

/-- The restoring pass: t back onto s. -/
theorem mv_run (xs : List (List Bool)) (q : List IIns) (o s t Y Nn : Nat) (he : ValCAt q o s t Y Nn)
    (hst : Nat.beq s t = false) :
    forall (u acc : List Bool) (x : Nat -> List Bool), x t = u -> x s = acc ->
      Exists fun y => IRuns xs q (3 * u.length + 1) (o + 12) x Y y /\ y s = rA u acc /\ y t = [] /\
        forall i, Nat.beq i s = false -> Nat.beq i t = false -> y i = x i
  | [], acc, x, ht, hs => ⟨x, irun1_pop_nil xs q (o + 12) t Y _ _ he.i12 x ht, hs, ht, fun _ _ _ => rfl⟩
  | c :: u, acc, x, ht, hs => by
    have hts : Nat.beq t s = false := hcd' t s hst
    have s1 := irun1_pop_cons xs q (o + 12) t Y (o + 13) (o + 15) he.i12 x c u ht
    let x1 := upd x t u
    have x1s : x1 s = acc := by show upd x t u s = acc; rw [upd_other x t s _ hst]; exact hs
    let x2 := upd x1 s (c :: acc)
    have x2t : x2 t = u := by show upd x1 s _ t = u; rw [upd_other x1 s t _ hts]; exact upd_same x t u
    have mid : IRuns xs q (1 + (1 + 1)) (o + 12) x (o + 12) x2 := by
      cases c with
      | false =>
        have s2 := irun1_push xs q (o + 13) s false he.i13 x1
        rw [x1s] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 14) (o + 12) he.i14 x2))
      | true =>
        have s2 := irun1_push xs q (o + 15) s true he.i15 x1
        rw [x1s] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 16) (o + 12) he.i16 x2))
    obtain ⟨y, R, ys, yt, yk⟩ := mv_run xs q o s t Y Nn he hst u (c :: acc) x2 x2t (upd_same x1 s _)
    refine ⟨y, ?_, ys, yt, fun i h1 h2 => ?_⟩
    · have e : 3 * (u.length + 1) + 1 = (1 + (1 + 1)) + (3 * u.length + 1) := by lib_nat
      show IRuns xs q (3 * (u.length + 1) + 1) (o + 12) x Y y
      rw [e]; exact iruns_seq xs q _ _ _ _ _ _ _ _ mid R
    · rw [yk i h1 h2]
      show upd x1 s _ i = x i; rw [upd_other x1 s i _ h1]; exact upd_other x t i _ h2

/-- Checking the format of the bits in s. -/
theorem val_run (xs : List (List Bool)) (q : List IIns) (o s t Y Nn : Nat) (he : ValCAt q o s t Y Nn)
    (hst : Nat.beq s t = false) (l : List Bool) (x : Nat -> List Bool) (hs : x s = l) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 6 * l.length + 2 /\ IRuns xs q N o x (bsel (validB l) Y Nn) y /\
      (validB l = true -> y s = l /\ y t = [] /\ l = encC (decC l)) /\
      forall i, Nat.beq i s = false -> Nat.beq i t = false -> y i = x i := by
  obtain ⟨N1, y1, b1, R1, ok1, k1⟩ := val_loop xs q o s t Y Nn he hst l [] x hs ht
  cases hv : validB l with
  | false =>
    rw [hv] at R1
    refine ⟨N1, y1, Nat.le_trans b1 ?_, R1, (fun h => nomatch h), k1⟩
    have e : 6 * l.length + 2 = 3 * l.length + 1 + (3 * l.length + 1) := by lib_nat
    rw [e]; exact Nat.le_add_right _ _
  | true =>
    rw [hv] at R1
    obtain ⟨y1s, y1t⟩ := ok1 hv
    obtain ⟨y, R2, ys, yt, yk⟩ := mv_run xs q o s t Y Nn he hst (rA l []) [] y1 y1t y1s
    refine ⟨N1 + (3 * (rA l []).length + 1), y, ?_, iruns_seq xs q N1 _ _ _ _ _ _ _ R1 R2, ?_, ?_⟩
    · rw [Found.Pnp1294.len_rA]
      have e : 6 * l.length + 2 = 3 * l.length + 1 + (3 * (l.length + ([] : List Bool).length) + 1) := by
        show _ = 3 * l.length + 1 + (3 * (l.length + 0) + 1); lib_nat
      rw [e]; exact Nat.add_le_add_right b1 _
    · intro _
      refine ⟨?_, yt, (enc_dec l hv).symm⟩
      rw [ys, rA_rA]; exact app_nil2 l
    · intro i h1 h2; rw [yk i h1 h2]; exact k1 i h1 h2

end Found.Pnp1338

#print axioms Found.Pnp1338.enc_dec
#print axioms Found.Pnp1338.step2
#print axioms Found.Pnp1338.val_loop
#print axioms Found.Pnp1338.mv_run
#print axioms Found.Pnp1338.val_run
