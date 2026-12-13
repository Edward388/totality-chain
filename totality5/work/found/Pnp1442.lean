/-
  T330 piece 1442. found/Pnp1442 -- the comparison gadget of Pnp1314 on any two registers (route
  (a)-2, PNP_MAP note 91 progress 94): CmpBAt of Pnp1314 compares the fixed registers 0 and 1 (the
  simulated registers), so it cannot be used inside the work area of the checker. CmpGAt q o A B t0
  t1 t2 is the same twelve instructions with A and B in place of 0 and 1 (A and B distinct).
  cmp_runG: from la in A and lb in B it ends at tgt t0 t1 t2 (cmpL la lb 1) with A and B empty within
  2 (|la| + |lb|) + 2 steps, keeping the other registers; cmpL_val of Pnp1315 reads the exit as the
  order of the values.

  LoopG, CmpGAt; loopG, cmp_runE, cmp_runL, cmp_runG.
    * CmpGAt; cmp_runG.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1315

namespace Found.Pnp1442

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')
open Found.Pnp1314 (cmpE cmpL tgt cmpE_lt cmpL_lt e_st e_st2 e_st1 e_stE)

/-- The loop of one state: base pops a; a 0 bit then pops b, a 1 bit pops b, an empty a pops b. -/
structure LoopG (q : List IIns) (A B o base ex : Nat) : Prop where
  i0 : inthI q base = some (.base (.pop A (base + 3) (base + 1) (base + 2)))
  i1 : inthI q (base + 1) = some (.base (.pop B base base o))
  i2 : inthI q (base + 2) = some (.base (.pop B (o + 4 * 2) (o + 4 * 2) base))
  i3 : inthI q (base + 3) = some (.base (.pop B ex base o))

/-- The comparison gadget: three loops at o, o + 4, o + 8 (registers A and B are compared). -/
structure CmpGAt (q : List IIns) (o A B t0 t1 t2 : Nat) : Prop where
  l0 : LoopG q A B o (o + 4 * 0) t0
  l1 : LoopG q A B o (o + 4 * 1) t1
  l2 : LoopG q A B o (o + 4 * 2) t2

theorem loopG (q : List IIns) (o t0 t1 t2 : Nat) (A B : Nat) (h : CmpGAt q o A B t0 t1 t2) :
    forall s, s < 3 -> LoopG q A B o (o + 4 * s) (tgt t0 t1 t2 s)
  | 0, _ => h.l0
  | 1, _ => h.l1
  | 2, _ => h.l2
  | _ + 3, hs => absurd hs (fun h' => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ h'))))

/-- Once register A is empty. -/
theorem cmp_runE (xs : List (List Bool)) (q : List IIns) (o t0 t1 t2 : Nat) (A B : Nat) (hAB : Nat.beq A B = false) (hBA : Nat.beq B A = false) (h : CmpGAt q o A B t0 t1 t2) :
    forall (lb : List Bool) (s : Nat) (x : Nat -> List Bool), s < 3 -> x A = [] -> x B = lb ->
      Exists fun N => Exists fun y => N <= 2 * lb.length + 2 /\
        IRuns xs q N (o + 4 * s) x (tgt t0 t1 t2 (cmpE lb s)) y /\ y A = [] /\ y B = [] /\
        forall i, Nat.beq i A = false -> Nat.beq i B = false -> y i = x i
  | [], s, x, hs, ha, hb => by
    have L := loopG q o t0 t1 t2 A B h s hs
    exact ⟨1 + 1, x, Nat.le_of_ble_eq_true rfl,
      iruns_seq xs q 1 1 _ _ _ _ _ _ (irun1_pop_nil xs q _ A _ _ _ L.i0 x ha) (irun1_pop_nil xs q _ B _ _ _ L.i3 x hb),
      ha, hb, fun _ _ _ => rfl⟩
  | c :: lb, s, x, hs, ha, hb => by
    have L := loopG q o t0 t1 t2 A B h s hs
    have s1 := irun1_pop_nil xs q _ A _ _ _ L.i0 x ha
    have s2 := irun1_pop_cons xs q _ B _ _ _ L.i3 x c lb hb
    let x1 := upd x B lb
    have a1 : x1 A = [] := by show upd x B lb A = []; rw [upd_other x B A lb hAB]; exact ha
    have b1 : x1 B = lb := upd_same x B lb
    have k1 : forall i, Nat.beq i B = false -> x1 i = x i := fun i h1 => upd_other x B i lb h1
    cases c with
    | false =>
      obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runE xs q o t0 t1 t2 A B hAB hBA h lb s x1 hs a1 b1
      exact ⟨1 + (1 + N), y, e_st _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
        y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k1 i h1⟩
    | true =>
      obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runE xs q o t0 t1 t2 A B hAB hBA h lb 0 x1 (Nat.zero_lt_succ 2) a1 b1
      exact ⟨1 + (1 + N), y, e_st _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
        y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k1 i h1⟩

/-- The whole comparison from the loop of state s. -/
theorem cmp_runL (xs : List (List Bool)) (q : List IIns) (o t0 t1 t2 : Nat) (A B : Nat) (hAB : Nat.beq A B = false) (hBA : Nat.beq B A = false) (h : CmpGAt q o A B t0 t1 t2) :
    forall (la lb : List Bool) (s : Nat) (x : Nat -> List Bool), s < 3 -> x A = la -> x B = lb ->
      Exists fun N => Exists fun y => N <= 2 * (la.length + lb.length) + 2 /\
        IRuns xs q N (o + 4 * s) x (tgt t0 t1 t2 (cmpL la lb s)) y /\ y A = [] /\ y B = [] /\
        forall i, Nat.beq i A = false -> Nat.beq i B = false -> y i = x i
  | [], lb, s, x, hs, ha, hb => by
    obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runE xs q o t0 t1 t2 A B hAB hBA h lb s x hs ha hb
    exact ⟨N, y, e_stE _ N hN, R, y0, y1, yk⟩
  | c :: la, [], s, x, hs, ha, hb => by
    have L := loopG q o t0 t1 t2 A B h s hs
    have s1 := irun1_pop_cons xs q _ A _ _ _ L.i0 x c la ha
    let x1 := upd x A la
    have a1 : x1 A = la := upd_same x A la
    have b1 : x1 B = [] := by show upd x A la B = []; rw [upd_other x A B la hBA]; exact hb
    have k1 : forall i, Nat.beq i A = false -> x1 i = x i := fun i h0 => upd_other x A i la h0
    cases c with
    | false =>
      have s2 := irun1_pop_nil xs q _ B _ _ _ L.i1 x1 b1
      obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 A B hAB hBA h la [] s x1 hs a1 b1
      exact ⟨1 + (1 + N), y, e_st1 _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
        y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k1 i h0⟩
    | true =>
      have s2 := irun1_pop_nil xs q _ B _ _ _ L.i2 x1 b1
      obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 A B hAB hBA h la [] 2 x1 (Nat.lt_succ_self 2) a1 b1
      exact ⟨1 + (1 + N), y, e_st1 _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
        y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k1 i h0⟩
  | c :: la, d :: lb, s, x, hs, ha, hb => by
    have L := loopG q o t0 t1 t2 A B h s hs
    have s1 := irun1_pop_cons xs q _ A _ _ _ L.i0 x c la ha
    let x1 := upd x A la
    have b1 : x1 B = d :: lb := by show upd x A la B = _; rw [upd_other x A B la hBA]; exact hb
    let x2 := upd x1 B lb
    have a2 : x2 A = la := by show upd x1 B lb A = la; rw [upd_other x1 B A lb hAB]; exact upd_same x A la
    have b2 : x2 B = lb := upd_same x1 B lb
    have k2 : forall i, Nat.beq i A = false -> Nat.beq i B = false -> x2 i = x i := fun i h0 h1 => by
      show upd x1 B lb i = x i; rw [upd_other x1 B i lb h1]; exact upd_other x A i la h0
    cases c with
    | false =>
      have s2 := irun1_pop_cons xs q _ B _ _ _ L.i1 x1 d lb b1
      cases d with
      | false =>
        obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 A B hAB hBA h la lb s x2 hs a2 b2
        exact ⟨1 + (1 + N), y, e_st2 _ _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
          y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k2 i h0 h1⟩
      | true =>
        obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 A B hAB hBA h la lb 0 x2 (Nat.zero_lt_succ 2) a2 b2
        exact ⟨1 + (1 + N), y, e_st2 _ _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
          y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k2 i h0 h1⟩
    | true =>
      have s2 := irun1_pop_cons xs q _ B _ _ _ L.i2 x1 d lb b1
      cases d with
      | false =>
        obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 A B hAB hBA h la lb 2 x2 (Nat.lt_succ_self 2) a2 b2
        exact ⟨1 + (1 + N), y, e_st2 _ _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
          y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k2 i h0 h1⟩
      | true =>
        obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 A B hAB hBA h la lb s x2 hs a2 b2
        exact ⟨1 + (1 + N), y, e_st2 _ _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
          y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k2 i h0 h1⟩

/-- The comparison from the equal state at o. -/
theorem cmp_runG (xs : List (List Bool)) (q : List IIns) (o t0 t1 t2 : Nat) (A B : Nat) (hAB : Nat.beq A B = false) (hBA : Nat.beq B A = false) (h : CmpGAt q o A B t0 t1 t2)
    (la lb : List Bool) (x : Nat -> List Bool) (ha : x A = la) (hb : x B = lb) :
    Exists fun N => Exists fun y => N <= 2 * (la.length + lb.length) + 2 /\
      IRuns xs q N (o + 4) x (tgt t0 t1 t2 (cmpL la lb 1)) y /\ y A = [] /\ y B = [] /\
      forall i, Nat.beq i A = false -> Nat.beq i B = false -> y i = x i :=
  cmp_runL xs q o t0 t1 t2 A B hAB hBA h la lb 1 x (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) ha hb

end Found.Pnp1442

#print axioms Found.Pnp1442.loopG
#print axioms Found.Pnp1442.cmp_runE
#print axioms Found.Pnp1442.cmp_runL
#print axioms Found.Pnp1442.cmp_runG
