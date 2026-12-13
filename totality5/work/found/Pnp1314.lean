/-
  T330 piece 1314. found/Pnp1314 -- comparing two binary numbers (route (a)-2, step (viii), PNP_MAP
  note 91 progress 44, part (c3): the checker tests claims such as r < sz on binary numbers stored
  least significant bit on top (binV). Popping both registers together, the result is decided by the
  last bit position where they differ, so the gadget carries a state s (0: less, 1: equal so far,
  2: greater) in the program counter. CmpBAt q o t0 t1 t2 is three copies of a four-instruction loop
  (LoopAt), one per state; a missing bit reads as false. cmpL is the pure comparison (cmpE when the
  first number has run out). cmp_runB: from la in a and lb in b it ends at tgt t0 t1 t2 (cmpL la lb s)
  with a and b empty, within 2 (|la| + |lb|) + 2 steps, keeping the other registers).

  cmpE, cmpL, tgt, LoopAt, CmpBAt; loopOf, e_st, cmp_runE, cmp_runL, cmp_runB.
    * cmpL, CmpBAt; cmp_runB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1294

namespace Found.Pnp1314

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')

/-- The comparison once the first number has run out (its missing bits are false). -/
def cmpE : List Bool -> Nat -> Nat
  | [], s => s
  | false :: b, s => cmpE b s
  | true :: b, _ => cmpE b 0

/-- The comparison of two binary numbers, least significant bit first; s is the state so far. -/
def cmpL : List Bool -> List Bool -> Nat -> Nat
  | [], b, s => cmpE b s
  | false :: a, [], s => cmpL a [] s
  | true :: a, [], _ => cmpL a [] 2
  | false :: a, false :: b, s => cmpL a b s
  | false :: a, true :: b, _ => cmpL a b 0
  | true :: a, false :: b, _ => cmpL a b 2
  | true :: a, true :: b, s => cmpL a b s

/-- The exit of state s. -/
def tgt (t0 t1 t2 : Nat) : Nat -> Nat
  | 0 => t0
  | 1 => t1
  | _ + 2 => t2

/-- The loop of one state: base pops a; a 0 bit then pops b, a 1 bit pops b, an empty a pops b. -/
structure LoopAt (q : List IIns) (o base ex : Nat) : Prop where
  i0 : inthI q base = some (.base (.pop 0 (base + 3) (base + 1) (base + 2)))
  i1 : inthI q (base + 1) = some (.base (.pop 1 base base o))
  i2 : inthI q (base + 2) = some (.base (.pop 1 (o + 4 * 2) (o + 4 * 2) base))
  i3 : inthI q (base + 3) = some (.base (.pop 1 ex base o))

/-- The comparison gadget: three loops at o, o + 4, o + 8 (registers 0 and 1 are compared). -/
structure CmpBAt (q : List IIns) (o t0 t1 t2 : Nat) : Prop where
  l0 : LoopAt q o (o + 4 * 0) t0
  l1 : LoopAt q o (o + 4 * 1) t1
  l2 : LoopAt q o (o + 4 * 2) t2

theorem loopOf (q : List IIns) (o t0 t1 t2 : Nat) (h : CmpBAt q o t0 t1 t2) :
    forall s, s < 3 -> LoopAt q o (o + 4 * s) (tgt t0 t1 t2 s)
  | 0, _ => h.l0
  | 1, _ => h.l1
  | 2, _ => h.l2
  | _ + 3, hs => absurd hs (fun h' => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ h'))))

theorem cmpE_lt : forall (b : List Bool) (s : Nat), s < 3 -> cmpE b s < 3
  | [], _, h => h
  | false :: b, s, h => cmpE_lt b s h
  | true :: b, _, _ => cmpE_lt b 0 (Nat.zero_lt_succ 2)

theorem cmpL_lt : forall (a b : List Bool) (s : Nat), s < 3 -> cmpL a b s < 3
  | [], b, s, h => cmpE_lt b s h
  | false :: a, [], s, h => cmpL_lt a [] s h
  | true :: a, [], _, _ => cmpL_lt a [] 2 (Nat.lt_succ_self 2)
  | false :: a, false :: b, s, h => cmpL_lt a b s h
  | false :: a, true :: b, _, _ => cmpL_lt a b 0 (Nat.zero_lt_succ 2)
  | true :: a, false :: b, _, _ => cmpL_lt a b 2 (Nat.lt_succ_self 2)
  | true :: a, true :: b, s, h => cmpL_lt a b s h

theorem e_st (n N : Nat) (h : N <= 2 * n + 2) : 1 + (1 + N) <= 2 * (n + 1) + 2 := by
  have e : 2 * (n + 1) + 2 = 1 + (1 + (2 * n + 2)) := by lib_nat
  rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left h 1) 1

/-- Once register 0 is empty. -/
theorem cmp_runE (xs : List (List Bool)) (q : List IIns) (o t0 t1 t2 : Nat) (h : CmpBAt q o t0 t1 t2) :
    forall (lb : List Bool) (s : Nat) (x : Nat -> List Bool), s < 3 -> x 0 = [] -> x 1 = lb ->
      Exists fun N => Exists fun y => N <= 2 * lb.length + 2 /\
        IRuns xs q N (o + 4 * s) x (tgt t0 t1 t2 (cmpE lb s)) y /\ y 0 = [] /\ y 1 = [] /\
        forall i, Nat.beq i 0 = false -> Nat.beq i 1 = false -> y i = x i
  | [], s, x, hs, ha, hb => by
    have L := loopOf q o t0 t1 t2 h s hs
    exact ⟨1 + 1, x, Nat.le_of_ble_eq_true rfl,
      iruns_seq xs q 1 1 _ _ _ _ _ _ (irun1_pop_nil xs q _ 0 _ _ _ L.i0 x ha) (irun1_pop_nil xs q _ 1 _ _ _ L.i3 x hb),
      ha, hb, fun _ _ _ => rfl⟩
  | c :: lb, s, x, hs, ha, hb => by
    have L := loopOf q o t0 t1 t2 h s hs
    have s1 := irun1_pop_nil xs q _ 0 _ _ _ L.i0 x ha
    have s2 := irun1_pop_cons xs q _ 1 _ _ _ L.i3 x c lb hb
    let x1 := upd x 1 lb
    have a1 : x1 0 = [] := by show upd x 1 lb 0 = []; rw [upd_other x 1 0 lb rfl]; exact ha
    have b1 : x1 1 = lb := upd_same x 1 lb
    have k1 : forall i, Nat.beq i 1 = false -> x1 i = x i := fun i h1 => upd_other x 1 i lb h1
    cases c with
    | false =>
      obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runE xs q o t0 t1 t2 h lb s x1 hs a1 b1
      exact ⟨1 + (1 + N), y, e_st _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
        y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k1 i h1⟩
    | true =>
      obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runE xs q o t0 t1 t2 h lb 0 x1 (Nat.zero_lt_succ 2) a1 b1
      exact ⟨1 + (1 + N), y, e_st _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
        y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k1 i h1⟩

theorem e_st2 (n m N : Nat) (h : N <= 2 * (n + m) + 2) : 1 + (1 + N) <= 2 * (n + 1 + (m + 1)) + 2 := by
  have e : 2 * (n + 1 + (m + 1)) + 2 = 1 + (1 + (2 * (n + m) + 2)) + 2 := by lib_nat
  rw [e]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left h 1) 1) (Nat.le_add_right _ 2)

theorem e_st1 (n N : Nat) (h : N <= 2 * (n + 0) + 2) : 1 + (1 + N) <= 2 * (n + 1 + 0) + 2 := by
  have e : 2 * (n + 1 + 0) + 2 = 1 + (1 + (2 * (n + 0) + 2)) := by lib_nat
  rw [e]; exact Nat.add_le_add_left (Nat.add_le_add_left h 1) 1

theorem e_stE (m N : Nat) (h : N <= 2 * m + 2) : N <= 2 * (0 + m) + 2 := by
  rw [Nat.zero_add]; exact h

/-- The whole comparison from the loop of state s. -/
theorem cmp_runL (xs : List (List Bool)) (q : List IIns) (o t0 t1 t2 : Nat) (h : CmpBAt q o t0 t1 t2) :
    forall (la lb : List Bool) (s : Nat) (x : Nat -> List Bool), s < 3 -> x 0 = la -> x 1 = lb ->
      Exists fun N => Exists fun y => N <= 2 * (la.length + lb.length) + 2 /\
        IRuns xs q N (o + 4 * s) x (tgt t0 t1 t2 (cmpL la lb s)) y /\ y 0 = [] /\ y 1 = [] /\
        forall i, Nat.beq i 0 = false -> Nat.beq i 1 = false -> y i = x i
  | [], lb, s, x, hs, ha, hb => by
    obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runE xs q o t0 t1 t2 h lb s x hs ha hb
    exact ⟨N, y, e_stE _ N hN, R, y0, y1, yk⟩
  | c :: la, [], s, x, hs, ha, hb => by
    have L := loopOf q o t0 t1 t2 h s hs
    have s1 := irun1_pop_cons xs q _ 0 _ _ _ L.i0 x c la ha
    let x1 := upd x 0 la
    have a1 : x1 0 = la := upd_same x 0 la
    have b1 : x1 1 = [] := by show upd x 0 la 1 = []; rw [upd_other x 0 1 la rfl]; exact hb
    have k1 : forall i, Nat.beq i 0 = false -> x1 i = x i := fun i h0 => upd_other x 0 i la h0
    cases c with
    | false =>
      have s2 := irun1_pop_nil xs q _ 1 _ _ _ L.i1 x1 b1
      obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 h la [] s x1 hs a1 b1
      exact ⟨1 + (1 + N), y, e_st1 _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
        y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k1 i h0⟩
    | true =>
      have s2 := irun1_pop_nil xs q _ 1 _ _ _ L.i2 x1 b1
      obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 h la [] 2 x1 (Nat.lt_succ_self 2) a1 b1
      exact ⟨1 + (1 + N), y, e_st1 _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
        y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k1 i h0⟩
  | c :: la, d :: lb, s, x, hs, ha, hb => by
    have L := loopOf q o t0 t1 t2 h s hs
    have s1 := irun1_pop_cons xs q _ 0 _ _ _ L.i0 x c la ha
    let x1 := upd x 0 la
    have b1 : x1 1 = d :: lb := by show upd x 0 la 1 = _; rw [upd_other x 0 1 la rfl]; exact hb
    let x2 := upd x1 1 lb
    have a2 : x2 0 = la := by show upd x1 1 lb 0 = la; rw [upd_other x1 1 0 lb rfl]; exact upd_same x 0 la
    have b2 : x2 1 = lb := upd_same x1 1 lb
    have k2 : forall i, Nat.beq i 0 = false -> Nat.beq i 1 = false -> x2 i = x i := fun i h0 h1 => by
      show upd x1 1 lb i = x i; rw [upd_other x1 1 i lb h1]; exact upd_other x 0 i la h0
    cases c with
    | false =>
      have s2 := irun1_pop_cons xs q _ 1 _ _ _ L.i1 x1 d lb b1
      cases d with
      | false =>
        obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 h la lb s x2 hs a2 b2
        exact ⟨1 + (1 + N), y, e_st2 _ _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
          y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k2 i h0 h1⟩
      | true =>
        obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 h la lb 0 x2 (Nat.zero_lt_succ 2) a2 b2
        exact ⟨1 + (1 + N), y, e_st2 _ _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
          y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k2 i h0 h1⟩
    | true =>
      have s2 := irun1_pop_cons xs q _ 1 _ _ _ L.i2 x1 d lb b1
      cases d with
      | false =>
        obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 h la lb 2 x2 (Nat.lt_succ_self 2) a2 b2
        exact ⟨1 + (1 + N), y, e_st2 _ _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
          y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k2 i h0 h1⟩
      | true =>
        obtain ⟨N, y, hN, R, y0, y1, yk⟩ := cmp_runL xs q o t0 t1 t2 h la lb s x2 hs a2 b2
        exact ⟨1 + (1 + N), y, e_st2 _ _ N hN, iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 N _ _ _ _ _ _ s2 R),
          y0, y1, fun i h0 h1 => by rw [yk i h0 h1]; exact k2 i h0 h1⟩

/-- The comparison from the equal state at o. -/
theorem cmp_runB (xs : List (List Bool)) (q : List IIns) (o t0 t1 t2 : Nat) (h : CmpBAt q o t0 t1 t2)
    (la lb : List Bool) (x : Nat -> List Bool) (ha : x 0 = la) (hb : x 1 = lb) :
    Exists fun N => Exists fun y => N <= 2 * (la.length + lb.length) + 2 /\
      IRuns xs q N (o + 4) x (tgt t0 t1 t2 (cmpL la lb 1)) y /\ y 0 = [] /\ y 1 = [] /\
      forall i, Nat.beq i 0 = false -> Nat.beq i 1 = false -> y i = x i :=
  cmp_runL xs q o t0 t1 t2 h la lb 1 x (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) ha hb

end Found.Pnp1314

#print axioms Found.Pnp1314.loopOf
#print axioms Found.Pnp1314.cmpE_lt
#print axioms Found.Pnp1314.cmpL_lt
#print axioms Found.Pnp1314.e_st
#print axioms Found.Pnp1314.cmp_runE
#print axioms Found.Pnp1314.e_st2
#print axioms Found.Pnp1314.e_st1
#print axioms Found.Pnp1314.e_stE
#print axioms Found.Pnp1314.cmp_runL
#print axioms Found.Pnp1314.cmp_runB
