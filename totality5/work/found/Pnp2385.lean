/-
  T330 piece 2385. found/Pnp2385 -- the register program that reads one instruction code (cell 3, step (S0')).

  rdP xE xB (104 instructions) reads one instruction code (Pnp238 encI) from register 46 and copies it, reversed, onto
  register 47, with every jump target at most m where register 48 holds 1^m (50, 51 scratch). rd_run: started at o,
  it follows the pure reader rdI m of Pnp2380 exactly -- on a bad code it reaches o + xB, on the end mark 11 it
  reaches o + xE, and on an instruction i it reaches its end o + 104 with 47 = revApp (encI i) (old 47) -- within
  24m + 15|x 46| + 21 steps, and keeps the state record St of Pnp2384.
    * rH0, rH1, rH2, rT, rdP, RdOut, bindU_of, bindU_none, chkU_of, chkU_none, st_w, ew_push, ew_pop, fin_le,
      rd_core, rd_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2384
import lib.Semi

namespace Found.Pnp2385

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp nthI)
open Found.Pnp21 (shift Frag Runs)
open Found.Pnp23 (tr revApp_app)
open Found.Pnp238 (unC encI)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2380 (readU bindU chkU rdI)
open Found.Pnp2381 (unrP)
open Found.Pnp2382 (untP)
open Found.Pnp2383 (chkR chkU_eq)
open Found.Pnp2384 (Rb St rb_le b_pop b_popnil b_push b_jmp b_unr b_unrN b_unt b_untN)

def rH0 : List Ins := [.pop 46 103 1 78, .push 47 false, .pop 46 103 3 14, .push 47 false]
def rH1 : List Ins := [.pop 46 103 10 12, .push 47 false, .jmp 104, .push 47 true, .jmp 104, .push 47 true]
def rH2 : List Ins := [.jmp 104, .push 47 true, .pop 46 103 80 101, .push 47 false]
def rT (xE xB : Nat) : List Ins := [.jmp 104, .push 47 true, .jmp xE, .jmp xB]

def rdP (xE xB : Nat) : List Ins :=
  rH0 ++ ((unrP 46 47 99).map (shift 4) ++ (rH1 ++ ((unrP 46 47 88).map (shift 15) ++
  ((untP 46 47 48 50 51 71).map (shift 20) ++ ((untP 46 47 48 50 51 52).map (shift 39) ++
  ((untP 46 47 48 50 51 33).map (shift 58) ++ (rH2 ++ ((untP 46 47 48 50 51 10).map (shift 81) ++ rT xE xB))))))))

/-- What rdP does, by the result of the pure reader. -/
def RdOut (prog : List Ins) (o0 : Nat) (x0 : Nat -> List Bool) (B o xE xB m : Nat) (x : Nat -> List Bool) :
    Option (Prod (Option Ins) (List Bool)) -> Prop
  | none => Exists fun y => Rb prog o0 x0 B (o + xB) y
  | some (none, r) => Exists fun y => Rb prog o0 x0 B (o + xE) y /\ St x y m r (true :: true :: x 47)
  | some (some i, r) => Exists fun y => Rb prog o0 x0 B (o + 104) y /\ St x y m r (revApp (encI i) (x 47))

theorem bindU_of {a : Type} (s t : List Bool) (k : Nat) (f : Nat -> List Bool -> Option a) (h : readU s = some (k, t)) :
    bindU s f = f k t := by
  show (match readU s with
    | none => none
    | some (k, t) => f k t) = f k t
  rw [h]

theorem bindU_none {a : Type} (s : List Bool) (f : Nat -> List Bool -> Option a) (h : readU s = none) :
    bindU s f = none := by
  show (match readU s with
    | none => none
    | some (k, t) => f k t) = none
  rw [h]

theorem chkU_of {a : Type} (m : Nat) (s t : List Bool) (e : Nat) (f : Nat -> List Bool -> Option a)
    (h : chkR m s = some (e, t)) : chkU m s f = f e t := by
  rw [chkU_eq, h]

theorem chkU_none {a : Type} (m : Nat) (s : List Bool) (f : Nat -> List Bool -> Option a) (h : chkR m s = none) :
    chkU m s f = none := by
  rw [chkU_eq, h]

theorem st_w (x y : Nat -> List Bool) (m : Nat) (s w w' : List Bool) (h : St x y m s w) (e : w = w') : St x y m s w' := by
  rw [← e]
  exact h

theorem ew_push (r : Nat) (b : Bool) (w : List Bool) :
    b :: revApp (unC r) (false :: false :: w) = revApp (encI (.push r b)) w := by
  show _ = revApp (unC r ++ [b]) (false :: false :: w)
  rw [revApp_app]
  rfl

theorem ew_pop (r e z v : Nat) (w : List Bool) :
    revApp (unC v) (revApp (unC z) (revApp (unC e) (revApp (unC r) (true :: false :: w)))) =
      revApp (encI (.pop r e z v)) w := by
  show _ = revApp (unC r ++ (unC e ++ (unC z ++ unC v))) (true :: false :: w)
  rw [revApp_app, revApp_app, revApp_app]

theorem fin_le (B K a c : Nat) (e : B + K = a + c) : a <= B + K := by
  rw [e]
  exact Nat.le_add_right a c

theorem rd_core (prog : List Ins) (o xE xB : Nat) (hf : Frag prog o (rdP xE xB)) (m L o0 : Nat)
    (x0 x : Nat -> List Bool) (s : List Bool) (B : Nat) (y : Nat -> List Bool) (h : Rb prog o0 x0 B o y)
    (st : St x y m s (x 47)) (hL : s.length <= L) :
    RdOut prog o0 x0 (B + (24 * m + 15 * L + 21)) o xE xB m x (rdI m s) := by
  have f4 : Frag prog (o + 4) (unrP 46 47 99) := frag_mid prog o rH0 (unrP 46 47 99) _ hf
  have f15 : Frag prog (o + 15) (unrP 46 47 88) :=
    frag_mid prog o (rH0 ++ ((unrP 46 47 99).map (shift 4) ++ rH1)) (unrP 46 47 88) _ hf
  have f20 : Frag prog (o + 20) (untP 46 47 48 50 51 71) :=
    frag_mid prog o (rH0 ++ ((unrP 46 47 99).map (shift 4) ++ (rH1 ++ (unrP 46 47 88).map (shift 15))))
      (untP 46 47 48 50 51 71) _ hf
  have f39 : Frag prog (o + 39) (untP 46 47 48 50 51 52) :=
    frag_mid prog o (rH0 ++ ((unrP 46 47 99).map (shift 4) ++ (rH1 ++ ((unrP 46 47 88).map (shift 15) ++
      (untP 46 47 48 50 51 71).map (shift 20))))) (untP 46 47 48 50 51 52) _ hf
  have f58 : Frag prog (o + 58) (untP 46 47 48 50 51 33) :=
    frag_mid prog o (rH0 ++ ((unrP 46 47 99).map (shift 4) ++ (rH1 ++ ((unrP 46 47 88).map (shift 15) ++
      ((untP 46 47 48 50 51 71).map (shift 20) ++ (untP 46 47 48 50 51 52).map (shift 39))))))
      (untP 46 47 48 50 51 33) _ hf
  have f81 : Frag prog (o + 81) (untP 46 47 48 50 51 10) :=
    frag_mid prog o (rH0 ++ ((unrP 46 47 99).map (shift 4) ++ (rH1 ++ ((unrP 46 47 88).map (shift 15) ++
      ((untP 46 47 48 50 51 71).map (shift 20) ++ ((untP 46 47 48 50 51 52).map (shift 39) ++
      ((untP 46 47 48 50 51 33).map (shift 58) ++ rH2)))))))
      (untP 46 47 48 50 51 10) _ hf
  cases s with
  | nil =>
    have r1 := b_popnil (h := h) (st := st) (hi := hf 0 _ rfl)
    have r2 := b_jmp (h := r1) (hi := hf 103 _ rfl)
    exact Exists.intro y (rb_le _ _ _ _ _ _ _ r2 (fin_le B (24 * m + 15 * L + 21) _ (24 * m + 15 * L + 19) (by lib_nat)))
  | cons b1 s1 =>
    have hL1 : s1.length <= L := Nat.le_trans (Nat.le_succ _) hL
    cases b1 with
    | false =>
      obtain ⟨y1, r1, st1⟩ := b_pop (h := h) (st := st) (hi := hf 0 _ rfl)
      obtain ⟨y2, r2, st2⟩ := b_push (h := r1) (st := st1) (b := false) (hi := hf 1 _ rfl)
      cases s1 with
      | nil =>
        have r3 := b_popnil (h := r2) (st := st2) (hi := hf 2 _ rfl)
        have r4 := b_jmp (h := r3) (hi := hf 103 _ rfl)
        exact Exists.intro y2 (rb_le _ _ _ _ _ _ _ r4 (fin_le B (24 * m + 15 * L + 21) _ (24 * m + 15 * L + 17) (by lib_nat)))
      | cons b2 s2 =>
        have hL2 : s2.length <= L := Nat.le_trans (Nat.le_succ _) hL1
        obtain ⟨y3, r3, st3⟩ := b_pop (h := r2) (st := st2) (hi := hf 2 _ rfl)
        cases b2 with
        | false =>
          obtain ⟨y4, r4, st4⟩ := b_push (h := r3) (st := st3) (b := false) (hi := hf 3 _ rfl)
          cases hr : readU s2 with
          | none =>
            obtain ⟨y5, r5⟩ := b_unrN (h := r4) (st := st4) (hL := hL2) (hf := f4) (hr := hr)
            have r6 := b_jmp (h := r5) (hi := hf 103 _ rfl)
            have ed : rdI m (false :: false :: s2) = none := bindU_none s2 _ hr
            rw [ed]
            exact Exists.intro y5 (rb_le _ _ _ _ _ _ _ r6 (fin_le B (24 * m + 15 * L + 21) _ (24 * m + 12 * L + 15) (by lib_nat)))
          | some v =>
            cases v with
            | mk k s3 =>
            obtain ⟨y5, r5, st5, hL3⟩ := b_unr (h := r4) (st := st4) (hL := hL2) (hf := f4) (hr := hr)
            cases s3 with
            | nil =>
              have r6 := b_popnil (h := r5) (st := st5) (hi := hf 9 _ rfl)
              have r7 := b_jmp (h := r6) (hi := hf 103 _ rfl)
              have ed : rdI m (false :: false :: s2) = none := (bindU_of s2 [] k _ hr).trans rfl
              rw [ed]
              exact Exists.intro y5 (rb_le _ _ _ _ _ _ _ r7 (fin_le B (24 * m + 15 * L + 21) _ (24 * m + 12 * L + 14) (by lib_nat)))
            | cons b s4 =>
              obtain ⟨y6, r6, st6⟩ := b_pop (h := r5) (st := st5) (hi := hf 9 _ rfl)
              have ed : rdI m (false :: false :: s2) = some (some (.push k b), s4) :=
                (bindU_of s2 (b :: s4) k _ hr).trans rfl
              rw [ed]
              cases b with
              | false =>
                obtain ⟨y7, r7, st7⟩ := b_push (h := r6) (st := st6) (b := false) (hi := hf 10 _ rfl)
                have r8 := b_jmp (h := r7) (hi := hf 11 _ rfl)
                exact Exists.intro y7 (And.intro (rb_le _ _ _ _ _ _ _ r8 (fin_le B (24 * m + 15 * L + 21) _ (24 * m + 12 * L + 13) (by lib_nat)))
                  (st_w _ _ _ _ _ _ st7 (ew_push k false (x 47))))
              | true =>
                obtain ⟨y7, r7, st7⟩ := b_push (h := r6) (st := st6) (b := true) (hi := hf 12 _ rfl)
                have r8 := b_jmp (h := r7) (hi := hf 13 _ rfl)
                exact Exists.intro y7 (And.intro (rb_le _ _ _ _ _ _ _ r8 (fin_le B (24 * m + 15 * L + 21) _ (24 * m + 12 * L + 13) (by lib_nat)))
                  (st_w _ _ _ _ _ _ st7 (ew_push k true (x 47))))
        | true =>
          obtain ⟨y4, r4, st4⟩ := b_push (h := r3) (st := st3) (b := true) (hi := hf 14 _ rfl)
          cases hr : readU s2 with
          | none =>
            obtain ⟨y5, r5⟩ := b_unrN (h := r4) (st := st4) (hL := hL2) (hf := f15) (hr := hr)
            have r6 := b_jmp (h := r5) (hi := hf 103 _ rfl)
            have ed : rdI m (false :: true :: s2) = none := bindU_none s2 _ hr
            rw [ed]
            exact Exists.intro y5 (rb_le _ _ _ _ _ _ _ r6 (fin_le B (24 * m + 15 * L + 21) _ (24 * m + 12 * L + 15) (by lib_nat)))
          | some v =>
            cases v with
            | mk r s3 =>
            obtain ⟨y5, r5, st5, hL3⟩ := b_unr (h := r4) (st := st4) (hL := hL2) (hf := f15) (hr := hr)
            cases hc1 : chkR m s3 with
            | none =>
              obtain ⟨y6, r6⟩ := b_untN (h := r5) (st := st5) (hL := hL3) (hf := f20) (hc := hc1)
              have r7 := b_jmp (h := r6) (hi := hf 103 _ rfl)
              have ed : rdI m (false :: true :: s2) = none := (bindU_of s2 s3 r _ hr).trans (chkU_none m s3 _ hc1)
              rw [ed]
              exact Exists.intro y6 (rb_le _ _ _ _ _ _ _ r7 (fin_le B (24 * m + 15 * L + 21) _ (16 * m + 8 * L + 10) (by lib_nat)))
            | some v1 =>
              cases v1 with
              | mk e1 s4 =>
              obtain ⟨y6, r6, st6, hL4⟩ := b_unt (h := r5) (st := st5) (hL := hL3) (hf := f20) (hc := hc1)
              cases hc2 : chkR m s4 with
              | none =>
                obtain ⟨y7, r7⟩ := b_untN (h := r6) (st := st6) (hL := hL4) (hf := f39) (hc := hc2)
                have r8 := b_jmp (h := r7) (hi := hf 103 _ rfl)
                have ed : rdI m (false :: true :: s2) = none :=
                  (bindU_of s2 s3 r _ hr).trans ((chkU_of m s3 s4 e1 _ hc1).trans (chkU_none m s4 _ hc2))
                rw [ed]
                exact Exists.intro y7 (rb_le _ _ _ _ _ _ _ r8 (fin_le B (24 * m + 15 * L + 21) _ (8 * m + 4 * L + 5) (by lib_nat)))
              | some v2 =>
                cases v2 with
                | mk z1 s5 =>
                obtain ⟨y7, r7, st7, hL5⟩ := b_unt (h := r6) (st := st6) (hL := hL4) (hf := f39) (hc := hc2)
                cases hc3 : chkR m s5 with
                | none =>
                  obtain ⟨y8, r8⟩ := b_untN (h := r7) (st := st7) (hL := hL5) (hf := f58) (hc := hc3)
                  have r9 := b_jmp (h := r8) (hi := hf 103 _ rfl)
                  have ed : rdI m (false :: true :: s2) = none :=
                    (bindU_of s2 s3 r _ hr).trans ((chkU_of m s3 s4 e1 _ hc1).trans
                      ((chkU_of m s4 s5 z1 _ hc2).trans (chkU_none m s5 _ hc3)))
                  rw [ed]
                  exact Exists.intro y8 (rb_le _ _ _ _ _ _ _ r9 (fin_le B (24 * m + 15 * L + 21) _ (0) (by lib_nat)))
                | some v3 =>
                  cases v3 with
                  | mk v1 s6 =>
                  obtain ⟨y8, r8, st8, _⟩ := b_unt (h := r7) (st := st7) (hL := hL5) (hf := f58) (hc := hc3)
                  have r9 := b_jmp (h := r8) (hi := hf 77 _ rfl)
                  have ed : rdI m (false :: true :: s2) = some (some (.pop r e1 z1 v1), s6) :=
                    (bindU_of s2 s3 r _ hr).trans ((chkU_of m s3 s4 e1 _ hc1).trans
                      ((chkU_of m s4 s5 z1 _ hc2).trans (chkU_of m s5 s6 v1 _ hc3)))
                  rw [ed]
                  exact Exists.intro y8 (And.intro (rb_le _ _ _ _ _ _ _ r9 (fin_le B (24 * m + 15 * L + 21) _ (0) (by lib_nat)))
                    (st_w _ _ _ _ _ _ st8 (ew_pop r e1 z1 v1 (x 47))))
    | true =>
      obtain ⟨y1, r1, st1⟩ := b_pop (h := h) (st := st) (hi := hf 0 _ rfl)
      obtain ⟨y2, r2, st2⟩ := b_push (h := r1) (st := st1) (b := true) (hi := hf 78 _ rfl)
      cases s1 with
      | nil =>
        have r3 := b_popnil (h := r2) (st := st2) (hi := hf 79 _ rfl)
        have r4 := b_jmp (h := r3) (hi := hf 103 _ rfl)
        exact Exists.intro y2 (rb_le _ _ _ _ _ _ _ r4 (fin_le B (24 * m + 15 * L + 21) _ (24 * m + 15 * L + 17) (by lib_nat)))
      | cons b2 s2 =>
        have hL2 : s2.length <= L := Nat.le_trans (Nat.le_succ _) hL1
        obtain ⟨y3, r3, st3⟩ := b_pop (h := r2) (st := st2) (hi := hf 79 _ rfl)
        cases b2 with
        | false =>
          obtain ⟨y4, r4, st4⟩ := b_push (h := r3) (st := st3) (b := false) (hi := hf 80 _ rfl)
          cases hc : chkR m s2 with
          | none =>
            obtain ⟨y5, r5⟩ := b_untN (h := r4) (st := st4) (hL := hL2) (hf := f81) (hc := hc)
            have r6 := b_jmp (h := r5) (hi := hf 103 _ rfl)
            have ed : rdI m (true :: false :: s2) = none := chkU_none m s2 _ hc
            rw [ed]
            exact Exists.intro y5 (rb_le _ _ _ _ _ _ _ r6 (fin_le B (24 * m + 15 * L + 21) _ (16 * m + 11 * L + 11) (by lib_nat)))
          | some v =>
            cases v with
            | mk l s3 =>
            obtain ⟨y5, r5, st5, _⟩ := b_unt (h := r4) (st := st4) (hL := hL2) (hf := f81) (hc := hc)
            have r6 := b_jmp (h := r5) (hi := hf 100 _ rfl)
            have ed : rdI m (true :: false :: s2) = some (some (.jmp l), s3) := chkU_of m s2 s3 l _ hc
            rw [ed]
            exact Exists.intro y5 (And.intro (rb_le _ _ _ _ _ _ _ r6 (fin_le B (24 * m + 15 * L + 21) _ (16 * m + 11 * L + 11) (by lib_nat))) st5)
        | true =>
          obtain ⟨y4, r4, st4⟩ := b_push (h := r3) (st := st3) (b := true) (hi := hf 101 _ rfl)
          have r5 := b_jmp (h := r4) (hi := hf 102 _ rfl)
          exact Exists.intro y4 (And.intro (rb_le _ _ _ _ _ _ _ r5 (fin_le B (24 * m + 15 * L + 21) _ (24 * m + 15 * L + 16) (by lib_nat))) st4)

theorem rd_run (prog : List Ins) (o xE xB : Nat) (hf : Frag prog o (rdP xE xB)) (m N o0 : Nat)
    (x0 x : Nat -> List Bool) (h : Runs prog N o0 x0 o x) (hM : x 48 = tr m) (hT : x 50 = []) (hU : x 51 = []) :
    RdOut prog o0 x0 (N + (24 * m + 15 * (x 46).length + 21)) o xE xB m x (rdI m (x 46)) :=
  rd_core prog o xE xB hf m (x 46).length o0 x0 x (x 46) N x (Exists.intro N (And.intro (Nat.le_refl N) h))
    (And.intro rfl (And.intro rfl (And.intro hM (And.intro hT (And.intro hU (fun _ _ => rfl)))))) (Nat.le_refl _)

end Found.Pnp2385

#print axioms Found.Pnp2385.bindU_of
#print axioms Found.Pnp2385.bindU_none
#print axioms Found.Pnp2385.chkU_of
#print axioms Found.Pnp2385.chkU_none
#print axioms Found.Pnp2385.st_w
#print axioms Found.Pnp2385.ew_push
#print axioms Found.Pnp2385.ew_pop
#print axioms Found.Pnp2385.fin_le
#print axioms Found.Pnp2385.rd_core
#print axioms Found.Pnp2385.rd_run
