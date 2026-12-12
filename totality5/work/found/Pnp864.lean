/-
  T330 piece 864. found/Pnp864 -- keeping the output of a record in a register (route (a)-2, route
  R1: the streaming check reads the output of record s once, stores it as [] (no output), [false]
  or [true] in a register O, and branches on it later with one pop, which has exactly the three
  exits empty, 0 and 1).

  encOut none = [], encOut (some b) = [b]. OutRegAt: the output read of Pnp855 at o whose exits are
  X (none), a push of false at eF and a push of true at eT, each followed by a jump to X. From the
  position at s (w + 2) + w it reaches X with the position at (s + 1)(w + 2) and
  O = encOut (lg s).out ++ x O (outreg_run). A pop of O at a later point goes to the exit outX of
  Pnp855 chosen by that output and empties O (pop_out).
    * encOut, OutRegAt; outreg_run, pop_out.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp855

namespace Found.Pnp864

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp786 (Ev)
open Found.Pnp795 (encLog)
open Found.Pnp805 (nthS)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp819 (ones)
open Found.Pnp831 (beq_symm)
open Found.Pnp855 (OutAt outX out_run)

def encOut : Option Bool -> List Bool
  | none => []
  | some b => [b]

structure OutRegAt (q : List IIns) (o k i t Z O F T1 R eF eT X : Nat) : Prop where
  ot : OutAt q o k i t Z O F T1 X eF eT
  pf : inthI q eF = some (.base (.push R false))
  jf : inthI q (eF + 1) = some (.base (.jmp X))
  pt : inthI q eT = some (.base (.push R true))
  jt : inthI q (eT + 1) = some (.base (.jmp X))

theorem outreg_run (xs : List (List Bool)) (q : List IIns) (o k i t Z O F T1 R eF eT X : Nat)
    (h : OutRegAt q o k i t Z O F T1 R eF eT X) (hit : Nat.beq i t = false) (hRi : Nat.beq R i = false)
    (hRt : Nat.beq R t = false) (w : Nat) (lg : Nat -> Ev) (T s : Nat) (hk : nthS xs k = some (encLog w lg T))
    (hs : s < T) (x : Nat -> List Bool) (hx : binV (x i) = s * (w + 2) + w) (ht : x t = []) :
    Exists fun N => Exists fun y => N + 6 * ones (y i) <= 23 + 6 * ones (x i) /\ IRuns xs q N o x X y /\
      binV (y i) = (s + 1) * (w + 2) /\ y t = [] /\ y R = encOut (lg s).out ++ x R /\
      forall r, Nat.beq r i = false -> Nat.beq r t = false -> Nat.beq r R = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, i1, t1, k1⟩ := out_run xs q o k i t Z O F T1 X eF eT h.ot hit w lg T s hk hs x hx ht
  have y1R : y1 R = x R := k1 R hRi hRt
  cases e : (lg s).out with
  | none =>
    rw [e] at R1
    refine ⟨N1, y1, Nat.le_trans b1 (Nat.add_le_add_right (Nat.le_add_right 21 2) _), R1, i1, t1, by rw [y1R]; rfl,
      fun r ri rt _ => k1 r ri rt⟩
  | some b =>
    rw [e] at R1
    cases b with
    | false =>
      have r2 := irun1_push xs q eF R false h.pf y1
      have r3 := irun1_jmp xs q (eF + 1) X h.jf (upd y1 R (false :: y1 R))
      refine ⟨N1 + 1 + 1, upd y1 R (false :: y1 R), ?_, iruns_seq xs q _ 1 o (eF + 1) X x _ _
        (iruns_seq xs q N1 1 o eF (eF + 1) x y1 _ R1 r2) r3, ?_, ?_, ?_, ?_⟩
      · rw [upd_other y1 R i _ (beq_symm R i hRi)]
        have e2 : N1 + 1 + 1 + 6 * ones (y1 i) = N1 + 6 * ones (y1 i) + 2 := by lib_nat
        have e3 : 23 + 6 * ones (x i) = 21 + 6 * ones (x i) + 2 := by lib_nat
        rw [e2, e3]
        exact Nat.add_le_add_right b1 2
      · rw [upd_other y1 R i _ (beq_symm R i hRi)]; exact i1
      · rw [upd_other y1 R t _ (beq_symm R t hRt)]; exact t1
      · rw [upd_same, y1R]; rfl
      · intro r ri rt rR; rw [upd_other y1 R r _ rR]; exact k1 r ri rt
    | true =>
      have r2 := irun1_push xs q eT R true h.pt y1
      have r3 := irun1_jmp xs q (eT + 1) X h.jt (upd y1 R (true :: y1 R))
      refine ⟨N1 + 1 + 1, upd y1 R (true :: y1 R), ?_, iruns_seq xs q _ 1 o (eT + 1) X x _ _
        (iruns_seq xs q N1 1 o eT (eT + 1) x y1 _ R1 r2) r3, ?_, ?_, ?_, ?_⟩
      · rw [upd_other y1 R i _ (beq_symm R i hRi)]
        have e2 : N1 + 1 + 1 + 6 * ones (y1 i) = N1 + 6 * ones (y1 i) + 2 := by lib_nat
        have e3 : 23 + 6 * ones (x i) = 21 + 6 * ones (x i) + 2 := by lib_nat
        rw [e2, e3]
        exact Nat.add_le_add_right b1 2
      · rw [upd_other y1 R i _ (beq_symm R i hRi)]; exact i1
      · rw [upd_other y1 R t _ (beq_symm R t hRt)]; exact t1
      · rw [upd_same, y1R]; rfl
      · intro r ri rt rR; rw [upd_other y1 R r _ rR]; exact k1 r ri rt

theorem pop_out (xs : List (List Bool)) (q : List IIns) (o R eN eF eT : Nat)
    (h : inthI q o = some (.base (.pop R eN eF eT))) (ov : Option Bool) (x : Nat -> List Bool)
    (hR : x R = encOut ov) : Exists fun y => IRuns xs q 1 o x (outX eN eF eT ov) y /\ y R = [] /\
      forall r, Nat.beq r R = false -> y r = x r := by
  cases ov with
  | none => exact ⟨x, irun1_pop_nil xs q o R eN eF eT h x hR, hR, fun _ _ => rfl⟩
  | some b =>
    have := irun1_pop_cons xs q o R eN eF eT h x b [] hR
    refine ⟨upd x R [], ?_, upd_same x R [], fun r hr => upd_other x R r _ hr⟩
    cases b <;> exact this

end Found.Pnp864

#print axioms Found.Pnp864.outreg_run
#print axioms Found.Pnp864.pop_out
