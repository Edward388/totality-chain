/-
  T330 piece 1306. found/Pnp1306 -- n steps of the short-read machine (route (a)-2, step (viii),
  PNP_MAP note 91 progress 42: if every instruction of P satisfies SOk, Q holds the clocked
  short-read translation of P (blocks at w + 8 n, L = |P|) and a jump to E at the exit block
  w + 8 L, and the clock T holds n ones, then from a corresponding configuration Q reaches E within
  5 n + 1 steps with the registers below T those of irunW n c, their counters as Cnt asks and at
  most n ones left on the clock, every register from 3 T + 1 on untouched (srun): either the clock runs out after n short-read steps, or the
  short-read machine has halted earlier and the exit block jumps to E).

  inth_lt, inth_ge, haltW, len_ones, e_run, srun.
    * haltW, srun.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1305
import lib.Semi

namespace Found.Pnp1306

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_pop_nil)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1304 (PlacedAt wBlk adr mnL mn_lt mn_ge Ab Be)
open Found.Pnp1305 (Cnt SCorr SOk sstep)

theorem inth_lt : forall (P : List IIns) (n : Nat), n < P.length -> Exists fun ins => inthI P n = some ins
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | i :: _, 0, _ => ⟨i, rfl⟩
  | _ :: P, n + 1, h => inth_lt P n (Nat.lt_of_succ_lt_succ h)

theorem inth_ge : forall (P : List IIns) (n : Nat), P.length <= n -> inthI P n = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: P, n + 1, h => inth_ge P n (Nat.le_of_succ_le_succ h)

/-- A halted short-read machine stays where it is. -/
theorem haltW (m : Nat) (xs : List (List Bool)) (P : List IIns) (c : Cfg) (h : inthI P c.pc = none) :
    forall n, irunW m xs P n c = c
  | 0 => rfl
  | n + 1 => by
    have e : istepW m xs P c = c := by show Found.Pnp1237.iexecW m xs c (inthI P c.pc) = c; rw [h]; rfl
    show irunW m xs P n (istepW m xs P c) = c
    rw [e]; exact haltW m xs P c h n

theorem len_ones : forall n, (onesL n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_ones n)

theorem e_run (n N1 N2 : Nat) (h1 : N1 <= 5) (h2 : N2 <= 5 * n + 1) : N1 + N2 <= 5 * (n + 1) + 1 := by
  have e : 5 * (n + 1) + 1 = 5 + (5 * n + 1) := by lib_nat
  rw [e]; exact Nat.add_le_add h1 h2

/-- n short-read steps of P run by the clocked translation in Q, ending at E. -/
theorem srun (xs : List (List Bool)) (Q : List IIns) (T m w E : Nat) (P : List IIns)
    (hQ : forall n ins, inthI P n = some ins -> PlacedAt Q (w + 8 * n) (wBlk T T E w P.length n ins))
    (hok : forall n ins, inthI P n = some ins -> SOk T ins)
    (hex : inthI Q (w + 8 * P.length) = some (.base (.jmp E))) :
    forall (n : Nat) (c d : Cfg), SCorr T m w P.length c d -> d.regs T = onesL n ->
      Exists fun N => Exists fun y => N <= 5 * n + 1 /\ IRuns xs Q N d.pc d.regs E y /\
        (forall r, r < T -> y r = (irunW m xs P n c).regs r) /\
        (forall r, r < T -> Cnt m ((irunW m xs P n c).regs r) (y (Ab T r)) (y (Be T r))) /\
        (y T).length <= n /\ (forall i, 3 * T + 1 <= i -> y i = d.regs i) := by
  intro n
  induction n with
  | zero =>
    intro c d hc hclk
    cases Nat.lt_or_ge c.pc P.length with
    | inl hlt =>
      obtain ⟨ins, hins⟩ := inth_lt P c.pc hlt
      have i0 : inthI Q (w + 8 * c.pc) = some (.base (.pop T E (w + 8 * c.pc + 1) (w + 8 * c.pc + 1))) :=
        (hQ c.pc ins hins 0 (Nat.zero_lt_succ _)).trans rfl
      have s0 := irun1_pop_nil xs Q _ T E _ _ i0 d.regs hclk
      have s1 : IRuns xs Q 1 d.pc d.regs E d.regs := by
        rw [hc.pc]; show IRuns xs Q 1 (w + 8 * mnL c.pc P.length) _ _ _; rw [mn_lt c.pc P.length hlt]; exact s0
      exact ⟨1, d.regs, Nat.le_refl 1, s1, hc.lo, hc.cnt, by rw [hclk]; exact Nat.le_refl 0, fun _ _ => rfl⟩
    | inr hge =>
      have s0 := irun1_jmp xs Q _ E hex d.regs
      have s1 : IRuns xs Q 1 d.pc d.regs E d.regs := by
        rw [hc.pc]; show IRuns xs Q 1 (w + 8 * mnL c.pc P.length) _ _ _; rw [mn_ge c.pc P.length hge]; exact s0
      exact ⟨1, d.regs, Nat.le_refl 1, s1, hc.lo, hc.cnt, by rw [hclk]; exact Nat.le_refl 0, fun _ _ => rfl⟩
  | succ n ih =>
    intro c d hc hclk
    cases Nat.lt_or_ge c.pc P.length with
    | inl hlt =>
      obtain ⟨ins, hins⟩ := inth_lt P c.pc hlt
      obtain ⟨N1, d1, h1, R1, hc1, hk1, hf1⟩ := sstep xs Q T m w E P.length P hQ c d ins hins hlt (hok c.pc ins hins) hc
        (onesL n) hclk
      obtain ⟨N2, y, h2, R2, ylo, ycnt, ycl, yf⟩ := ih (istepW m xs P c) d1 hc1 hk1
      exact ⟨N1 + N2, y, e_run n N1 N2 h1 h2, iruns_seq xs Q N1 N2 _ _ _ _ _ _ R1 R2, ylo, ycnt,
        Nat.le_trans ycl (Nat.le_succ n), fun i hi => (yf i hi).trans (hf1 i hi)⟩
    | inr hge =>
      have s0 := irun1_jmp xs Q _ E hex d.regs
      have s1 : IRuns xs Q 1 d.pc d.regs E d.regs := by
        rw [hc.pc]; show IRuns xs Q 1 (w + 8 * mnL c.pc P.length) _ _ _; rw [mn_ge c.pc P.length hge]; exact s0
      have hh : irunW m xs P (n + 1) c = c := haltW m xs P c (inth_ge P c.pc hge) (n + 1)
      refine ⟨1, d.regs, Nat.le_add_left 1 _, s1, fun r hr => by rw [hh]; exact hc.lo r hr,
        fun r hr => by rw [hh]; exact hc.cnt r hr, ?_, fun _ _ => rfl⟩
      rw [hclk, len_ones]; exact Nat.le_refl _

end Found.Pnp1306

#print axioms Found.Pnp1306.inth_lt
#print axioms Found.Pnp1306.inth_ge
#print axioms Found.Pnp1306.haltW
#print axioms Found.Pnp1306.len_ones
#print axioms Found.Pnp1306.e_run
#print axioms Found.Pnp1306.srun
