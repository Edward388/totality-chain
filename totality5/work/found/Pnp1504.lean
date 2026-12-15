/-
  T330 piece 1504. found/Pnp1504 -- n steps of the short-read machine with block-dependent exits
  (route (a)-2, PNP_MAP note 91 progress 135): srunE is srun of Pnp1306 where the clock test of block
  n exits to Ef n and the exit block w + 8 L jumps to Ef L. The run then ends at Ef of the clamped
  end pc, mnL (irunW m xs P n c).pc L, with the same register facts as srun. With Ef a = Z + 2 a and
  the ladder of Pnp1505 this puts the end pc into a register.

  srunE.
    * srunE.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1503
import found.Pnp1306

namespace Found.Pnp1504

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_pop_nil)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1304 (PlacedAt wBlk adr mnL mn_lt mn_ge Ab Be)
open Found.Pnp1305 (Cnt SCorr SOk)
open Found.Pnp1306 (inth_lt inth_ge haltW len_ones e_run)
open Found.Pnp1503 (sstepE)

/-- n steps of the short-read machine with block-dependent exits. -/
theorem srunE (xs : List (List Bool)) (Q : List IIns) (T m w : Nat) (Ef : Nat -> Nat) (P : List IIns)
    (hQ : forall n ins, inthI P n = some ins -> PlacedAt Q (w + 8 * n) (wBlk T T (Ef n) w P.length n ins))
    (hok : forall n ins, inthI P n = some ins -> SOk T ins)
    (hex : inthI Q (w + 8 * P.length) = some (.base (.jmp (Ef P.length)))) :
    forall (n : Nat) (c d : Cfg), SCorr T m w P.length c d -> d.regs T = onesL n ->
      Exists fun N => Exists fun y => N <= 5 * n + 1 /\ IRuns xs Q N d.pc d.regs (Ef (mnL (irunW m xs P n c).pc P.length)) y /\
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
      have i0 : inthI Q (w + 8 * c.pc) = some (.base (.pop T (Ef c.pc) (w + 8 * c.pc + 1) (w + 8 * c.pc + 1))) :=
        (hQ c.pc ins hins 0 (Nat.zero_lt_succ _)).trans rfl
      have s0 := irun1_pop_nil xs Q _ T (Ef c.pc) _ _ i0 d.regs hclk
      have s1 : IRuns xs Q 1 d.pc d.regs (Ef (mnL (irunW m xs P 0 c).pc P.length)) d.regs := by
        rw [hc.pc]; show IRuns xs Q 1 (w + 8 * mnL c.pc P.length) _ (Ef (mnL c.pc P.length)) _
        rw [mn_lt c.pc P.length hlt]; exact s0
      exact ⟨1, d.regs, Nat.le_refl 1, s1, hc.lo, hc.cnt, by rw [hclk]; exact Nat.le_refl 0, fun _ _ => rfl⟩
    | inr hge =>
      have s0 := irun1_jmp xs Q _ (Ef P.length) hex d.regs
      have s1 : IRuns xs Q 1 d.pc d.regs (Ef (mnL (irunW m xs P 0 c).pc P.length)) d.regs := by
        rw [hc.pc]; show IRuns xs Q 1 (w + 8 * mnL c.pc P.length) _ (Ef (mnL c.pc P.length)) _
        rw [mn_ge c.pc P.length hge]; exact s0
      exact ⟨1, d.regs, Nat.le_refl 1, s1, hc.lo, hc.cnt, by rw [hclk]; exact Nat.le_refl 0, fun _ _ => rfl⟩
  | succ n ih =>
    intro c d hc hclk
    cases Nat.lt_or_ge c.pc P.length with
    | inl hlt =>
      obtain ⟨ins, hins⟩ := inth_lt P c.pc hlt
      obtain ⟨N1, d1, h1, R1, hc1, hk1, hf1⟩ := sstepE xs Q T m w Ef P.length P hQ c d ins hins hlt (hok c.pc ins hins) hc
        (onesL n) hclk
      obtain ⟨N2, y, h2, R2, ylo, ycnt, ycl, yf⟩ := ih (istepW m xs P c) d1 hc1 hk1
      exact ⟨N1 + N2, y, e_run n N1 N2 h1 h2, iruns_seq xs Q N1 N2 _ _ _ _ _ _ R1 R2, ylo, ycnt,
        Nat.le_trans ycl (Nat.le_succ n), fun i hi => (yf i hi).trans (hf1 i hi)⟩
    | inr hge =>
      have s0 := irun1_jmp xs Q _ (Ef P.length) hex d.regs
      have hh : irunW m xs P (n + 1) c = c := haltW m xs P c (inth_ge P c.pc hge) (n + 1)
      have s1 : IRuns xs Q 1 d.pc d.regs (Ef (mnL (irunW m xs P (n + 1) c).pc P.length)) d.regs := by
        rw [hh, hc.pc]; show IRuns xs Q 1 (w + 8 * mnL c.pc P.length) _ (Ef (mnL c.pc P.length)) _
        rw [mn_ge c.pc P.length hge]; exact s0
      refine ⟨1, d.regs, Nat.le_add_left 1 _, s1, fun r hr => by rw [hh]; exact hc.lo r hr,
        fun r hr => by rw [hh]; exact hc.cnt r hr, ?_, fun _ _ => rfl⟩
      rw [hclk, len_ones]; exact Nat.le_refl _

end Found.Pnp1504

#print axioms Found.Pnp1504.srunE
