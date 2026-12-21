/-
  lib/acc/AccNofTwo.lean — T46 shared library, P vs NP cell 5' (round 3, Q1 of work/PNP_MAG.md): the two-party case of
  the sum-protocol route (AccNofFanin), proved outright. Player 0 holds the block variables (inB), player 1 the rest.
    sum2_rows   a two-player sum protocol with numbers ≤ S leaves at most S + 1 pairwise different rows
                (subfunctions on the block, AccNechCeil.Sub)
    sym1_lb     so a SYM∘AND circuit whose terms read at most one variable has at least (rows − 1) terms (remark, not
                proved here: inner product on n + n bits has 2^n different rows, giving 2^n − 1 terms)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNofFanin

namespace LibAccNofTwo
open LibAccMagNof LibAccNechED LibAccNechSep LibAccNechCount LibAccNofFanin

/-- two players: part 0 = block variables (inB), part 1 = the rest. -/
def part2 (inB : Nat → Bool) (i : Nat) : Nat := cond (inB i) 0 1

theorem part2_ne0 (inB : Nat → Bool) (i : Nat) (h : part2 inB i ≠ 0) : inB i = false := by
  cases e : inB i with
  | false => rfl
  | true => exact absurd (show part2 inB i = 0 by unfold part2; rw [e]; rfl) h

theorem part2_ne1 (inB : Nat → Bool) (i : Nat) (h : part2 inB i ≠ 1) : inB i = true := by
  cases e : inB i with
  | true => rfl
  | false => exact absurd (show part2 inB i = 1 by unfold part2; rw [e]; rfl) h

/-- **Two-party rows**: a two-player sum protocol with numbers ≤ S leaves at most S + 1 different rows. -/
theorem sum2_rows (inB : Nat → Bool) (S : Nat) (F : (Nat → Bool) → Bool) (hP : SumProt (part2 inB) 1 S F)
    (y0 : Nat → Bool) (Zs : List (Nat → Bool)) (hp : PW (LibAccNechCeil.Sub inB F) Zs) : Zs.length ≤ S + 1 := by
  match hP with
  | ⟨c, h, hsee, hle, hF⟩ =>
    have hsame : ∀ z1 z2, c 0 (LibAccNechAF.mix inB y0 z1) = c 0 (LibAccNechAF.mix inB y0 z2) → ¬ LibAccNechCeil.Sub inB F z1 z2 :=
      fun z1 z2 e ⟨y, hy⟩ => by
        have a1 : c 0 (LibAccNechAF.mix inB y z1) = c 0 (LibAccNechAF.mix inB y0 z1) :=
          hsee 0 _ _ (fun i hi => by have := part2_ne0 inB i hi; unfold LibAccNechAF.mix; rw [this]; rfl)
        have a2 : c 0 (LibAccNechAF.mix inB y z2) = c 0 (LibAccNechAF.mix inB y0 z2) :=
          hsee 0 _ _ (fun i hi => by have := part2_ne0 inB i hi; unfold LibAccNechAF.mix; rw [this]; rfl)
        have b : c 1 (LibAccNechAF.mix inB y z1) = c 1 (LibAccNechAF.mix inB y z2) :=
          hsee 1 _ _ (fun i hi => by have := part2_ne1 inB i hi; unfold LibAccNechAF.mix; rw [this]; rfl)
        apply hy
        rw [hF, hF]
        show h (0 + c 0 _ + c 1 _) = h (0 + c 0 _ + c 1 _)
        rw [a1, a2, e, b]
    have hpw : PW (fun a b => a ≠ b) (LibAccMcsp.mapB (fun z => c 0 (LibAccNechAF.mix inB y0 z)) Zs) :=
      pw_map _ _ _ (fun a b hab e => hsame a b e hab) Zs hp
    have hz : ∀ z, c 0 (LibAccNechAF.mix inB y0 z) < S + 1 := fun z => Nat.lt_succ_of_le (hle 0 _)
    have hpg := LibAccCertPos.pigeon _ _ (dist_of_pw _ hpw) (sub_map _ _ hz Zs)
    rw [len_map, len_rng] at hpg
    exact hpg

/-- **Fan-in 1**: a SYM∘AND circuit with terms of at most one variable needs at least (rows − 1) terms. -/
theorem sym1_lb (inB : Nat → Bool) (F : (Nat → Bool) → Bool) (h : Nat → Bool) (Ts : List (List Nat))
    (hk : AllLen 1 Ts) (hF : ∀ x, F x = h (cntT x Ts)) (y0 : Nat → Bool) (Zs : List (Nat → Bool))
    (hp : PW (LibAccNechCeil.Sub inB F) Zs) : Zs.length ≤ Ts.length + 1 :=
  have hs := nof_sim (part2 inB) 1 h Ts hk
  sum2_rows inB Ts.length F ⟨fun j x => cntJ (part2 inB) 1 x j Ts, h, fun j x x' hx => hs.2.1 j x x' hx,
    fun j x => hs.2.2 j x, fun x => (hF x).trans (hs.1 x)⟩ y0 Zs hp

end LibAccNofTwo

#print axioms LibAccNofTwo.part2_ne0
#print axioms LibAccNofTwo.part2_ne1
#print axioms LibAccNofTwo.sum2_rows
#print axioms LibAccNofTwo.sym1_lb
