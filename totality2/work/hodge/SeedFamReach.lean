/-
  hodge/SeedFamReach.lean — T41 cycle 1934 (goal G866a): the seed families G(36k), H(36k) (SeedFamGHAll: balanced and
  indecomposable for every k ≥ 1) are reached by the inductive closure of OpenCerts in one split step:
    G(36k) = {1, 24k+1, 36k−3} ⊔ {6k−1, 24k+2}:  completions std(36k, 3, 1) and {24k−1, 6k−1, 24k+2}
    H(36k) = {1, 12k+1, 24k+1} ⊔ {18k+3, 36k−6}:  completions std(36k, 3, 1) and {3, 18k+3, 36k−6}
  Tools: compl_bal (the completed complement of a completed Hodge part of a Hodge character is Hodge),
  splitOK_true, reach_short (length < 5 is the base), reach_step (one split step), StdBal.std1_bal.
    g_reach, h_reach   reach (36k) (units 36k) (f + 1) G(36k) = true, same for H
  Lean 4 core plus hodge/GpOpen, hodge/StdBal, hodge/SeedFamGHAll, hodge/PairsSplit; no axioms.
-/
import hodge.GpOpen
import hodge.StdBal
import hodge.SeedFamGHAll
import hodge.PairsSplit

namespace SeedFamReach
open FermatGens OpenCerts Indecomp QFamPrime SubsSum GpNoStep GpOpen TwistBal ModHand APDouble

theorem bal_gs (m : Nat) (L : List Nat) (t : Nat) : Indecomp.tsum m t L = gs (fun x => (t * x) % m) L := by
  rw [tsum_eq, SubsSum.tsum_gs]

theorem bal_congr (m : Nat) (X Y : List Nat) (h : ∀ f : Nat → Nat, gs f X = gs f Y) : bal m X = bal m Y := by
  rw [← hodge_bal, ← hodge_bal]; exact hodgeB_congr m _ X Y h

/-- the completed complement of a completed Hodge part of a Hodge character is Hodge -/
theorem compl_bal (m : Nat) (G A R : List Nat) (s : Nat) (hs0 : 0 < s) (hsm : s < m)
    (hgs : ∀ f : Nat → Nat, gs f A + gs f R = gs f G) (hG : bal m G = true) (hA : bal m ((m - s) :: A) = true) :
    bal m (s :: R) = true := by
  cases m with
  | zero => exact absurd hsm (Nat.not_lt_zero s)
  | succ m' =>
  unfold bal FermatPrime.units at *
  apply all_fr_intro
  intro t ht hp
  have hg := Nat.eq_of_beq_eq_true hp
  have g1 := beq_eq_h _ _ (all_fr_elim _ _ (m' + 1) hG t ht hp)
  have g2 := beq_eq_h _ _ (all_fr_elim _ _ (m' + 1) hA t ht hp)
  have pr := PairsSplit.pair_mod m' t s hg hs0 hsm
  rw [bal_gs, len_gs] at g1
  have g2' : ((t * (m' + 1 - s)) % (m' + 1) + Indecomp.tsum (m' + 1) t A)
      + ((t * (m' + 1 - s)) % (m' + 1) + Indecomp.tsum (m' + 1) t A) = (A.length + 1) * (m' + 1) := g2
  rw [bal_gs, len_gs] at g2'
  show Nat.beq (((t * s) % (m' + 1) + Indecomp.tsum (m' + 1) t R) + ((t * s) % (m' + 1) + Indecomp.tsum (m' + 1) t R))
    ((R.length + 1) * (m' + 1)) = true
  rw [bal_gs, len_gs R]
  have hs := hgs (fun x => (t * x) % (m' + 1))
  have hl := hgs (fun _ => 1)
  generalize gs (fun x => (t * x) % (m' + 1)) A = a at g2' hs
  generalize gs (fun x => (t * x) % (m' + 1)) R = r at hs ⊢
  generalize gs (fun x => (t * x) % (m' + 1)) G = g at g1 hs
  generalize gs (fun _ => 1) A = lA at g2' hl
  generalize gs (fun _ => 1) R = lR at hl ⊢
  generalize gs (fun _ => 1) G = lG at g1 hl
  generalize (t * s) % (m' + 1) = P at pr ⊢
  generalize (t * (m' + 1 - s)) % (m' + 1) = Q at pr g2'
  subst hs hl
  have key : P + r + (P + r) = (lR + 1) * (m' + 1) := FamBal.add_right_cancel' _ _ (Q + a + (Q + a)) (by
    calc P + r + (P + r) + (Q + a + (Q + a)) = (P + Q) + (P + Q) + ((a + r) + (a + r)) := by lib_nat
      _ = (m' + 1) + (m' + 1) + (lA + lR) * (m' + 1) := by rw [pr, g1]
      _ = (lR + 1) * (m' + 1) + (lA + 1) * (m' + 1) := by lib_nat
      _ = (lR + 1) * (m' + 1) + (Q + a + (Q + a)) := by rw [g2'])
  rw [key]; exact HalfGeneral.beq_self _

theorem ble_of_le : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => ble_of_le a b (Nat.le_of_succ_le_succ h)

theorem blt_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true := ble_of_le (a + 1) b h

theorem reach_short (m : Nat) (U L : List Nat) (hl : L.length < 5) : ∀ f, reach m U f L = true
  | 0 => by rw [reach_zero, blt_of_lt hl] <;> rfl
  | f + 1 => by rw [reach_succ, blt_of_lt hl] <;> rfl

theorem anySplit_true (m : Nat) (U : List Nat) (rec : List Nat → Bool) (c A : List Nat) (hA : splitOK m U rec c A = true) :
    ∀ L : List (List Nat), A ∈ L → anySplit m U rec c L = true
  | [], h => nomatch h
  | B :: L, h => by
    show (splitOK m U rec c B || anySplit m U rec c L) = true
    cases h with
    | head => rw [hA] <;> rfl
    | tail _ h' => rw [anySplit_true m U rec c A hA L h'] <;> cases splitOK m U rec c B <;> rfl

theorem splitOK_true (m : Nat) (U : List Nat) (rec : List Nat → Bool) (c A : List Nat) (hs : lsumN A % m ≠ 0)
    (h1 : Nat.blt (((m - lsumN A % m) :: A).length) c.length = true)
    (h2 : Nat.blt (((lsumN A % m) :: compl c A).length) c.length = true)
    (h3 : hodgeB m U ((m - lsumN A % m) :: A) = true) (h4 : hodgeB m U ((lsumN A % m) :: compl c A) = true)
    (h5 : rec ((m - lsumN A % m) :: A) = true) (h6 : rec ((lsumN A % m) :: compl c A) = true) :
    splitOK m U rec c A = true := by
  show (if Nat.beq (lsumN A % m) 0 = true then
      (!A.isEmpty && !(compl c A).isEmpty && hodgeB m U A && hodgeB m U (compl c A) && rec A && rec (compl c A))
    else
      (Nat.blt ((m - lsumN A % m) :: A).length c.length && Nat.blt ((lsumN A % m) :: compl c A).length c.length &&
        hodgeB m U ((m - lsumN A % m) :: A) && hodgeB m U ((lsumN A % m) :: compl c A) &&
        rec ((m - lsumN A % m) :: A) && rec ((lsumN A % m) :: compl c A))) = true
  have hb : Nat.beq (lsumN A % m) 0 = false := by
    cases e : Nat.beq (lsumN A % m) 0 with
    | false => rfl
    | true => exact absurd (beq_eq_h _ _ e) hs
  rw [hb]
  show (Nat.blt ((m - lsumN A % m) :: A).length c.length && Nat.blt ((lsumN A % m) :: compl c A).length c.length &&
        hodgeB m U ((m - lsumN A % m) :: A) && hodgeB m U ((lsumN A % m) :: compl c A) &&
        rec ((m - lsumN A % m) :: A) && rec ((lsumN A % m) :: compl c A)) = true
  rw [h1, h2, h3, h4, h5, h6] <;> rfl

/-- **one split step reaches c** -/
theorem reach_step (m : Nat) (c A R0 : List Nat) (f : Nat) (hA : A ∈ subs c)
    (hR0 : ∀ g : Nat → Nat, gs g A + gs g R0 = gs g c) (hs0 : 0 < lsumN A % m) (hsm : lsumN A % m < m)
    (hc : bal m c = true) (hA2 : bal m ((m - lsumN A % m) :: A) = true)
    (hl1 : A.length + 1 < c.length) (hl2 : R0.length + 1 < c.length) (hlA : A.length + 1 < 5) (hlR : R0.length + 1 < 5) :
    reach m (FermatPrime.units m) (f + 1) c = true := by
  have ⟨R, hR, hBR⟩ := compl_spec c A hA
  have hsum := fun g => SubsSum.splits_gs g c A R hR
  have hRR : ∀ g : Nat → Nat, gs g (compl c A) = gs g R0 := fun g => by
    rw [hBR g]; exact BalAppend.add_cancel (gs g A) _ _ (by rw [hsum g, hR0 g])
  have hlen : (compl c A).length = R0.length := by rw [len_gs, hRR, ← len_gs]
  have hB2 : bal m ((lsumN A % m) :: R0) = true := compl_bal m c A R0 _ hs0 hsm hR0 hc hA2
  have hB2' : hodgeB m (FermatPrime.units m) ((lsumN A % m) :: compl c A) = true := by
    rw [hodgeB_congr m _ _ ((lsumN A % m) :: R0) (fun g => by
      show g _ + gs g (compl c A) = g _ + gs g R0
      rw [hRR g]), hodge_bal]
    exact hB2
  have ok := splitOK_true m (FermatPrime.units m) (reach m (FermatPrime.units m) f) c A
    (fun e => by rw [e] at hs0; exact Nat.lt_irrefl 0 hs0)
    (blt_of_lt hl1) (blt_of_lt (by show (compl c A).length + 1 < c.length; rw [hlen]; exact hl2))
    (by rw [hodge_bal]; exact hA2) hB2'
    (reach_short m _ ((m - lsumN A % m) :: A) hlA f) (reach_short m _ ((lsumN A % m) :: compl c A) (by show (compl c A).length + 1 < 5; rw [hlen]; exact hlR) f)
  rw [reach_succ, anySplit_true _ _ _ c A ok (subs c) hA]
  cases Nat.blt c.length 5 <;> cases isStd m c <;> rfl

theorem mem_map_cons (x : Nat) (A : List Nat) : ∀ L : List (List Nat), A ∈ L → (x :: A) ∈ L.map (x :: ·)
  | [], h => nomatch h
  | B :: L, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map_cons x A L h')

theorem take (x : Nat) (A l : List Nat) (h : A ∈ subs l) : (x :: A) ∈ subs (x :: l) :=
  mem_app_l _ _ _ (mem_map_cons x A (subs l) h)

theorem skip (x : Nat) (A l : List Nat) (h : A ∈ subs l) : A ∈ subs (x :: l) :=
  mem_app_r _ _ _ h

theorem nil_subs : ([] : List Nat) ∈ subs [] := List.Mem.head _

/-- std(36(j+1), 3, 1) as a list -/
theorem std_list (j : Nat) : apL (1 + 1 + 1) 1 (12 * j + 11 + 1) ++ [(1 + 1 + 1) * (12 * j + 11 + 1) - (1 + 1 + 1)]
    = [1, 12 * j + 13, 24 * j + 25, 36 * j + 33] := by
  show [1 + 0 * (12 * j + 11 + 1), 1 + 1 * (12 * j + 11 + 1), 1 + 2 * (12 * j + 11 + 1)]
      ++ [(1 + 1 + 1) * (12 * j + 11 + 1) - (1 + 1 + 1)] = _
  rw [show 1 + 0 * (12 * j + 11 + 1) = 1 by lib_nat, show 1 + 1 * (12 * j + 11 + 1) = 12 * j + 13 by lib_nat,
    show 1 + 2 * (12 * j + 11 + 1) = 24 * j + 25 by lib_nat,
    show (1 + 1 + 1) * (12 * j + 11 + 1) = (36 * j + 33) + (1 + 1 + 1) by lib_nat, add_sub'] <;> rfl

theorem std_bal (j : Nat) : bal (36 * j + 36) [1, 12 * j + 13, 24 * j + 25, 36 * j + 33] = true := by
  have h := StdBal.std1_bal 1 (12 * j + 11) (Nat.succ_pos _)
  rw [std_list, show (1 + 1 + 1) * (12 * j + 11 + 1) = 36 * j + 36 by lib_nat] at h
  exact h

theorem sub1 (x : Nat) : (x + 1) - 1 = x := add_sub' x 1

theorem G_eq (j : Nat) : SeedFamGH.G (j + 1) = [1, 6 * j + 5, 24 * j + 25, 24 * j + 26, 36 * j + 33] := by
  show [1, 6 * (j + 1) - 1, 24 * (j + 1) + 1, 24 * (j + 1) + 2, 36 * (j + 1) - 3] = _
  rw [show 6 * (j + 1) = (6 * j + 5) + 1 by lib_nat, sub1, show 24 * (j + 1) + 1 = 24 * j + 25 by lib_nat,
    show 24 * (j + 1) + 2 = 24 * j + 26 by lib_nat, show 36 * (j + 1) = (36 * j + 33) + 3 by lib_nat, add_sub']

theorem H_eq (j : Nat) : SeedFamGH.H (j + 1) = [1, 12 * j + 13, 24 * j + 25, 18 * j + 21, 36 * j + 30] := by
  show [1, 12 * (j + 1) + 1, 24 * (j + 1) + 1, 18 * (j + 1) + 3, 36 * (j + 1) - 6] = _
  rw [show 12 * (j + 1) + 1 = 12 * j + 13 by lib_nat, show 24 * (j + 1) + 1 = 24 * j + 25 by lib_nat,
    show 18 * (j + 1) + 3 = 18 * j + 21 by lib_nat, show 36 * (j + 1) = (36 * j + 30) + 6 by lib_nat, add_sub']

theorem lt_m (j x : Nat) (h : x + 1 ≤ 36 * j + 36) : x < 36 * j + 36 := h

/-- **G(36k) is reached for every k ≥ 1.** -/
theorem g_reach (j f : Nat) :
    reach (36 * (j + 1)) (FermatPrime.units (36 * (j + 1))) (f + 1) (SeedFamGH.G (j + 1)) = true := by
  have hb := (SeedFamGHAll.g_seed (j + 1) (Nat.succ_pos j)).1
  rw [G_eq, show 36 * (j + 1) = 36 * j + 36 by lib_nat] at *
  have hls : lsumN [1, 24 * j + 25, 36 * j + 33] % (36 * j + 36) = 24 * j + 23 :=
    APPair.mod_rep _ _ _ 1 (lt_m j _ (Nat.le.intro (k := 12 * j + 12) (by lib_nat))) (by show 1 + (24 * j + 25 + (36 * j + 33 + 0)) = _; lib_nat)
  have hms : 36 * j + 36 - (24 * j + 23) = 12 * j + 13 := by
    rw [show 36 * j + 36 = (12 * j + 13) + (24 * j + 23) by lib_nat]; exact add_sub' _ _
  apply reach_step (36 * j + 36) _ [1, 24 * j + 25, 36 * j + 33] [6 * j + 5, 24 * j + 26] f
  · exact take _ _ _ (skip _ _ _ (take _ _ _ (skip _ _ _ (take _ _ _ nil_subs))))
  · intro g
    show (g 1 + (g (24 * j + 25) + (g (36 * j + 33) + 0))) + (g (6 * j + 5) + (g (24 * j + 26) + 0))
      = g 1 + (g (6 * j + 5) + (g (24 * j + 25) + (g (24 * j + 26) + (g (36 * j + 33) + 0))))
    lib_nat
  · rw [hls]; exact Nat.succ_pos _
  · rw [hls]; exact lt_m j _ (Nat.le.intro (k := 12 * j + 12) (by lib_nat))
  · exact hb
  · rw [hls, hms, bal_congr _ _ [1, 12 * j + 13, 24 * j + 25, 36 * j + 33] (fun g => by
      show g (12 * j + 13) + (g 1 + (g (24 * j + 25) + (g (36 * j + 33) + 0)))
        = g 1 + (g (12 * j + 13) + (g (24 * j + 25) + (g (36 * j + 33) + 0)))
      lib_nat)]
    exact std_bal j
  · exact Nat.lt_succ_self 4
  · exact Nat.le.intro (k := 1) rfl
  · exact Nat.lt_succ_self 4
  · exact Nat.le.intro (k := 1) rfl

/-- **H(36k) is reached for every k ≥ 1.** -/
theorem h_reach (j f : Nat) :
    reach (36 * (j + 1)) (FermatPrime.units (36 * (j + 1))) (f + 1) (SeedFamGH.H (j + 1)) = true := by
  have hb := (SeedFamGHAll.h_seed (j + 1) (Nat.succ_pos j)).1
  rw [H_eq, show 36 * (j + 1) = 36 * j + 36 by lib_nat] at *
  have hls : lsumN [1, 12 * j + 13, 24 * j + 25] % (36 * j + 36) = 3 :=
    APPair.mod_rep _ _ _ 1 (lt_m j _ (Nat.le.intro (k := 36 * j + 32) (by lib_nat))) (by show 1 + (12 * j + 13 + (24 * j + 25 + 0)) = _; lib_nat)
  have hms : 36 * j + 36 - 3 = 36 * j + 33 := by
    rw [show 36 * j + 36 = (36 * j + 33) + 3 by lib_nat]; exact add_sub' _ _
  apply reach_step (36 * j + 36) _ [1, 12 * j + 13, 24 * j + 25] [18 * j + 21, 36 * j + 30] f
  · exact take _ _ _ (take _ _ _ (take _ _ _ (skip _ _ _ (skip _ _ _ nil_subs))))
  · intro g
    show (g 1 + (g (12 * j + 13) + (g (24 * j + 25) + 0))) + (g (18 * j + 21) + (g (36 * j + 30) + 0))
      = g 1 + (g (12 * j + 13) + (g (24 * j + 25) + (g (18 * j + 21) + (g (36 * j + 30) + 0))))
    lib_nat
  · rw [hls]; exact Nat.succ_pos _
  · rw [hls]; exact lt_m j _ (Nat.le.intro (k := 36 * j + 32) (by lib_nat))
  · exact hb
  · rw [hls, hms, bal_congr _ _ [1, 12 * j + 13, 24 * j + 25, 36 * j + 33] (fun g => by
      show g (36 * j + 33) + (g 1 + (g (12 * j + 13) + (g (24 * j + 25) + 0)))
        = g 1 + (g (12 * j + 13) + (g (24 * j + 25) + (g (36 * j + 33) + 0)))
      lib_nat)]
    exact std_bal j
  · exact Nat.lt_succ_self 4
  · exact Nat.le.intro (k := 1) rfl
  · exact Nat.lt_succ_self 4
  · exact Nat.le.intro (k := 1) rfl

end SeedFamReach

#print axioms SeedFamReach.bal_gs
#print axioms SeedFamReach.bal_congr
#print axioms SeedFamReach.compl_bal
#print axioms SeedFamReach.ble_of_le
#print axioms SeedFamReach.blt_of_lt
#print axioms SeedFamReach.reach_short
#print axioms SeedFamReach.anySplit_true
#print axioms SeedFamReach.splitOK_true
#print axioms SeedFamReach.reach_step
#print axioms SeedFamReach.mem_map_cons
#print axioms SeedFamReach.take
#print axioms SeedFamReach.skip
#print axioms SeedFamReach.nil_subs
#print axioms SeedFamReach.std_list
#print axioms SeedFamReach.std_bal
#print axioms SeedFamReach.sub1
#print axioms SeedFamReach.G_eq
#print axioms SeedFamReach.H_eq
#print axioms SeedFamReach.lt_m
#print axioms SeedFamReach.g_reach
#print axioms SeedFamReach.h_reach
