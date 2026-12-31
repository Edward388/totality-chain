/-
  lib/acc/AccTB6G.lean — T46 shared library, P vs NP cell 5' (round 1016, W66mix step 4).
  **Mixed MOD_6 circuits after grouping inputs** (tb6G). The used positions z < n (act) are grouped (grp) into
  (s+1) m nonempty groups on which every large gate has even total weight (gw). If small gates of fan-in <= s and
  B large MOD_6 gates (any weights) separate the origin from all nonzero inputs among the first n by the mod-6
  count of gates that are on, then m <= (2^(s+1) + B) (2s). Proof: change variables (sub; wsum_sub turns the weighted
  counts into group weights, cntS_img bounds the fan-in in the group variables) and apply AccTB6M.tb6M.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTB6M
namespace LibAccTB6G
set_option autoImplicit false
open DetChain
open LibMod (ZN znR md)

open LibAccInterp (cntS)
open LibAccTB6 (cnt cnt_congr)
open LibAccTB6M (wsum wsum_congr wsum_false cnt_congrB tb6M)
open LibAccTBFan (cntS_mono)

/-- Positions z < n that are used and belong to group t. -/
def memG (act : Nat → Bool) (grp : Nat → Nat) (z t : Nat) : Bool := act z && Nat.beq (grp z) t

/-- The input given by the variables v: a used position z takes the value of its group's variable. -/
def sub (act : Nat → Bool) (grp : Nat → Nat) (v : Nat → Bool) : Nat → Bool := fun z => act z && v (grp z)

/-- Total weight of group t among positions z < n. -/
def gw (act : Nat → Bool) (grp : Nat → Nat) (w : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => gw act grp w t n + cond (memG act grp n t) (w n) 0

theorem beq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases e : Nat.beq a b
  · cases e2 : Nat.beq b a
    · rfl
    · rw [Nat.eq_of_beq_eq_true e2, LibMod.beq_self] at e; exact e.symm
  · rw [Nat.eq_of_beq_eq_true e, LibMod.beq_self]

theorem wsum_false_w (v : Nat → Bool) : ∀ M, wsum (fun _ => 0) v M = 0
  | 0 => rfl
  | M + 1 => by show wsum (fun _ => 0) v M + cond (v M) 0 0 = 0; rw [wsum_false_w v M]; cases v M <;> rfl

theorem wsum_congrW (W W' : Nat → Nat) (v : Nat → Bool) : ∀ M, (∀ t, t < M → W t = W' t) → wsum W v M = wsum W' v M
  | 0, _ => rfl
  | M + 1, h => by
    show wsum W v M + cond (v M) (W M) 0 = wsum W' v M + cond (v M) (W' M) 0
    rw [wsum_congrW W W' v M (fun t ht => h t (Nat.lt_succ_of_lt ht)), h M (Nat.lt_succ_self M)]

/-- Adding weight c at one variable t0 < M changes the weighted count by c when v t0 is on. -/
theorem wsum_bump (W : Nat → Nat) (v : Nat → Bool) (t0 c : Nat) : ∀ M,
    wsum (fun t => W t + cond (Nat.beq t t0) c 0) v M = wsum W v M + cond (Nat.blt t0 M && v t0) c 0
  | 0 => by show 0 = 0 + cond (false && v t0) c 0; cases v t0 <;> rfl
  | M + 1 => by
    show wsum (fun t => W t + cond (Nat.beq t t0) c 0) v M + cond (v M) (W M + cond (Nat.beq M t0) c 0) 0
      = wsum W v M + cond (v M) (W M) 0 + cond (Nat.blt t0 (M + 1) && v t0) c 0
    rw [wsum_bump W v t0 c M]
    cases e : Nat.beq M t0
    · have hne : M ≠ t0 := fun q => by rw [q, LibMod.beq_self] at e; exact Bool.noConfusion e
      have hb : Nat.blt t0 (M + 1) = Nat.blt t0 M := by
        cases e2 : Nat.blt t0 M
        · have h1 : ¬ t0 < M := fun hl => by rw [LibAccFanin1.blt_t hl] at e2; exact Bool.noConfusion e2
          exact LibAccFanin1.blt_f (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (fun q => hne q))
        · exact LibAccFanin1.blt_t (Nat.lt_succ_of_lt (Nat.le_of_ble_eq_true e2))
      rw [hb]
      generalize cond (Nat.blt t0 M && v t0) c 0 = X
      cases v M
      · show wsum W v M + X + 0 = wsum W v M + 0 + X; lib_nat
      · show wsum W v M + X + (W M + 0) = wsum W v M + W M + X; lib_nat
    · have e1 : M = t0 := Nat.eq_of_beq_eq_true e
      subst e1
      rw [LibAccFanin1.blt_f (Nat.le_refl M), LibAccFanin1.blt_t (Nat.lt_succ_self M)]
      cases v M
      · rfl
      · show wsum W v M + 0 + (W M + c) = wsum W v M + W M + c; lib_nat

/-- **Change of variables for weighted counts.** -/
theorem wsum_sub (act : Nat → Bool) (grp : Nat → Nat) (w : Nat → Nat) (v : Nat → Bool) (M : Nat) : ∀ n,
    (∀ z, z < n → act z = true → grp z < M) →
    wsum w (sub act grp v) n = wsum (fun t => gw act grp w t n) v M
  | 0, _ => by rw [show (fun t => gw act grp w t 0) = (fun _ => 0) from rfl]; exact (wsum_false_w v M).symm
  | n + 1, h => by
    show wsum w (sub act grp v) n + cond (act n && v (grp n)) (w n) 0
      = wsum (fun t => gw act grp w t n + cond (act n && Nat.beq (grp n) t) (w n) 0) v M
    rw [wsum_sub act grp w v M n (fun z hz => h z (Nat.lt_succ_of_lt hz))]
    cases ha : act n
    · show _ + 0 = wsum (fun t => gw act grp w t n + cond false (w n) 0) v M
      exact wsum_congrW _ _ v M (fun t _ => rfl)
    · have hM : grp n < M := h n (Nat.lt_succ_self n) ha
      have e : wsum (fun t => gw act grp w t n + cond (true && Nat.beq (grp n) t) (w n) 0) v M
          = wsum (fun t => gw act grp w t n + cond (Nat.beq t (grp n)) (w n) 0) v M :=
        wsum_congrW _ _ v M (fun t _ => by rw [beq_comm]; rfl)
      rw [e, wsum_bump, LibAccFanin1.blt_t hM]

open LibAccTB6 (anyM anyM_of)

theorem cntS_or_le (A B : Nat → Bool) : ∀ M, cntS (fun t => A t || B t) M ≤ cntS A M + cntS B M
  | 0 => Nat.le_refl 0
  | M + 1 => by
    show cntS (fun t => A t || B t) M + cond (A M || B M) 1 0 ≤ cntS A M + cond (A M) 1 0 + (cntS B M + cond (B M) 1 0)
    have ih := cntS_or_le A B M
    have h1 : cond (A M || B M) 1 0 ≤ cond (A M) 1 0 + cond (B M) 1 0 := by
      cases A M <;> cases B M <;> decide
    have e : cntS A M + cond (A M) 1 0 + (cntS B M + cond (B M) 1 0) = (cntS A M + cntS B M) + (cond (A M) 1 0 + cond (B M) 1 0) := by
      generalize cntS A M = a; generalize cntS B M = b; generalize cond (A M) 1 0 = c; generalize cond (B M) 1 0 = d; lib_nat
    rw [e]; exact Nat.add_le_add ih h1

theorem cntS_beq (c : Nat) : ∀ M, cntS (fun t => Nat.beq c t) M = cond (Nat.blt c M) 1 0
  | 0 => rfl
  | M + 1 => by
    show cntS (fun t => Nat.beq c t) M + cond (Nat.beq c M) 1 0 = cond (Nat.blt c (M + 1)) 1 0
    rw [cntS_beq c M]
    match Nat.lt_or_ge c M with
    | .inl hl =>
      rw [LibAccFanin1.blt_t hl, LibAccFanin1.blt_t (Nat.lt_succ_of_lt hl),
        LibAccSig3NLogN.beq_false_of_ne _ _ (fun q => by rw [q] at hl; exact Nat.lt_irrefl M hl)]; rfl
    | .inr hg =>
      rw [LibAccFanin1.blt_f hg]
      match Nat.lt_or_ge M c with
      | .inl hl =>
        rw [LibAccFanin1.blt_f (Nat.succ_le_of_lt hl), LibAccSig3NLogN.beq_false_of_ne _ _ (fun q => by rw [q] at hl; exact Nat.lt_irrefl M hl)]; rfl
      | .inr hg2 =>
        have e : c = M := Nat.le_antisymm hg2 hg
        rw [e, LibMod.beq_self, LibAccFanin1.blt_t (Nat.lt_succ_self M)]; rfl

theorem cntS_le_of (A B : Nat → Bool) (h : ∀ z, A z = true → B z = true) : ∀ M, cntS A M ≤ cntS B M
  | 0 => Nat.le_refl 0
  | M + 1 => by
    show cntS A M + cond (A M) 1 0 ≤ cntS B M + cond (B M) 1 0
    apply Nat.add_le_add (cntS_le_of A B h M)
    cases e : A M
    · exact Nat.zero_le _
    · rw [h M e]; exact Nat.le_refl _

theorem cntS_and_le (b : Bool) (f : Nat → Bool) (M : Nat) : cntS (fun t => b && f t) M ≤ cond b (cntS f M) 0 := by
  cases b
  · exact Nat.le_of_eq (Eq.trans (cntS_le_of_zero M) rfl)
  · exact cntS_le_of _ _ (fun z hz => hz) M
where
  cntS_le_of_zero : ∀ M, cntS (fun t => false && f t) M = 0
    | 0 => rfl
    | M + 1 => by show cntS (fun t => false && f t) M + 0 = 0; rw [cntS_le_of_zero M]

/-- The number of groups that a gate meets is at most the number of used positions it reads. -/
theorem cntS_img (P : Nat → Bool) (grp : Nat → Nat) (M : Nat) : ∀ n,
    cntS (fun t => anyM (fun z => P z && Nat.beq (grp z) t) n) M ≤ cntS P n
  | 0 => Nat.le_of_eq (cntS_zeroF M)
  | n + 1 => by
    show cntS (fun t => anyM (fun z => P z && Nat.beq (grp z) t) n || (P n && Nat.beq (grp n) t)) M ≤ cntS P n + cond (P n) 1 0
    apply Nat.le_trans (cntS_or_le _ _ M)
    apply Nat.add_le_add (cntS_img P grp M n)
    apply Nat.le_trans (cntS_and_le (P n) (fun t => Nat.beq (grp n) t) M)
    cases P n
    · exact Nat.le_refl 0
    · show cntS (fun t => Nat.beq (grp n) t) M ≤ 1
      rw [cntS_beq]; cases Nat.blt (grp n) M <;> decide
where
  cntS_zeroF : ∀ M, cntS (fun _ => anyM (fun z => P z && Nat.beq (grp z) 0) 0) M = 0
    | 0 => rfl
    | M + 1 => by show cntS (fun _ => false) M + 0 = 0; exact cntS_zeroF M

/-- **Mixed MOD_6 circuits after grouping the inputs.** Positions z < n that are used (act) are grouped into
    (s+1) m nonempty groups (grp); every large gate b has even total weight on each group. If small gates of
    fan-in <= s and the B large MOD_6 gates have a mod-6 count separating the origin from all nonzero inputs among
    the first n, then m <= (2^(s+1) + B) (2s). -/
theorem tb6G (r n m s B : Nat) (hs : 1 ≤ s) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hfan : ∀ i, cntS (S i) n ≤ s)
    (h : Nat → Nat → Bool) (w : Nat → Nat → Nat)
    (act : Nat → Bool) (grp : Nat → Nat) (hact : ∀ z, n ≤ z → act z = false)
    (hgrp : ∀ z, z < n → act z = true → grp z < (s + 1) * m)
    (hne : ∀ t, t < (s + 1) * m → ∃ z, z < n ∧ act z = true ∧ grp z = t)
    (hev : ∀ b t, t < (s + 1) * m → md 2 (gw act grp (w b) t n) = 0)
    (hSep : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w b) x n))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r + cnt (fun b => h b (md 6 (wsum (w b) (fun _ => false) n))) B)) :
    m ≤ (2 ^ (s + 1) + B) * (s + s) := by
  let M := (s + 1) * m
  let S' : Nat → Nat → Bool := fun i t => anyM (fun z => (S i z && act z) && Nat.beq (grp z) t) n
  let W : Nat → Nat → Nat := fun b t => gw act grp (w b) t n
  refine tb6M r m s B hs (fun i v => g i (sub act grp v)) S' ?_ ?_ h W hev ?_
  · intro i v v' hvv
    apply hg i
    intro z hz
    show (act z && v (grp z)) = (act z && v' (grp z))
    cases ha : act z
    · rfl
    · have hzn : z < n := by
        match Nat.lt_or_ge z n with
        | .inl hl => exact hl
        | .inr hg2 => rw [hact z hg2] at ha; exact absurd ha (fun q => Bool.noConfusion q)
      have hs' : S' i (grp z) = true := anyM_of _ n z hzn (by rw [hz, ha, LibMod.beq_self]; rfl)
      show v (grp z) = v' (grp z)
      exact hvv (grp z) hs'
  · intro i
    exact Nat.le_trans (cntS_img (fun z => S i z && act z) grp M n)
      (Nat.le_trans (cntS_le_of _ _ (fun z hz => by
        cases e : S i z
        · rw [e] at hz; exact hz
        · rfl) n) (hfan i))
  · intro v ⟨t, ht, hv⟩ heq
    obtain ⟨z, hz, ha, hgz⟩ := hne t ht
    apply hSep (sub act grp v) ⟨z, hz, by show (act z && v (grp z)) = true; rw [ha, hgz, hv]; rfl⟩
    have e1 : cnt (fun b => h b (md 6 (wsum (w b) (sub act grp v) n))) B = cnt (fun b => h b (md 6 (wsum (W b) v M))) B :=
      cnt_congr _ _ (fun b => by rw [wsum_sub act grp (w b) v M n hgrp]) B
    have e2 : cnt (fun i => g i (sub act grp (fun _ => false))) r = cnt (fun i => g i (fun _ => false)) r :=
      cnt_congr _ _ (fun i => hg i _ _ (fun z _ => Bool.and_false (act z))) r
    have e3 : cnt (fun b => h b (md 6 (wsum (W b) (fun _ => false) M))) B = cnt (fun b => h b (md 6 (wsum (w b) (fun _ => false) n))) B :=
      cnt_congr _ _ (fun b => by rw [wsum_false, wsum_false]) B
    rw [e1, ← e2, ← e3]
    exact heq

end LibAccTB6G

#print axioms LibAccTB6G.memG
#print axioms LibAccTB6G.sub
#print axioms LibAccTB6G.gw
#print axioms LibAccTB6G.beq_comm
#print axioms LibAccTB6G.wsum_false_w
#print axioms LibAccTB6G.wsum_congrW
#print axioms LibAccTB6G.wsum_bump
#print axioms LibAccTB6G.wsum_sub
#print axioms LibAccTB6G.cntS_or_le
#print axioms LibAccTB6G.cntS_beq
#print axioms LibAccTB6G.cntS_le_of
#print axioms LibAccTB6G.cntS_and_le
#print axioms LibAccTB6G.cntS_img
#print axioms LibAccTB6G.tb6G
