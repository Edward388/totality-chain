/-
  lib/acc/AccTB6Z.lean — T46 shared library, P vs NP cell 5' (round 1026, W66mix with the linear Davenport bound).
  **Mixed MOD_6 circuits: B large gates cost a factor 10B+1** (tb6DZ). Small gates of fan-in <= s and B large MOD_6
  gates of arbitrary weights separate the origin from all nonzero inputs on n bits (mod-6 count of gates that are on)
  only if n < (s+1) (2^(s+1) (2s) + 1) (10B+1). Each window of 10B+1 inputs carries a nonempty subset with total
  weight 0 mod 6 for every large gate (sub_zero6, AccDavLin.dav_lin); on the grouped inputs the large gates are
  constant (wsum_six), so Tardos-Barrington applies with no side polynomials (tb6M6, tb6Z). Improves AccTB6D.tb6D
  (factor (2^(s+1)+B)(B+1) there): with s = (1/2) log_2 n, B >= sqrt(n) / O(log^2 n). Lean 4 core only, no axioms.
-/
import lib.acc.AccTB6D
import lib.acc.AccDavLin
namespace LibAccTB6Z
set_option autoImplicit false
open DetChain
open LibMod (ZN znR md)

open LibAccInterp (cntS)
open LibAccTB6 (cnt cnt_congr)
open LibAccTB6M (wsum wsum_false cnt_congrB)
open LibAccTB6G (memG gw sub wsum_sub cntS_img cntS_le_of)
open LibAccTB6D (fin_choice gwM memD actD)
open LibAccFanin1 (blt_t blt_f)

theorem wsum_six (w : Nat → Nat) (x : Nat → Bool) : ∀ n, (∀ z, z < n → md 6 (w z) = 0) → md 6 (wsum w x n) = 0
  | 0, _ => rfl
  | n + 1, h => by
    show md 6 (wsum w x n + cond (x n) (w n) 0) = 0
    rw [LibMod.md_add (by decide : 0 < 6), wsum_six w x n (fun z hz => h z (Nat.lt_succ_of_lt hz))]
    cases x n
    · rfl
    · show md 6 (0 + md 6 (w n)) = 0
      rw [h n (Nat.lt_succ_self n)]; rfl

/-- **Tardos-Barrington with large gates of weight 0 mod 6.** Such gates are constant, so they cost nothing:
    m <= 2^(s+1) (2s). -/
theorem tb6M6 (r m s B : Nat) (hs : 1 ≤ s) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hfan : ∀ i, cntS (S i) ((s + 1) * m) ≤ s)
    (h : Nat → Nat → Bool) (w : Nat → Nat → Nat) (hev : ∀ b z, z < (s + 1) * m → md 6 (w b z) = 0)
    (hSep : ∀ x, (∃ z, z < (s + 1) * m ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w b) x ((s + 1) * m)))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r
          + cnt (fun b => h b (md 6 (wsum (w b) (fun _ => false) ((s + 1) * m)))) B)) :
    m ≤ 2 ^ (s + 1) * (s + s) :=
  LibAccTB6B.tb6B r m s g S hg
    (fun i j hj => Nat.le_trans (LibAccTBFan.blk_le (S i) m j ((s + 1) * m) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m hj)) (hfan i))
    (fun i => Nat.le_trans (LibAccTBFan.touch_le (S i) m (s + 1)) (hfan i))
    0 (fun b j => LibAccALMTop.lin LibAccTBStep.K3 (fun l => LibMod.mk 2 (w b (j * m + l))) m)
    (fun b j => LibAccTopDeg.degLe_mono LibAccTBStep.K3 m _ 1 s (LibAccALMTop.degLe_lin LibAccTBStep.K3 _ m) hs)
    (fun b j => by rw [LibAccALMSol.ev_lin]; exact LibAccTB6M.linEv_false _ m)
    (fun x => cnt (fun b => h b (md 6 (wsum (w b) x ((s + 1) * m)))) B)
    (fun qs _ ε => cnt_congr _ _ (fun b => by
      rw [wsum_six (w b) _ ((s + 1) * m) (fun z hz => hev b z hz), wsum_false]; rfl) B)
    hSep

/-- Grouped form (as AccTB6G.tb6G): groups on which every large gate has total weight 0 mod 6. -/
theorem tb6Z (r n m s B : Nat) (hs : 1 ≤ s) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hfan : ∀ i, cntS (S i) n ≤ s)
    (h : Nat → Nat → Bool) (w : Nat → Nat → Nat)
    (act : Nat → Bool) (grp : Nat → Nat) (hact : ∀ z, n ≤ z → act z = false)
    (hgrp : ∀ z, z < n → act z = true → grp z < (s + 1) * m)
    (hne : ∀ t, t < (s + 1) * m → ∃ z, z < n ∧ act z = true ∧ grp z = t)
    (hev : ∀ b t, t < (s + 1) * m → md 6 (gw act grp (w b) t n) = 0)
    (hSep : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w b) x n))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r + cnt (fun b => h b (md 6 (wsum (w b) (fun _ => false) n))) B)) :
    m ≤ 2 ^ (s + 1) * (s + s) := by
  let M := (s + 1) * m
  let S' : Nat → Nat → Bool := fun i t => LibAccTB6.anyM (fun z => (S i z && act z) && Nat.beq (grp z) t) n
  let W : Nat → Nat → Nat := fun b t => gw act grp (w b) t n
  refine tb6M6 r m s B hs (fun i v => g i (sub act grp v)) S' ?_ ?_ h W hev ?_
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
      have hs' : S' i (grp z) = true := LibAccTB6.anyM_of _ n z hzn (by rw [hz, ha, LibMod.beq_self]; rfl)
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

theorem anyT_t (x : Nat → Bool) : ∀ n, LibAccDavCover.anyT x n = true → ∃ o, o < n ∧ x o = true
  | 0, h => absurd h (fun q => Bool.noConfusion q)
  | n + 1, h => by
    have h' : (LibAccDavCover.anyT x n || x n) = true := h
    cases e : x n
    · rw [e, Bool.or_false] at h'
      obtain ⟨o, ho, hx⟩ := anyT_t x n h'
      exact ⟨o, Nat.lt_succ_of_lt ho, hx⟩
    · exact ⟨n, Nat.lt_succ_self n, e⟩

theorem allZ6_t (v : Nat → Nat) : ∀ B, LibAccChar6.allZ6 v B = true → ∀ b, b < B → md 6 (v b) = 0
  | 0, _, b, hb => absurd hb (Nat.not_lt_zero b)
  | B + 1, h, b, hb => by
    have h' : (LibAccChar6.allZ6 v B && Nat.beq (md 6 (v B)) 0) = true := h
    cases e1 : LibAccChar6.allZ6 v B
    · rw [e1] at h'; exact absurd h' (fun q => Bool.noConfusion q)
    · rw [e1] at h'
      match Nat.lt_or_ge b B with
      | .inl hl => exact allZ6_t v B e1 b hl
      | .inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hb) hg]; exact Nat.eq_of_beq_eq_true h'

theorem sumG_wsum (g : Nat → Nat → Nat) (x : Nat → Bool) (b : Nat) : ∀ n, LibAccDavCover.sumG g x b n = wsum (fun l => g l b) x n
  | 0 => rfl
  | n + 1 => by
    show LibAccDavCover.sumG g x b n + cond (x n) (g n b) 0 = wsum (fun l => g l b) x n + cond (x n) (g n b) 0
    rw [sumG_wsum g x b n]

/-- **Among 10B+1 positions there is a nonempty subset on which B weight functions all have total 0 mod 6**
    (AccDavLin.dav_lin). -/
theorem sub_zero6 (w : Nat → Nat → Nat) (a B : Nat) : ∃ mask : Nat → Bool, (∃ o, o < 10 * B + 1 ∧ mask o = true) ∧
    ∀ b, b < B → md 6 (wsum (fun l => w b (a + l)) mask (10 * B + 1)) = 0 := by
  obtain ⟨x, hx, hz⟩ := LibAccDavLin.dav_lin (10 * B + 1) B (fun i b => w b (a + i)) (Nat.le_refl _)
  exact ⟨x, anyT_t x _ hx, fun b hb =>
    (congrArg (md 6) (sumG_wsum (fun i b => w b (a + i)) x b (10 * B + 1))).symm.trans (allZ6_t _ B hz b hb)⟩

/-- **Mixed MOD_6 circuits: B large gates cost a factor 10B+1 only.** Small gates of fan-in <= s and B large MOD_6
    gates of arbitrary weights separate the origin from all nonzero inputs on n bits only if
    n < (s+1) (2^(s+1) (2s) + 1) (10B+1). -/
theorem tb6DZ (r n s B : Nat) (hs : 1 ≤ s) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hfan : ∀ i, cntS (S i) n ≤ s)
    (h : Nat → Nat → Bool) (w : Nat → Nat → Nat)
    (hSep : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w b) x n))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r + cnt (fun b => h b (md 6 (wsum (w b) (fun _ => false) n))) B)) :
    n < (s + 1) * (2 ^ (s + 1) * (s + s) + 1) * (10 * B + 1) := by
  match Nat.lt_or_ge n ((s + 1) * (2 ^ (s + 1) * (s + s) + 1) * (10 * B + 1)) with
  | .inl hl => exact hl
  | .inr hn =>
  exfalso
  let m := 2 ^ (s + 1) * (s + s) + 1
  let Mt := (s + 1) * m
  let L := 10 * B + 1
  have hL : 0 < L := Nat.succ_pos _
  have hLn : L * Mt ≤ n := by rw [Nat.mul_comm]; exact hn
  have win : ∀ t, t < Mt → L * t + L ≤ n := fun t ht =>
    Nat.le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left L ht) hLn
  let w' : Nat → Nat → Nat := fun b z => cond (Nat.blt b B) (w b z) 0
  obtain ⟨masks, hmask⟩ := fin_choice (fun t mask => (∃ o, o < L ∧ mask o = true) ∧
      ∀ b, b < B → md 6 (wsum (fun l => w' b (L * t + l)) mask L) = 0) (fun _ => false) Mt
    (fun t _ => sub_zero6 w' (L * t) B)
  have hSep' : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w' b) x n))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r + cnt (fun b => h b (md 6 (wsum (w' b) (fun _ => false) n))) B) := by
    intro x hx
    have c1 : ∀ y, cnt (fun b => h b (md 6 (wsum (w' b) y n))) B = cnt (fun b => h b (md 6 (wsum (w b) y n))) B := fun y =>
      cnt_congrB _ _ B (fun b hb => by
        show h b (md 6 (wsum (fun z => cond (Nat.blt b B) (w b z) 0) y n)) = h b (md 6 (wsum (w b) y n))
        rw [blt_t hb]; rfl)
    rw [c1, c1]; exact hSep x hx
  have := tb6Z r n m s B hs g S hg hfan h w' (actD masks L Mt) (LibMod.dv L) ?_ ?_ ?_ ?_ hSep'
  · exact Nat.not_succ_le_self _ this
  · intro z hz
    show (Nat.blt z (Mt * L) && _) = false
    rw [blt_f (Nat.le_trans hn hz)]; rfl
  · intro z _ ha
    have h1 : z < Mt * L := by
      have ha' : (Nat.blt z (Mt * L) && masks (LibMod.dv L z) (md L z)) = true := ha
      cases e : Nat.blt z (Mt * L)
      · rw [e] at ha'; exact absurd ha' (fun q => Bool.noConfusion q)
      · exact Nat.le_of_ble_eq_true e
    match Nat.lt_or_ge (LibMod.dv L z) Mt with
    | .inl hl => exact hl
    | .inr hg2 =>
      exfalso
      have sp := LibMod.spec L z
      have : L * Mt ≤ z := Nat.le_trans (Nat.mul_le_mul_left L hg2) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq sp.symm))
      rw [Nat.mul_comm] at this
      exact Nat.lt_irrefl z (Nat.lt_of_lt_of_le h1 this)
  · intro t ht
    obtain ⟨⟨o, ho, hmo⟩, _⟩ := hmask t ht
    refine ⟨L * t + o, Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho _) (win t ht), ?_⟩
    have hm := memD masks L Mt t hL ht (L * t + o)
    rw [Nat.ble_eq_true_of_le (Nat.le_add_right _ _), blt_t (Nat.add_lt_add_left ho _), LibAccW65Sum.add_sub_l, hmo] at hm
    have hm' : (actD masks L Mt (L * t + o) && Nat.beq (LibMod.dv L (L * t + o)) t) = true := hm
    cases e1 : actD masks L Mt (L * t + o)
    · rw [e1] at hm'; exact absurd hm' (fun q => Bool.noConfusion q)
    · rw [e1] at hm'
      exact ⟨rfl, Nat.eq_of_beq_eq_true hm'⟩
  · intro b t ht
    match Nat.lt_or_ge b B with
    | .inr hbB =>
      have z0 : ∀ k, gw (actD masks L Mt) (LibMod.dv L) (w' b) t k = 0 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          show gw (actD masks L Mt) (LibMod.dv L) (w' b) t k + cond (memG (actD masks L Mt) (LibMod.dv L) k t) (cond (Nat.blt b B) (w b k) 0) 0 = 0
          rw [ih, blt_f hbB]; cases memG (actD masks L Mt) (LibMod.dv L) k t <;> rfl
      rw [z0]; rfl
    | .inl hbB =>
      rw [gwM (actD masks L Mt) (LibMod.dv L) (w' b) t (L * t) (L * t + L) (masks t)
        (memD masks L Mt t hL ht) n (Nat.le_add_right _ _) (win t ht), LibAccW65Sum.add_sub_l]
      exact (hmask t ht).2 b hbB

end LibAccTB6Z

#print axioms LibAccTB6Z.wsum_six
#print axioms LibAccTB6Z.tb6M6
#print axioms LibAccTB6Z.tb6Z
#print axioms LibAccTB6Z.anyT_t
#print axioms LibAccTB6Z.allZ6_t
#print axioms LibAccTB6Z.sumG_wsum
#print axioms LibAccTB6Z.sub_zero6
#print axioms LibAccTB6Z.tb6DZ
