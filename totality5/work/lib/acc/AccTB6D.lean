/-
  lib/acc/AccTB6D.lean — T46 shared library, P vs NP cell 5' (round 1021, W66mix with polynomial dependence on B).
  **Mixed MOD_6 circuits: the 2^B loss replaced by B+1** (tb6D). Small gates of fan-in <= s and B large MOD_6 gates
  of arbitrary weights separate the origin from all nonzero inputs on n bits (mod-6 count of gates that are on) only
  if n < (s+1) ((2^(s+1) + B) (2s) + 1) (B+1). So with small fan-in s <= (1 - eps) log_2 n the number of large gates is
  at least n^(eps/2) up to logarithmic factors. Each window of B+1 inputs carries a nonempty subset with even total
  weight for every large gate (sub_even, linear dependence over F_2 via AccDepModP.dep_modp); the windows' subsets are
  collected by finite choice (fin_choice), grouped (actD, memD, gwM), and AccTB6G.tb6G applies.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTB6W
import lib.acc.AccDepModP
import lib.F2Data
namespace LibAccTB6D
set_option autoImplicit false
open LibMod (md)

open LibAccTB6M (wsum)

theorem natS_app (f : Nat → Nat) : ∀ l1 l2 : List Nat, LibAccDepModP.natS f (l1 ++ l2) = LibAccDepModP.natS f l1 + LibAccDepModP.natS f l2
  | [], l2 => by show LibAccDepModP.natS f l2 = 0 + LibAccDepModP.natS f l2; rw [Nat.zero_add]
  | a :: l1, l2 => by
    show f a + LibAccDepModP.natS f (l1 ++ l2) = f a + LibAccDepModP.natS f l1 + LibAccDepModP.natS f l2
    rw [natS_app f l1 l2, Nat.add_assoc]

theorem natS_wsum (c A : Nat → Nat) (hc : ∀ i, c i < 2) : ∀ n,
    LibAccDepModP.natS (fun i => c i * A i) (LibSum.rng n) = wsum A (fun i => Nat.beq (c i) 1) n
  | 0 => rfl
  | n + 1 => by
    show LibAccDepModP.natS (fun i => c i * A i) (LibSum.rng n ++ [n]) = wsum A (fun i => Nat.beq (c i) 1) n + cond (Nat.beq (c n) 1) (A n) 0
    rw [natS_app, natS_wsum c A hc n]
    show _ + (c n * A n + 0) = _
    have h := hc n
    match c n, h with
    | 0, _ => show _ + (0 * A n + 0) = _ + 0; rw [Nat.zero_mul]
    | 1, _ => show _ + (1 * A n + 0) = _ + A n; rw [Nat.one_mul]; rfl
    | k + 2, h => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero k)

/-- **Among B+1 positions there is a nonempty subset on which B weight functions all have even total**
    (linear dependence over F_2, AccDepModP.dep_modp). -/
theorem sub_even (w : Nat → Nat → Nat) (a B : Nat) : ∃ mask : Nat → Bool, (∃ o, o < B + 1 ∧ mask o = true) ∧
    ∀ b, b < B → md 2 (wsum (fun l => w b (a + l)) mask (B + 1)) = 0 := by
  obtain ⟨c, hc, ⟨i0, hi0, hc0⟩, hz⟩ := LibAccDepModP.dep_modp 1 (Nat.le_refl 1) LibF2Data.prime1_one B (fun i j => w j (a + i))
  refine ⟨fun i => Nat.beq (c i) 1, ⟨i0, hi0, ?_⟩, fun b hb => ?_⟩
  · show Nat.beq (c i0) 1 = true
    have h := hc i0
    match c i0, h, hc0 with
    | 0, _, h0 => exact absurd rfl h0
    | 1, _, _ => rfl
    | k + 2, h, _ => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero k)
  · have := hz b hb
    rw [natS_wsum c (fun i => w b (a + i)) hc] at this
    exact this

/-- Finite choice: a witness for each t < M gives one function. -/
theorem fin_choice {α : Type} (P : Nat → α → Prop) (d : α) : ∀ M, (∀ t, t < M → ∃ a, P t a) → ∃ f : Nat → α, ∀ t, t < M → P t (f t)
  | 0, _ => ⟨fun _ => d, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | M + 1, h => by
    obtain ⟨f, hf⟩ := fin_choice P d M (fun t ht => h t (Nat.lt_succ_of_lt ht))
    obtain ⟨a, ha⟩ := h M (Nat.lt_succ_self M)
    refine ⟨fun t => cond (Nat.beq t M) a (f t), fun t ht => ?_⟩
    show P t (cond (Nat.beq t M) a (f t))
    cases e : Nat.beq t M
    · exact hf t (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ht) (fun q => by rw [q, LibMod.beq_self] at e; exact Bool.noConfusion e))
    · show P t a; rw [Nat.eq_of_beq_eq_true e]; exact ha

open LibAccInterp (cntS)
open LibAccTB6 (cnt)
open LibAccTB6G (memG gw tb6G wsum_congrW)
open LibAccFanin1 (blt_t blt_f)
open LibAccTB6W (le_cancel_l lt_cancel_l)

theorem gwM_lo (act : Nat → Bool) (grp : Nat → Nat) (w : Nat → Nat) (t a c : Nat) (mk : Nat → Bool)
    (hm : ∀ z, memG act grp z t = (Nat.ble a z && Nat.blt z c && mk (z - a))) : ∀ n, n ≤ a → gw act grp w t n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show gw act grp w t n + cond (memG act grp n t) (w n) 0 = 0
    have hb : Nat.ble a n = false := by
      cases e : Nat.ble a n
      · rfl
      · exact absurd (Nat.le_trans h (Nat.le_of_ble_eq_true e)) (Nat.not_succ_le_self n)
    rw [gwM_lo act grp w t a c mk hm n (Nat.le_of_succ_le h), hm n, hb]; rfl

theorem gwM_mid (act : Nat → Bool) (grp : Nat → Nat) (w : Nat → Nat) (t a c : Nat) (mk : Nat → Bool)
    (hm : ∀ z, memG act grp z t = (Nat.ble a z && Nat.blt z c && mk (z - a))) :
    ∀ d, a + d ≤ c → gw act grp w t (a + d) = wsum (fun l => w (a + l)) mk d
  | 0, _ => gwM_lo act grp w t a c mk hm a (Nat.le_refl a)
  | d + 1, h => by
    show gw act grp w t (a + d) + cond (memG act grp (a + d) t) (w (a + d)) 0
      = wsum (fun l => w (a + l)) mk d + cond (mk d) (w (a + d)) 0
    rw [gwM_mid act grp w t a c mk hm d (Nat.le_of_succ_le h), hm, Nat.ble_eq_true_of_le (Nat.le_add_right a d),
      blt_t (show a + d < c from h), LibAccW65Sum.add_sub_l]; rfl

theorem gwM_hi (act : Nat → Bool) (grp : Nat → Nat) (w : Nat → Nat) (t a c : Nat) (mk : Nat → Bool)
    (hm : ∀ z, memG act grp z t = (Nat.ble a z && Nat.blt z c && mk (z - a))) : ∀ e, gw act grp w t (c + e) = gw act grp w t c
  | 0 => rfl
  | e + 1 => by
    show gw act grp w t (c + e) + cond (memG act grp (c + e) t) (w (c + e)) 0 = gw act grp w t c
    rw [gwM_hi act grp w t a c mk hm e, hm, blt_f (Nat.le_add_right c e), Bool.and_false, Bool.false_and]; rfl

theorem gwM (act : Nat → Bool) (grp : Nat → Nat) (w : Nat → Nat) (t a c : Nat) (mk : Nat → Bool)
    (hm : ∀ z, memG act grp z t = (Nat.ble a z && Nat.blt z c && mk (z - a))) (n : Nat) (hac : a ≤ c) (hcn : c ≤ n) :
    gw act grp w t n = wsum (fun l => w (a + l)) mk (c - a) := by
  obtain ⟨e, he⟩ := Nat.le.dest hcn
  obtain ⟨d, hd⟩ := Nat.le.dest hac
  rw [← he, gwM_hi act grp w t a c mk hm e, ← hd, LibAccW65Sum.add_sub_l]
  exact gwM_mid act grp w t a c mk hm d (Nat.le_of_eq hd)

def actD (masks : Nat → Nat → Bool) (L Mt : Nat) (z : Nat) : Bool :=
  Nat.blt z (Mt * L) && masks (LibMod.dv L z) (md L z)

theorem memD (masks : Nat → Nat → Bool) (L Mt t : Nat) (hL : 0 < L) (ht : t < Mt) (z : Nat) :
    memG (actD masks L Mt) (LibMod.dv L) z t
      = (Nat.ble (L * t) z && Nat.blt z (L * t + L) && masks t (z - L * t)) := by
  have sp := LibMod.spec L z
  have hmd := LibMod.md_lt hL z
  show ((Nat.blt z (Mt * L) && masks (LibMod.dv L z) (md L z)) && Nat.beq (LibMod.dv L z) t) = _
  cases eq : Nat.beq (LibMod.dv L z) t
  · rw [Bool.and_false]
    have hne : LibMod.dv L z ≠ t := fun q => by rw [q, LibMod.beq_self] at eq; exact Bool.noConfusion eq
    cases e1 : Nat.ble (L * t) z
    · rfl
    · cases e2 : Nat.blt z (L * t + L)
      · rfl
      · exfalso
        have l1 := Nat.le_of_ble_eq_true e1
        have l2 := Nat.le_of_ble_eq_true e2
        have off : z = L * t + (z - L * t) := (LibAccTBLadder.sub_add_of _ _ l1).symm
        have offl : z - L * t < L := by
          have h3 : z < L * t + L := l2
          rw [off] at h3; exact lt_cancel_l _ _ _ h3
        exact hne (LibMod.md_unique offl off).2
  · rw [Bool.and_true]
    have hd : LibMod.dv L z = t := Nat.eq_of_beq_eq_true eq
    rw [hd]
    have hz : z = L * t + md L z := by rw [← hd]; exact sp
    have hlt : z < Mt * L := by
      rw [hz]
      refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmd _) ?_
      rw [← Nat.mul_succ, Nat.mul_comm Mt]
      exact Nat.mul_le_mul_left _ ht
    rw [blt_t hlt]
    generalize md L z = o at hz hmd
    subst hz
    rw [Nat.ble_eq_true_of_le (Nat.le_add_right _ _), blt_t (Nat.add_lt_add_left hmd _), LibAccW65Sum.add_sub_l]; rfl

/-- **Mixed MOD_6 circuits, polynomial bound in B.** Small gates of fan-in <= s and B large MOD_6 gates of arbitrary
    weights: if the mod-6 count of gates that are on separates the origin from every nonzero input among the first n,
    then n < (s+1) ((2^(s+1) + B) (2s) + 1) (B+1). -/
theorem tb6D (r n s B : Nat) (hs : 1 ≤ s) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hfan : ∀ i, cntS (S i) n ≤ s)
    (h : Nat → Nat → Bool) (w : Nat → Nat → Nat)
    (hSep : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w b) x n))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r + cnt (fun b => h b (md 6 (wsum (w b) (fun _ => false) n))) B)) :
    n < (s + 1) * ((2 ^ (s + 1) + B) * (s + s) + 1) * (B + 1) := by
  match Nat.lt_or_ge n ((s + 1) * ((2 ^ (s + 1) + B) * (s + s) + 1) * (B + 1)) with
  | .inl hl => exact hl
  | .inr hn =>
  exfalso
  let m := (2 ^ (s + 1) + B) * (s + s) + 1
  let Mt := (s + 1) * m
  let L := B + 1
  have hL : 0 < L := Nat.succ_pos B
  have hLn : L * Mt ≤ n := by rw [Nat.mul_comm]; exact hn
  have win : ∀ t, t < Mt → L * t + L ≤ n := fun t ht =>
    Nat.le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left L ht) hLn
  let w' : Nat → Nat → Nat := fun b z => cond (Nat.blt b B) (w b z) 0
  obtain ⟨masks, hmask⟩ := fin_choice (fun t mask => (∃ o, o < L ∧ mask o = true) ∧
      ∀ b, b < B → md 2 (wsum (fun l => w' b (L * t + l)) mask L) = 0) (fun _ => false) Mt
    (fun t _ => sub_even w' (L * t) B)
  have hSep' : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w' b) x n))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r + cnt (fun b => h b (md 6 (wsum (w' b) (fun _ => false) n))) B) := by
    intro x hx
    have c1 : ∀ y, cnt (fun b => h b (md 6 (wsum (w' b) y n))) B = cnt (fun b => h b (md 6 (wsum (w b) y n))) B := fun y =>
      LibAccTB6M.cnt_congrB _ _ B (fun b hb => by
        show h b (md 6 (wsum (fun z => cond (Nat.blt b B) (w b z) 0) y n)) = h b (md 6 (wsum (w b) y n))
        rw [blt_t hb]; rfl)
    rw [c1, c1]; exact hSep x hx
  have := tb6G r n m s B hs g S hg hfan h w' (actD masks L Mt) (LibMod.dv L) ?_ ?_ ?_ ?_ hSep'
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

end LibAccTB6D

#print axioms LibAccTB6D.natS_app
#print axioms LibAccTB6D.natS_wsum
#print axioms LibAccTB6D.sub_even
#print axioms LibAccTB6D.fin_choice
#print axioms LibAccTB6D.gwM_lo
#print axioms LibAccTB6D.gwM_mid
#print axioms LibAccTB6D.gwM_hi
#print axioms LibAccTB6D.gwM
#print axioms LibAccTB6D.actD
#print axioms LibAccTB6D.memD
#print axioms LibAccTB6D.tb6D
