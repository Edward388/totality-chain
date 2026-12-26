/-
  lib/acc/AccTB6W.lean — T46 shared library, P vs NP cell 5' (round 1018, W66mix closed in the Tardos-Barrington form).
  **Mixed depth-2 MOD_6 circuits: small gates plus large MOD_6 gates of arbitrary weight** (tb6W, tb6W_n). Small gates
  of fan-in <= s (any functions) and B large MOD_6 gates (any weights w b z, any output functions h b): if the number
  of gates that are on, mod 6, separates the origin from every nonzero input among the first n, then
  n < (s+1) ((2^(s+1) + B) (2s) + 1) 2^B; so B + s >= log_2 n - O(log log n). Proof: window t of 2^B positions
  contributes the even interval of AccEvenIv.iv_even as group t (actW, memW, gw_iv), and AccTB6G.tb6G applies.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEvenIv
namespace LibAccTB6W
set_option autoImplicit false
open LibMod (md)

open LibAccInterp (cntS)
open LibAccTB6 (cnt)
open LibAccTB6M (wsum)
open LibAccTB6G (memG gw tb6G wsum_congrW)
open LibAccEvenIv (ivI ivJ iv_even)
open LibAccFanin1 (blt_t blt_f)

theorem le_cancel_l : ∀ k a b : Nat, k + a ≤ k + b → a ≤ b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, a, b, h => le_cancel_l k a b (Nat.le_of_succ_le_succ (by rw [Nat.succ_add, Nat.succ_add] at h; exact h))

theorem lt_cancel_l (k a b : Nat) (h : k + a < k + b) : a < b := le_cancel_l k (a + 1) b h

theorem gw_lo (act : Nat → Bool) (grp : Nat → Nat) (w : Nat → Nat) (t a c : Nat)
    (hm : ∀ z, memG act grp z t = (Nat.ble a z && Nat.blt z c)) : ∀ n, n ≤ a → gw act grp w t n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show gw act grp w t n + cond (memG act grp n t) (w n) 0 = 0
    rw [gw_lo act grp w t a c hm n (Nat.le_of_succ_le h), hm n, Nat.ble_eq_false_of_lt' h]; rfl
where
  Nat.ble_eq_false_of_lt' {n : Nat} (h : n + 1 ≤ a) : Nat.ble a n = false := by
    cases e : Nat.ble a n
    · rfl
    · exact absurd (Nat.le_trans h (Nat.le_of_ble_eq_true e)) (Nat.not_succ_le_self n)

theorem gw_mid (act : Nat → Bool) (grp : Nat → Nat) (w : Nat → Nat) (t a c : Nat)
    (hm : ∀ z, memG act grp z t = (Nat.ble a z && Nat.blt z c)) : ∀ d, a + d ≤ c → gw act grp w t (a + d) = wsum (fun l => w (a + l)) (fun _ => true) d
  | 0, _ => gw_lo act grp w t a c hm a (Nat.le_refl a)
  | d + 1, h => by
    show gw act grp w t (a + d) + cond (memG act grp (a + d) t) (w (a + d)) 0
      = wsum (fun l => w (a + l)) (fun _ => true) d + cond true (w (a + d)) 0
    rw [gw_mid act grp w t a c hm d (Nat.le_of_succ_le h), hm, Nat.ble_eq_true_of_le (Nat.le_add_right a d), blt_t (show a + d < c from h)]; rfl

theorem gw_hi (act : Nat → Bool) (grp : Nat → Nat) (w : Nat → Nat) (t a c : Nat)
    (hm : ∀ z, memG act grp z t = (Nat.ble a z && Nat.blt z c)) : ∀ e, gw act grp w t (c + e) = gw act grp w t c
  | 0 => rfl
  | e + 1 => by
    show gw act grp w t (c + e) + cond (memG act grp (c + e) t) (w (c + e)) 0 = gw act grp w t c
    rw [gw_hi act grp w t a c hm e, hm, blt_f (Nat.le_add_right c e), Bool.and_false]; rfl

theorem gw_iv (act : Nat → Bool) (grp : Nat → Nat) (w : Nat → Nat) (t a c : Nat)
    (hm : ∀ z, memG act grp z t = (Nat.ble a z && Nat.blt z c)) (n : Nat) (hac : a ≤ c) (hcn : c ≤ n) :
    gw act grp w t n = wsum (fun l => w (a + l)) (fun _ => true) (c - a) := by
  obtain ⟨e, he⟩ := Nat.le.dest hcn
  obtain ⟨d, hd⟩ := Nat.le.dest hac
  rw [← he, gw_hi act grp w t a c hm e, ← hd, LibAccW65Sum.add_sub_l]
  exact gw_mid act grp w t a c hm d (Nat.le_of_eq hd)

/-- Grouping: window t is positions L t ... L t + L - 1 (L = 2^B); its group is the even interval of iv_even. -/
def actW (w : Nat → Nat → Nat) (B Mt : Nat) (z : Nat) : Bool :=
  Nat.blt z (Mt * 2 ^ B) && Nat.ble (ivI w (2 ^ B * LibMod.dv (2 ^ B) z) B) (md (2 ^ B) z)
    && Nat.blt (md (2 ^ B) z) (ivJ w (2 ^ B * LibMod.dv (2 ^ B) z) B)

theorem pos2 (B : Nat) : 0 < 2 ^ B := LibAccInterpD.pow_pos2 B

theorem memW (w : Nat → Nat → Nat) (B Mt t : Nat) (ht : t < Mt) (z : Nat) :
    memG (actW w B Mt) (LibMod.dv (2 ^ B)) z t
      = (Nat.ble (2 ^ B * t + ivI w (2 ^ B * t) B) z && Nat.blt z (2 ^ B * t + ivJ w (2 ^ B * t) B)) := by
  have sp := LibMod.spec (2 ^ B) z
  have hmd := LibMod.md_lt (pos2 B) z
  obtain ⟨hIJ, hJL, _⟩ := iv_even w (2 ^ B * t) B
  show ((Nat.blt z (Mt * 2 ^ B) && Nat.ble (ivI w (2 ^ B * LibMod.dv (2 ^ B) z) B) (md (2 ^ B) z)
    && Nat.blt (md (2 ^ B) z) (ivJ w (2 ^ B * LibMod.dv (2 ^ B) z) B)) && Nat.beq (LibMod.dv (2 ^ B) z) t) = _
  cases eq : Nat.beq (LibMod.dv (2 ^ B) z) t
  · rw [Bool.and_false]
    have hne : LibMod.dv (2 ^ B) z ≠ t := fun q => by rw [q, LibMod.beq_self] at eq; exact Bool.noConfusion eq
    cases e1 : Nat.ble (2 ^ B * t + ivI w (2 ^ B * t) B) z
    · rfl
    · cases e2 : Nat.blt z (2 ^ B * t + ivJ w (2 ^ B * t) B)
      · rfl
      · exfalso
        have l1 := Nat.le_of_ble_eq_true e1
        have l2 := Nat.le_of_ble_eq_true e2
        have off : z = 2 ^ B * t + (z - 2 ^ B * t) := (LibAccTBLadder.sub_add_of _ _ (Nat.le_trans (Nat.le_add_right _ _) l1)).symm
        have offl : z - 2 ^ B * t < 2 ^ B := by
          have h3 : z < 2 ^ B * t + 2 ^ B := Nat.lt_of_lt_of_le l2 (Nat.add_le_add_left hJL _)
          rw [off] at h3; exact lt_cancel_l _ _ _ h3
        exact hne (LibMod.md_unique offl off).2
  · rw [Bool.and_true]
    have hd : LibMod.dv (2 ^ B) z = t := Nat.eq_of_beq_eq_true eq
    rw [hd]
    have hz : z = 2 ^ B * t + md (2 ^ B) z := by rw [← hd]; exact sp
    have hlt : z < Mt * 2 ^ B := by
      rw [hz]
      have : 2 ^ B * t + md (2 ^ B) z < 2 ^ B * t + 2 ^ B := Nat.add_lt_add_left hmd _
      refine Nat.lt_of_lt_of_le this ?_
      rw [Nat.mul_comm Mt]
      exact Nat.mul_le_mul_left _ ht
    rw [blt_t hlt]
    show (Nat.ble (ivI w (2 ^ B * t) B) (md (2 ^ B) z) && Nat.blt (md (2 ^ B) z) (ivJ w (2 ^ B * t) B))
      = (Nat.ble (2 ^ B * t + ivI w (2 ^ B * t) B) z && Nat.blt z (2 ^ B * t + ivJ w (2 ^ B * t) B))
    generalize ivI w (2 ^ B * t) B = I at *
    generalize ivJ w (2 ^ B * t) B = J at *
    generalize md (2 ^ B) z = o at hz
    subst hz
    have e1 : Nat.ble I o = Nat.ble (2 ^ B * t + I) (2 ^ B * t + o) := by
      cases e : Nat.ble I o
      · cases e' : Nat.ble (2 ^ B * t + I) (2 ^ B * t + o)
        · rfl
        · rw [Nat.ble_eq_true_of_le (le_cancel_l _ _ _ (Nat.le_of_ble_eq_true e'))] at e; exact e.symm
      · rw [Nat.ble_eq_true_of_le (Nat.add_le_add_left (Nat.le_of_ble_eq_true e) _)]
    have e2 : Nat.blt o J = Nat.blt (2 ^ B * t + o) (2 ^ B * t + J) := e1' o J
    rw [e1, e2]
where
  e1' (o J : Nat) : Nat.blt o J = Nat.blt (2 ^ B * t + o) (2 ^ B * t + J) := by
    cases e : Nat.blt o J
    · cases e' : Nat.blt (2 ^ B * t + o) (2 ^ B * t + J)
      · rfl
      · rw [blt_t (lt_cancel_l _ _ _ (Nat.le_of_ble_eq_true e'))] at e; exact e.symm
    · rw [blt_t (Nat.add_lt_add_left (Nat.le_of_ble_eq_true e) _)]
/-- **Mixed MOD_6 circuits (all weights).** Small gates of fan-in <= s and B large MOD_6 gates with arbitrary
    weights w b z and output functions h b. If the mod-6 count of the gates that are on separates the origin from
    every nonzero input among the first n, then every m with (s+1) m 2^B <= n has m <= (2^(s+1) + B) (2s). -/
theorem tb6W (r n m s B : Nat) (hs : 1 ≤ s) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hfan : ∀ i, cntS (S i) n ≤ s)
    (h : Nat → Nat → Bool) (w : Nat → Nat → Nat) (hn : (s + 1) * m * 2 ^ B ≤ n)
    (hSep : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w b) x n))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r + cnt (fun b => h b (md 6 (wsum (w b) (fun _ => false) n))) B)) :
    m ≤ (2 ^ (s + 1) + B) * (s + s) := by
  let Mt := (s + 1) * m
  let L := 2 ^ B
  let w' : Nat → Nat → Nat := fun b z => cond (Nat.blt b B) (w b z) 0
  have hLn : L * Mt ≤ n := by rw [Nat.mul_comm]; exact hn
  have win : ∀ t, t < Mt → L * t + L ≤ n := fun t ht =>
    Nat.le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left L ht) hLn
  have hSep' : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w' b) x n))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r + cnt (fun b => h b (md 6 (wsum (w' b) (fun _ => false) n))) B) := by
    intro x hx
    have c1 : ∀ y, cnt (fun b => h b (md 6 (wsum (w' b) y n))) B = cnt (fun b => h b (md 6 (wsum (w b) y n))) B := fun y =>
      LibAccTB6M.cnt_congrB _ _ B (fun b hb => by
        show h b (md 6 (wsum (fun z => cond (Nat.blt b B) (w b z) 0) y n)) = h b (md 6 (wsum (w b) y n))
        rw [blt_t hb]; rfl)
    rw [c1, c1]; exact hSep x hx
  refine tb6G r n m s B hs g S hg hfan h w' (actW w' B Mt) (LibMod.dv L) ?_ ?_ ?_ ?_ hSep'
  · intro z hz
    show (Nat.blt z (Mt * L) && _ && _) = false
    rw [blt_f (Nat.le_trans hn hz)]; rfl
  · intro z _ ha
    have h1 : z < Mt * L := by
      have ha' : (Nat.blt z (Mt * L) && Nat.ble (ivI w' (L * LibMod.dv L z) B) (md L z)
          && Nat.blt (md L z) (ivJ w' (L * LibMod.dv L z) B)) = true := ha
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
    obtain ⟨hIJ, hJL, _⟩ := iv_even w' (L * t) B
    refine ⟨L * t + ivI w' (L * t) B, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hIJ hJL) _) (win t ht), ?_⟩
    have hm := memW w' B Mt t ht (L * t + ivI w' (L * t) B)
    rw [Nat.ble_eq_true_of_le (Nat.le_refl _), blt_t (Nat.add_lt_add_left hIJ _)] at hm
    have hm' : (actW w' B Mt (L * t + ivI w' (L * t) B) && Nat.beq (LibMod.dv L (L * t + ivI w' (L * t) B)) t) = true := hm
    cases e1 : actW w' B Mt (L * t + ivI w' (L * t) B)
    · rw [e1] at hm'; exact absurd hm' (fun q => Bool.noConfusion q)
    · rw [e1] at hm'
      exact ⟨rfl, Nat.eq_of_beq_eq_true hm'⟩
  · intro b t ht
    match Nat.lt_or_ge b B with
    | .inr hbB =>
      have z0 : ∀ k, gw (actW w' B Mt) (LibMod.dv L) (w' b) t k = 0 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          show gw (actW w' B Mt) (LibMod.dv L) (w' b) t k + cond (memG (actW w' B Mt) (LibMod.dv L) k t) (cond (Nat.blt b B) (w b k) 0) 0 = 0
          rw [ih, blt_f hbB]; cases memG (actW w' B Mt) (LibMod.dv L) k t <;> rfl
      rw [z0]; rfl
    | .inl hbB =>
    obtain ⟨hIJ, hJL, hev⟩ := iv_even w' (L * t) B
    rw [gw_iv (actW w' B Mt) (LibMod.dv L) (w' b) t (L * t + ivI w' (L * t) B) (L * t + ivJ w' (L * t) B)
      (memW w' B Mt t ht) n (Nat.add_le_add_left (Nat.le_of_lt hIJ) _)
      (Nat.le_trans (Nat.add_le_add_left hJL _) (win t ht))]
    obtain ⟨d, hd⟩ := Nat.le.dest (Nat.le_of_lt hIJ)
    have e : L * t + ivJ w' (L * t) B - (L * t + ivI w' (L * t) B) = ivJ w' (L * t) B - ivI w' (L * t) B := by
      rw [← hd, ← Nat.add_assoc, LibAccW65Sum.add_sub_l, LibAccW65Sum.add_sub_l]
    rw [e]
    have h2 := hev b hbB
    rw [wsum_congrW (fun l => w' b (L * t + ivI w' (L * t) B + l)) (fun l => w' b (L * t + (ivI w' (L * t) B + l))) _ _
      (fun l _ => by rw [Nat.add_assoc])]
    exact h2

/-- The same as a bound on n: B + s must grow like log n. -/
theorem tb6W_n (r n s B : Nat) (hs : 1 ≤ s) (g : Nat → (Nat → Bool) → Bool) (S : Nat → Nat → Bool)
    (hg : ∀ i x y, (∀ z, S i z = true → x z = y z) → g i x = g i y)
    (hfan : ∀ i, cntS (S i) n ≤ s)
    (h : Nat → Nat → Bool) (w : Nat → Nat → Nat)
    (hSep : ∀ x, (∃ z, z < n ∧ x z = true) →
      md 6 (cnt (fun i => g i x) r + cnt (fun b => h b (md 6 (wsum (w b) x n))) B)
        ≠ md 6 (cnt (fun i => g i (fun _ => false)) r + cnt (fun b => h b (md 6 (wsum (w b) (fun _ => false) n))) B)) :
    n < (s + 1) * ((2 ^ (s + 1) + B) * (s + s) + 1) * 2 ^ B := by
  match Nat.lt_or_ge n ((s + 1) * ((2 ^ (s + 1) + B) * (s + s) + 1) * 2 ^ B) with
  | .inl hl => exact hl
  | .inr hg2 => exact absurd (tb6W r n _ s B hs g S hg hfan h w hg2 hSep) (Nat.not_succ_le_self _)

end LibAccTB6W

#print axioms LibAccTB6W.le_cancel_l
#print axioms LibAccTB6W.lt_cancel_l
#print axioms LibAccTB6W.gw_lo
#print axioms LibAccTB6W.gw_mid
#print axioms LibAccTB6W.gw_hi
#print axioms LibAccTB6W.gw_iv
#print axioms LibAccTB6W.actW
#print axioms LibAccTB6W.pos2
#print axioms LibAccTB6W.memW
#print axioms LibAccTB6W.tb6W
#print axioms LibAccTB6W.tb6W_n
