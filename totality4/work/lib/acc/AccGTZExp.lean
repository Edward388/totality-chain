/-
  lib/acc/AccGTZExp.lean — T46 shared library, P vs NP cell 5' (round 1677, route (o1) step 2): the deterministic
  Grolmusz–Tardos bound for terms that read, for each of their t linear forms, both the residue modulo m and the zero
  test [form = 0]. Such a term is any function of t ACC gates h(s) = g(s mod m, [s = 0]) on the inputs, so a mod-p
  sum of S of them covers Sigma_p of AND (any fan-in t) of ACC gates of modulus m. With (2m)^t m < B the masks are
  chosen greedily (zchoose, from AccGTZKill.zmask), a killed term ignores its block (term_indepZ: residues by
  clust_indep, zero tests by nor_indep), and (D - 1)^L S >= D^L for symmetric targets (zsym_exp) and MOD_r (zmodr_exp).
    and_split, zlist, sumGZ, GZ, killZ, zt_eq, zlist_eq, term_indepZ, zchoose, sumF_GZ, zsym_exp, zmodr_exp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTZKill
import lib.acc.AccGTSym

namespace LibAccGTZExp
open LibMod LibAccPSimple LibAccPSimSym LibAccNotPSimple LibAccGTClust LibAccGTForms LibAccGTAvg LibAccGTMask
open LibAccGTSigma LibAccGTGlue LibAccGTMix LibAccGTIter LibAccGTExp LibAccGTSym
open LibAccGTNorKill (killN NT nor_indep)
open LibAccGTZKill (zmask)
open LibList (rangeL len_rangeL)

theorem and_split (b c : Bool) (h : (b && c) = true) : b = true ∧ c = true := by
  cases b <;> cases c
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact ⟨rfl, rfl⟩

/-- the zero tests of the t forms of term i. -/
def zlist (a : Nat → Nat → Nat) (N t i : Nat) (x : Nat → Bool) : Nat → List Bool
  | 0 => []
  | jj + 1 => Nat.beq (linF (a (i * t + jj)) x N) 0 :: zlist a N t i x jj

/-- Σ_{i<S} g_i (residues, zero tests). -/
def sumGZ (g : Nat → List Nat → List Bool → Int) (a : Nat → Nat → Nat) (m N t : Nat) (x : Nat → Bool) : Nat → Int
  | 0 => 0
  | S + 1 => sumGZ g a m N t x S + g S (resL a m N t S x t) (zlist a N t S x t)

/-- the restricted term. -/
def GZ (g : Nat → List Nat → List Bool → Int) (a : Nat → Nat → Nat) (m B L t : Nat) (ch : Nat → List Bool) (i : Nat)
    (y : List Bool) : Int :=
  g i (resL a m (B * L) t i (xx B L ch y) t) (zlist a (B * L) t i (xx B L ch y) t)

/-- the joint kill test. -/
def killZ (m t B : Nat) (a : Nat → Nat → Nat) (r : Nat) (w : List Bool) (i : Nat) : Bool :=
  killB m t B a r w i && allQ (fun q => killN B (a (i * t + q)) r w) t

theorem zt_eq (B L : Nat) (hB : 0 < B) (ch : Nat → List Bool) (wN : Nat → Nat) (r : Nat) (hr : r < L)
    (hk : killN B wN r (ch r) = true) (y : List Bool) :
    Nat.beq (linF wN (xx B L ch (flipAt r y)) (B * L)) 0 = Nat.beq (linF wN (xx B L ch y) (B * L)) 0 := by
  have h := nor_indep B L hB ch wN 1 r hr hk y
  revert h
  unfold NT
  cases Nat.beq (linF wN (xx B L ch (flipAt r y)) (B * L)) 0 <;> cases Nat.beq (linF wN (xx B L ch y) (B * L)) 0
  · intro _; rfl
  · intro h; exact absurd h (by decide)
  · intro h; exact absurd h (by decide)
  · intro _; rfl

theorem zlist_eq (a : Nat → Nat → Nat) (N t i : Nat) (x x' : Nat → Bool) : ∀ jj,
    (∀ q, q < jj → Nat.beq (linF (a (i * t + q)) x N) 0 = Nat.beq (linF (a (i * t + q)) x' N) 0) →
    zlist a N t i x jj = zlist a N t i x' jj
  | 0, _ => rfl
  | jj + 1, h => by
    show Nat.beq (linF (a (i * t + jj)) x N) 0 :: zlist a N t i x jj =
      Nat.beq (linF (a (i * t + jj)) x' N) 0 :: zlist a N t i x' jj
    rw [h jj (Nat.lt_succ_self jj), zlist_eq a N t i x x' jj (fun q hq => h q (Nat.lt_succ_of_lt hq))]

/-- **a jointly killed term ignores coordinate r.** -/
theorem term_indepZ (g : Nat → List Nat → List Bool → Int) (a : Nat → Nat → Nat) (m B L t : Nat) (hm : 0 < m)
    (hB : 0 < B) (ch : Nat → List Bool) (i r : Nat) (hr : r < L) (hk : killZ m t B a r (ch r) i = true) :
    Indep r (GZ g a m B L t ch i) := by
  obtain ⟨hk1, hk2⟩ := and_split _ _ hk
  intro y
  show g i (resL a m (B * L) t i (xx B L ch (flipAt r y)) t) (zlist a (B * L) t i (xx B L ch (flipAt r y)) t) =
    g i (resL a m (B * L) t i (xx B L ch y) t) (zlist a (B * L) t i (xx B L ch y) t)
  rw [resL_eq a m (B * L) t i (xx B L ch (flipAt r y)) (xx B L ch y) t (fun q hq => by
    rw [linF_congr (a (i * t + q)) (xx B L ch (flipAt r y))
      (fun n => upd (zL L y) r (getB (flipAt r y) r) (sg B L ch n)) (B * L)
      (fun n _ => zL_flip L y r hr (sg B L ch n))]
    exact clust_indep m hm (a (i * t + q)) (sg B L ch) (zL L y) r (getB (flipAt r y) r) (B * L)
      (by rw [clS_blocks _ B L ch r hr]; exact kill_spec m t B a r (ch r) i hk1 q hq)),
    zlist_eq a (B * L) t i (xx B L ch (flipAt r y)) (xx B L ch y) t (fun q hq =>
      zt_eq B L hB ch (a (i * t + q)) r hr (allQ_spec _ t hk2 q hq) y)]

/-- **one jointly killing mask per block.** -/
theorem zchoose (m t S B L e : Nat) (hm : 1 ≤ m) (hB : (m + m) ^ t * m < B) (he : e + 1 = LibAccGTBlock.cB B m)
    (a : Nat → Nat → Nat) (hlt : e ^ L * S < (e + 1) ^ L) :
    ∃ ch : Nat → List Bool, (∀ r, r < L → cntPre (ch r) B = m) ∧
      ∀ i, i < S → ∃ r, r < L ∧ killZ m t B a r (ch r) i = true := by
  have hkill : ∀ r i, ∃ c, c ∈ maskL B m ∧ killZ m t B a r c i = true := fun r i => by
    obtain ⟨w, hw, h1, h2⟩ := zmask m t B hm hB a r i
    refine ⟨w, hw, ?_⟩
    show (killB m t B a r w i && allQ (fun q => killN B (a (i * t + q)) r w) t) = true
    rw [h1, allQ_of _ t h2]
    rfl
  obtain ⟨ch, hch, hall⟩ := all_killed (fun r c i => killZ m t B a r c i) (fun _ => maskL B m) e []
    (fun _ => (len_maskL B m).trans he.symm) hkill (rangeL S) L (by rw [len_rangeL]; exact hlt)
  exact ⟨ch, fun r hr => cnt_of_mem B m (ch r) (hch r hr), fun i hi => hall i (LibList.mem_rangeL_of hi)⟩

theorem sumF_GZ (g : Nat → List Nat → List Bool → Int) (a : Nat → Nat → Nat) (m B L t : Nat) (ch : Nat → List Bool)
    (y : List Bool) : ∀ S, sumF (GZ g a m B L t ch) S y = sumGZ g a m (B * L) t (xx B L ch y) S
  | 0 => rfl
  | S + 1 => by
    show sumF (GZ g a m B L t ch) S y + GZ g a m B L t ch S y =
      sumGZ g a m (B * L) t (xx B L ch y) S + g S (resL a m (B * L) t S (xx B L ch y) t) (zlist a (B * L) t S (xx B L ch y) t)
    rw [sumF_GZ g a m B L t ch y S]
    rfl

/-- **deterministic exponential Grolmusz–Tardos for terms over residues and zero tests (symmetric targets).** -/
theorem zsym_exp (k : Nat) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (t S B' j L : Nat)
    (hL : (k + 1) ^ j = L) (hB : (m + m) ^ t * m < m + B') (F : Nat → Int)
    (hF : ∀ A : Int, F (B' * L) - F (B' * L + m * L) ≠ ((k + 1 : Nat) : Int) * A)
    (a : Nat → Nat → Nat) (g : Nat → List Nat → List Bool → Int) (kk : (Nat → Bool) → Int)
    (hf : ∀ x : Nat → Bool, F (linF (fun _ => 1) x ((m + B') * L)) =
      sumGZ g a m ((m + B') * L) t x S + ((k + 1 : Nat) : Int) * kk x) :
    ¬ ((LibAccGTBlock.cB (m + B') m - 1) ^ L * S < LibAccGTBlock.cB (m + B') m ^ L) := by
  intro hlt
  have hm0 : 0 < m := hm
  have hB0 : 0 < m + B' := Nat.lt_of_lt_of_le hm0 (Nat.le_add_right m B')
  obtain ⟨e, he⟩ := ex_pred _ (LibAccGTBlock.cB_pos (m + B') m (Nat.le_add_right m B'))
  rw [← he] at hlt
  obtain ⟨ch, hcnt, hall⟩ := zchoose m t S (m + B') L e hm hB he a hlt
  have hG : ∀ i, i < S → firstR (fun r => killZ m t (m + B') a r (ch r) i) L < L ∧
      Indep (firstR (fun r => killZ m t (m + B') a r (ch r) i) L) (GZ g a m (m + B') L t ch i) := fun i hi => by
    obtain ⟨r, hr, hk'⟩ := hall i hi
    obtain ⟨h1, h2⟩ := firstR_spec _ L (anyR_of (fun r => killZ m t (m + B') a r (ch r) i) L ⟨r, hr, hk'⟩)
    exact ⟨h1, term_indepZ g a m (m + B') L t hm0 hB0 ch _ _ h1 h2⟩
  have h1 := alt_psimple ((k + 1 : Nat) : Int) L S (GZ g a m (m + B') L t ch)
    (fun i => firstR (fun r => killZ m t (m + B') a r (ch r) i) L) hG
    (fun y => sumF (GZ g a m (m + B') L t ch) S y + ((k + 1 : Nat) : Int) * kk (xx (m + B') L ch y))
    (fun y => kk (xx (m + B') L ch y)) (fun _ => rfl)
  have h2 : altS (fun y => sumF (GZ g a m (m + B') L t ch) S y + ((k + 1 : Nat) : Int) * kk (xx (m + B') L ch y)) L =
      altS (fun y => (fun i => F (B' * L + m * i)) (0 + wt y)) L := alt_congr_len L _ _ (fun y hy => by
    show sumF (GZ g a m (m + B') L t ch) S y + ((k + 1 : Nat) : Int) * kk (xx (m + B') L ch y) =
      F (B' * L + m * (0 + wt y))
    rw [sumF_GZ, ← hf, weight_eval m B' L ch hcnt y hy, Nat.zero_add])
  rw [h2] at h1
  have h3 := (alt_sym (fun i => F (B' * L + m * i)) L 0).symm.trans h1
  obtain ⟨K, hK⟩ := delta_ppow k hp j (fun i => F (B' * L + m * i)) 0
  rw [hL] at hK
  rw [hK] at h3
  apply hF (altS (fun y => kk (xx (m + B') L ch y)) L - K)
  have e0 : F (B' * L + m * 0) = F (B' * L) := rfl
  have e1 : F (B' * L + m * (0 + L)) = F (B' * L + m * L) := by rw [Nat.zero_add]
  have h1' : F (B' * L + m * 0) - F (B' * L + m * (0 + L)) + ((k + 1 : Nat) : Int) * K =
      ((k + 1 : Nat) : Int) * altS (fun y => kk (xx (m + B') L ch y)) L := h3
  rw [e0, e1] at h1'
  revert h1'
  generalize ((k + 1 : Nat) : Int) = P
  generalize altS (fun y => kk (xx (m + B') L ch y)) L = Q
  generalize F (B' * L) = f0
  generalize F (B' * L + m * L) = f1
  intro h1'
  calc f0 - f1 = (f0 - f1 + P * K) - P * K := by lib_int
    _ = P * Q - P * K := by rw [h1']
    _ = P * (Q - K) := by lib_int

/-- **exponential size for MOD_r against Sigma_p of terms over t ACC gates of modulus m.** -/
theorem zmodr_exp (k : Nat) (hp : LibZp.Prime1 k) (hk : 0 < k) (m : Nat) (hm : 1 ≤ m) (t S B'' j L r : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (hB : (m + m) ^ t * m < m + r * B'')
    (a : Nat → Nat → Nat) (g : Nat → List Nat → List Bool → Int) (kk : (Nat → Bool) → Int)
    (hf : ∀ x : Nat → Bool, modF r (linF (fun _ => 1) x ((m + r * B'') * L)) =
      sumGZ g a m ((m + r * B'') * L) t x S + ((k + 1 : Nat) : Int) * kk x) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * S < LibAccGTBlock.cB (m + r * B'') m ^ L) := by
  refine zsym_exp k hp m hm t S (r * B'') j L hL hB (modF r) (fun A => ?_) a g kk hf
  have h0 : modF r (r * B'' * L) = 1 := by
    show cond (Nat.beq (md r (r * B'' * L)) 0) 1 0 = 1
    rw [md_zero_of_dvd hr0 ⟨B'' * L, by lib_nat⟩]; rfl
  have h1 : modF r (r * B'' * L + m * L) = 0 := by
    show cond (Nat.beq (md r (r * B'' * L + m * L)) 0) 1 0 = 0
    have e : r * B'' * L + m * L = m * L + r * (B'' * L) := by lib_nat
    rw [e, md_add_mul hr0, LibAccGTBlock.beq_ne hr]; rfl
  rw [h0, h1]
  exact one_not_mul k hk A

end LibAccGTZExp

#print axioms LibAccGTZExp.and_split
#print axioms LibAccGTZExp.zt_eq
#print axioms LibAccGTZExp.zlist_eq
#print axioms LibAccGTZExp.term_indepZ
#print axioms LibAccGTZExp.zchoose
#print axioms LibAccGTZExp.sumF_GZ
#print axioms LibAccGTZExp.zsym_exp
#print axioms LibAccGTZExp.zmodr_exp
