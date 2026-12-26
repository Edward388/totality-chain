/-
  lib/acc/AccEvenIv.lean — T46 shared library, P vs NP cell 5' (round 1017, W66mix step 5).
  **Even intervals by prefix-parity pigeonhole** (iv_even). In every window of 2^B positions starting at lo there is
  a nonempty interval [lo + ivI, lo + ivJ) on which each of the B weight functions w b has even total. The prefix
  parities are coded in binary (code, code_lt, code_inj), two equal codes exist by AccPhpEq.php_eq, and the interval
  is found by a bounded search (fnd, fnd_spec, fnd_lt), so it is a definition, not a choice. Lean 4 core only,
  proofs by hand, no axioms.
-/
import lib.acc.AccTB6G
import lib.acc.AccPhpEq
namespace LibAccEvenIv
set_option autoImplicit false
open LibMod (md)

open LibAccTB6M (wsum wsum_split)

/-- Least k < n with P k, or n if there is none. -/
def fnd (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cond (Nat.blt (fnd P n) n) (fnd P n) (cond (P n) n (n + 1))

theorem fnd_spec (P : Nat → Bool) : ∀ n, fnd P n < n → P (fnd P n) = true
  | 0, h => absurd h (Nat.not_lt_zero 0)
  | n + 1, h => by
    show P (cond (Nat.blt (fnd P n) n) (fnd P n) (cond (P n) n (n + 1))) = true
    have h' : cond (Nat.blt (fnd P n) n) (fnd P n) (cond (P n) n (n + 1)) < n + 1 := h
    cases e : Nat.blt (fnd P n) n
    · rw [e] at h'
      cases e2 : P n
      · rw [e2] at h'; exact absurd h' (Nat.lt_irrefl _)
      · exact e2
    · exact fnd_spec P n (Nat.le_of_ble_eq_true e)

theorem fnd_lt (P : Nat → Bool) (k : Nat) (hk : P k = true) : ∀ n, k < n → fnd P n < n
  | 0, h => absurd h (Nat.not_lt_zero k)
  | n + 1, h => by
    show cond (Nat.blt (fnd P n) n) (fnd P n) (cond (P n) n (n + 1)) < n + 1
    cases e : Nat.blt (fnd P n) n
    · match Nat.lt_or_ge k n with
      | .inl hl => rw [LibAccFanin1.blt_t (fnd_lt P k hk n hl)] at e; exact absurd e (fun q => Bool.noConfusion q)
      | .inr hg =>
        rw [Nat.le_antisymm (Nat.le_of_lt_succ h) hg] at hk
        rw [hk]; exact Nat.lt_succ_self n
    · exact Nat.lt_succ_of_lt (Nat.le_of_ble_eq_true e)

theorem add_rc (a b : Nat) : ∀ c, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_rc a b c (Nat.succ.inj h)

/-- Binary code of the first B bits. -/
def code (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | B + 1 => code bits B + cond (bits B) (2 ^ B) 0

theorem code_lt (bits : Nat → Bool) : ∀ B, code bits B < 2 ^ B
  | 0 => Nat.zero_lt_one
  | B + 1 => by
    show code bits B + cond (bits B) (2 ^ B) 0 < 2 ^ B * 2
    have h := code_lt bits B
    have e : 2 ^ B * 2 = 2 ^ B + 2 ^ B := by generalize 2 ^ B = u; lib_nat
    rw [e]
    cases bits B
    · exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_right h _

theorem code_inj (a b : Nat → Bool) : ∀ B, code a B = code b B → ∀ i, i < B → a i = b i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | B + 1, h, i, hi => by
    have h' : code a B + cond (a B) (2 ^ B) 0 = code b B + cond (b B) (2 ^ B) 0 := h
    have la := code_lt a B
    have lb := code_lt b B
    have top : a B = b B := by
      cases ea : a B <;> cases eb : b B
      · rfl
      · rw [ea, eb] at h'
        have h2 : code a B + 0 = code b B + 2 ^ B := h'
        have : code a B + 0 < code b B + 2 ^ B := Nat.lt_of_lt_of_le la (Nat.le_add_left _ _)
        rw [h2] at this; exact absurd this (Nat.lt_irrefl _)
      · rw [ea, eb] at h'
        have h2 : code a B + 2 ^ B = code b B + 0 := h'
        have : code b B + 0 < code a B + 2 ^ B := Nat.lt_of_lt_of_le lb (Nat.le_add_left _ _)
        rw [← h2] at this; exact absurd this (Nat.lt_irrefl _)
      · rfl
    have low : code a B = code b B := by rw [top] at h'; exact add_rc _ _ _ h'
    match Nat.lt_or_ge i B with
    | .inl hl => exact code_inj a b B low i hl
    | .inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) hg]; exact top

theorem md2_lt (a : Nat) : md 2 a < 2 := LibMod.md_lt (by decide : 0 < 2) a

theorem md2_cases (a : Nat) : md 2 a = 0 ∨ md 2 a = 1 := by
  have h := md2_lt a
  match md 2 a, h with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl
  | k + 2, h => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (Nat.not_succ_le_zero k)

theorem md2_cancel (p d : Nat) (h : md 2 (p + d) = md 2 p) : md 2 d = 0 := by
  rw [LibMod.md_add (by decide : 0 < 2)] at h
  match md2_cases p, md2_cases d with
  | _, .inl hd => exact hd
  | .inl hp, .inr hd => rw [hp, hd] at h; exact absurd h (by decide)
  | .inr hp, .inr hd => rw [hp, hd] at h; exact absurd h (by decide)

theorem beq1 (a b : Nat) (h : Nat.beq (md 2 a) 1 = Nat.beq (md 2 b) 1) : md 2 a = md 2 b := by
  match md2_cases a, md2_cases b with
  | .inl ha, .inl hb => rw [ha, hb]
  | .inr ha, .inr hb => rw [ha, hb]
  | .inl ha, .inr hb => rw [ha, hb] at h; exact absurd h (by decide)
  | .inr ha, .inl hb => rw [ha, hb] at h; exact absurd h (by decide)

/-- Parity of the weight of gate b on the first i positions from lo. -/
def par (w : Nat → Nat → Nat) (lo i b : Nat) : Bool := Nat.beq (md 2 (wsum (fun l => w b (lo + l)) (fun _ => true) i)) 1

def cd (w : Nat → Nat → Nat) (lo B i : Nat) : Nat := code (par w lo i) B

/-- The chosen interval end J and start I (by search). -/
def ivJ (w : Nat → Nat → Nat) (lo B : Nat) : Nat :=
  fnd (fun j => Nat.blt (fnd (fun i => Nat.beq (cd w lo B i) (cd w lo B j)) j) j) (2 ^ B + 1)

def ivI (w : Nat → Nat → Nat) (lo B : Nat) : Nat :=
  fnd (fun i => Nat.beq (cd w lo B i) (cd w lo B (ivJ w lo B))) (ivJ w lo B)

/-- **Every window of 2^B positions contains a nonempty interval on which each of B weight functions has even
    total** (prefix parities, pigeonhole AccPhpEq.php_eq; the interval is chosen by search, without choice). -/
theorem iv_even (w : Nat → Nat → Nat) (lo B : Nat) :
    ivI w lo B < ivJ w lo B ∧ ivJ w lo B ≤ 2 ^ B ∧
    ∀ b, b < B → md 2 (wsum (fun l => w b (lo + (ivI w lo B + l))) (fun _ => true) (ivJ w lo B - ivI w lo B)) = 0 := by
  obtain ⟨i0, j0, hij, hj, hc⟩ := LibAccPhpEq.php_eq (2 ^ B) (fun i => cd w lo B i) (fun i _ => code_lt _ B)
  have hP : (fun j => Nat.blt (fnd (fun i => Nat.beq (cd w lo B i) (cd w lo B j)) j) j) j0 = true := by
    show Nat.blt (fnd (fun i => Nat.beq (cd w lo B i) (cd w lo B j0)) j0) j0 = true
    exact LibAccFanin1.blt_t (fnd_lt _ i0 (by show Nat.beq (cd w lo B i0) (cd w lo B j0) = true; rw [hc]; exact LibMod.beq_self _) j0 hij)
  have hJ : ivJ w lo B < 2 ^ B + 1 :=
    fnd_lt (fun j => Nat.blt (fnd (fun i => Nat.beq (cd w lo B i) (cd w lo B j)) j) j) j0 hP (2 ^ B + 1) (Nat.lt_succ_of_le hj)
  have hJs := fnd_spec _ _ hJ
  have hIJ : ivI w lo B < ivJ w lo B := Nat.le_of_ble_eq_true hJs
  have hIs : Nat.beq (cd w lo B (ivI w lo B)) (cd w lo B (ivJ w lo B)) = true := fnd_spec _ _ hIJ
  refine ⟨hIJ, Nat.le_of_lt_succ hJ, fun b hb => ?_⟩
  have hpar := code_inj _ _ B (Nat.eq_of_beq_eq_true hIs) b hb
  have hm := beq1 _ _ hpar
  have sp := wsum_split (fun l => w b (lo + l)) (fun _ => true) (ivI w lo B) (ivJ w lo B - ivI w lo B)
  rw [LibAccTBLadder.sub_add_of _ _ (Nat.le_of_lt hIJ)] at sp
  rw [sp] at hm
  exact md2_cancel _ _ hm.symm

end LibAccEvenIv

#print axioms LibAccEvenIv.fnd
#print axioms LibAccEvenIv.fnd_spec
#print axioms LibAccEvenIv.fnd_lt
#print axioms LibAccEvenIv.add_rc
#print axioms LibAccEvenIv.code
#print axioms LibAccEvenIv.code_lt
#print axioms LibAccEvenIv.code_inj
#print axioms LibAccEvenIv.md2_lt
#print axioms LibAccEvenIv.md2_cases
#print axioms LibAccEvenIv.md2_cancel
#print axioms LibAccEvenIv.beq1
#print axioms LibAccEvenIv.par
#print axioms LibAccEvenIv.cd
#print axioms LibAccEvenIv.ivJ
#print axioms LibAccEvenIv.ivI
#print axioms LibAccEvenIv.iv_even
