/-
  lib/acc/AccAmpG.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification (II) over any finite field F
  (FFData), so the table length 2·|F|·2^t is a power of two for F = GF(2^f) with no prime in an interval. encAG F t y
  = encG F (t+1) (cfL F y). For |F|·2^t = c·d, 2·n·c² ≤ |F| and |F| ≤ 2^(t+1): agreement |F|·2^t + d with the encoded
  table gives advice A with (|A|+1)·n ≤ |F| making y the unique candidate (amp_g); the same with the scan frame's
  count (amp_link_g); and inside the seed scan (scan_amp_g, hypothesis: no formula of the scan size class admits
  such advice).
    encAG, len_encAG, encAG_pair, amp_g, AdvDetG, amp_link_g, scan_amp_g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEncG

namespace LibAccAmpG
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccJohnson1 LibAccJohnson2 LibAccAdvice LibAccAmpBound LibAccAmpLink LibAccScanTab LibAccAmpScan LibAccEncG LibKumTower

section
variable {R : Type} (F : FFData R)

def encAG (t : Nat) (y : List Bool) : List Bool := encG F (t + 1) (cfL F y)

theorem len_encAG (t : Nat) (y : List Bool) : (encAG F t y).length = 2 * (F.els.length * 2 ^ t) := by
  show (encG F (t + 1) (cfL F y)).length = _
  rw [len_encG]
  show F.els.length * (2 ^ t * 2) = _
  generalize 2 ^ t = c; generalize F.els.length = N; lib_nat

theorem encAG_pair (n t : Nat) (hT : F.els.length ≤ 2 ^ (t + 1)) (z1 z2 : List Bool) (h1 : z1.length = n) (h2 : z2.length = n)
    (hne : z1 ≠ z2) : agr (encAG F t z1) (encAG F t z2) ≤ F.els.length * 2 ^ t + 2 ^ t * n := by
  have h := encG_ne F n t hT z1 z2 h1 h2 hne
  have e : 2 ^ t * (F.els.length + n) = F.els.length * 2 ^ t + 2 ^ t * n := by
    generalize 2 ^ t = c; generalize F.els.length = N; lib_nat
  rw [e] at h
  exact Nat.le_of_succ_le_succ (Nat.le_trans h (Nat.le_succ _))

/-- **AmpNP over a finite field, concrete parameters.** -/
theorem amp_g (n t c d : Nat) (hT : F.els.length ≤ 2 ^ (t + 1)) (hcd : F.els.length * 2 ^ t = c * d) (hc : 1 ≤ c)
    (hRn : 2 * n * (c * c) ≤ F.els.length) (fw y : List Bool) (hfw : fw.length = 2 * (F.els.length * 2 ^ t))
    (hy : y.length = n) (hya : F.els.length * 2 ^ t + d ≤ agr (encAG F t y) fw) :
    ∃ A : List Nat, (A.length + 1) * n ≤ F.els.length ∧
      ∀ z, z.length = n → F.els.length * 2 ^ t + d ≤ agr (encAG F t z) fw → agreeOn A y z = true → z = y := by
  have hT1 : 1 ≤ 2 ^ t := LibAccEwParam.one_le_pow 2 (by decide) t
  have ha : fw.length ≤ 2 * (F.els.length * 2 ^ t + d) := by
    rw [hfw]; exact Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_add_right _ _)
  match amp_unique (encAG F t) n (F.els.length * 2 ^ t + d) (F.els.length * 2 ^ t + 2 ^ t * n) fw y
    (fun z _ => (len_encAG F t z).trans hfw.symm)
    (fun z1 z2 h1 h2 hne => encAG_pair F n t hT z1 z2 h1 h2 hne) ha hy hya with
  | ⟨A, L, hAL, hj, hu⟩ =>
    refine ⟨A, ?_, hu⟩
    rw [hfw] at hj
    generalize F.els.length = N at hj hcd hRn ⊢
    have hD : 2 ^ t * n * (N * 2 ^ t) + 2 ^ t * n * (N * 2 ^ t) ≤ d * d := by
      refine cancel_mul (c * c) _ _ (Nat.mul_le_mul hc hc) ?_
      have e1 : c * c * (2 ^ t * n * (N * 2 ^ t) + 2 ^ t * n * (N * 2 ^ t)) = (2 * n * (c * c)) * (2 ^ t * (N * 2 ^ t)) := by
        generalize 2 ^ t = T; lib_nat
      have e2 : c * c * (d * d) = N * (2 ^ t * (N * 2 ^ t)) := by
        have e3 : c * c * (d * d) = (c * d) * (c * d) := by lib_nat
        rw [e3, ← hcd]
        generalize 2 ^ t = T; lib_nat
      rw [e1, e2]
      exact Nat.mul_le_mul hRn (Nat.le_refl _)
    have hl := list_bound L (N * 2 ^ t) d (2 ^ t * n) (2 ^ t * n * (N * 2 ^ t)) hj hD
    have hA := Nat.le_trans (Nat.mul_le_mul hAL (Nat.le_refl (2 ^ t * n * (N * 2 ^ t)))) hl
    match Nat.decLe 1 N with
    | isFalse h0 =>
      have hR0 : N = 0 := match N, h0 with
        | 0, _ => rfl
        | _ + 1, h0 => absurd (Nat.succ_le_succ (Nat.zero_le _)) h0
      rw [hR0] at hRn
      have hn0 : n = 0 := by
        match n, hRn with
        | 0, _ => rfl
        | n' + 1, h =>
          have e : 2 * (n' + 1) * (c * c) = (c * c) + (2 * n' + 1) * (c * c) := by lib_nat
          rw [e] at h
          have hcc : 1 ≤ c * c := Nat.mul_le_mul hc hc
          exact absurd (Nat.le_trans (Nat.le_trans hcc (Nat.le_add_right _ _)) h) (Nat.not_succ_le_zero 0)
      rw [hn0, hR0]; exact Nat.le_refl _
    | isTrue h1 =>
      refine cancel_mul (2 ^ t * (N * 2 ^ t)) _ _ (Nat.mul_le_mul hT1 (Nat.mul_le_mul h1 hT1)) ?_
      have e4 : 2 ^ t * (N * 2 ^ t) * ((A.length + 1) * n) = (A.length + 1) * (2 ^ t * n * (N * 2 ^ t)) := by
        generalize 2 ^ t = T; generalize A.length = l; lib_nat
      have e5 : 2 ^ t * (N * 2 ^ t) * N = (N * 2 ^ t) * (N * 2 ^ t) := by generalize 2 ^ t = T; lib_nat
      rw [e4, e5]
      exact hA

def AdvDetG (t n q K : Nat) (G : AF) (y0 : List Bool) : Prop :=
  ∃ A : List Nat, (A.length + 1) * n ≤ F.els.length ∧
    ∀ z, z.length = n → K ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube q) (encAG F t z) w)) (cube q) →
      agreeOn A y0 z = true → z = y0

theorem amp_link_g (n t c d q : Nat) (hT : F.els.length ≤ 2 ^ (t + 1)) (hcd : F.els.length * 2 ^ t = c * d) (hc : 1 ≤ c)
    (hRn : 2 * n * (c * c) ≤ F.els.length) (hq : 2 ^ q = 2 * (F.els.length * 2 ^ t)) (G : AF) (y : List Bool) (hy : y.length = n)
    (hya : F.els.length * 2 ^ t + d ≤ cntT (fun z => beq' (evA (asgB z) G) (lookT (cube q) (encAG F t y) z)) (cube q)) :
    AdvDetG F t n q (F.els.length * 2 ^ t + d) G y := by
  have hl : ∀ z : List Bool, (encAG F t z).length = 2 ^ q := fun z => (len_encAG F t z).trans hq.symm
  have hfw : (tabA q G).length = 2 * (F.els.length * 2 ^ t) := by
    show (mapL (fun y => evA (asgB y) G) (cube q)).length = _
    rw [len_mapL, LibAccEwAvg.len_cube, hq]
  rw [cnt_agr q G _ (hl y)] at hya
  match amp_g F n t c d hT hcd hc hRn (tabA q G) y hfw hy hya with
  | ⟨A, hA, hu⟩ =>
    exact ⟨A, hA, fun z hz hza hag => hu z hz (by rw [cnt_agr q G _ (hl z)] at hza; exact hza) hag⟩

/-- **The scan with the field-encoded witness decides gap satisfiability unless advice determines the witness.** -/
theorem scan_amp_g (m t kk M d Mm : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (n t2 c d2 : Nat) (hT2 : F.els.length ≤ 2 ^ (t2 + 1)) (hcd : F.els.length * 2 ^ t2 = c * d2) (hc : 1 ≤ c)
    (hRn : 2 * n * (c * c) ≤ F.els.length)
    (hq : 2 ^ ((k m + 1) * 2 ^ (t + 1)) = 2 * (F.els.length * 2 ^ t2)) (y0 : List Bool) (hy : y0.length = n)
    (hNo : ∀ G : AF, ModLe Mm G → 3 * szA G + lvA G ≤ Wsc m t kk D →
      AdvDetG F t2 n ((k m + 1) * 2 ^ (t + 1)) (F.els.length * 2 ^ t2 + d2) G y0 → False)
    (hK : 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 * (F.els.length * 2 ^ t2 + d2) ≤
      2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) :
    let f := lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG F t2 y0)
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) := by
  refine scan_tab m t kk M d Mm (F.els.length * 2 ^ t2 + d2) D (encAG F t2 y0) hp hT hM hD ?_ hK
  intro G hMG hW
  match Nat.decLt (cntT (fun z => beq' (evA (asgB z) G) (lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG F t2 y0) z))
      (cube ((k m + 1) * 2 ^ (t + 1)))) (F.els.length * 2 ^ t2 + d2) with
  | isTrue h => exact h
  | isFalse h =>
    exact absurd (amp_link_g F n t2 c d2 _ hT2 hcd hc hRn hq G y0 hy (Nat.ge_of_not_lt h)) (hNo G hMG hW)

end

end LibAccAmpG

#print axioms LibAccAmpG.len_encAG
#print axioms LibAccAmpG.encAG_pair
#print axioms LibAccAmpG.amp_g
#print axioms LibAccAmpG.amp_link_g
#print axioms LibAccAmpG.scan_amp_g
