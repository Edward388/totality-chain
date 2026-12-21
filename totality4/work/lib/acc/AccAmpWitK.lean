/-
  lib/acc/AccAmpWitK.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the seed scan needs the
  advice refutation only for formulas that agree with the code of the witness above the threshold. scan_amp_gK is
  scan_amp_g with the weaker hypothesis hNo : (… → Kt ≤ agreement of G with the code of y0 → AdvDetG … → False).
  scan_wit_ampK is the witness form over GF(2^f), f = t2 + 1 = (k m + 1)·2^t, with ¬EasyAdvK (AccAdvEasy: the
  witness also agrees with G above the threshold) in place of ¬EasyAdvG; the advice-easy case EasyAdvK is exactly
  the one adv_easy turns into an exact description of the witness.
    scan_amp_gK, scan_wit_ampK
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAdvEasy

namespace LibAccAmpWitK
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccModelTr LibAccTailCount LibAccHardExists LibAccHardF
open LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwAvg LibAccPrgNextBit LibAccNWDesThm
open LibAccConcatPrefix LibAccConcatHit LibAccScan LibAccLvRecon LibEulerCrit LibZp LibFFInst
open LibAccScanTab LibAccAmpScan LibAccAmpG LibAccAmpGF LibAccTailParam LibAccAmpGFP3 LibAccAdvEasy LibAccFieldTable LibKumTower

section
variable {R : Type} (F : FFData R)

/-- **The scan with the refutation only for agreeing formulas.** -/
theorem scan_amp_gK (m t kk M d Mm : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (n t2 c d2 Kt : Nat) (hT2 : F.els.length ≤ 2 ^ (t2 + 1)) (hcd : F.els.length * 2 ^ t2 = c * d2) (hc : 1 ≤ c)
    (hRn : 2 * n * (c * c) ≤ F.els.length)
    (hq : 2 ^ ((k m + 1) * 2 ^ (t + 1)) = 2 * (F.els.length * 2 ^ t2)) (hKt : F.els.length * 2 ^ t2 + d2 = Kt)
    (y0 : List Bool) (hy : y0.length = n)
    (hNo : ∀ G : AF, ModLe Mm G → 3 * szA G + lvA G ≤ Wsc m t kk D →
      Kt ≤ cntT (fun w => beq' (evA (asgB w) G) (lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG F t2 y0) w))
        (cube ((k m + 1) * 2 ^ (t + 1))) →
      AdvDetG F t2 n ((k m + 1) * 2 ^ (t + 1)) Kt G y0 → False)
    (hK : 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 * Kt ≤
      2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d)) :
    let f := lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG F t2 y0)
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD f (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) := by
  refine scan_tab m t kk M d Mm Kt D (encAG F t2 y0) hp hT hM hD ?_ hK
  intro G hMG hW
  match Nat.decLt (cntT (fun z => beq' (evA (asgB z) G) (lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG F t2 y0) z))
      (cube ((k m + 1) * 2 ^ (t + 1)))) Kt with
  | isTrue h => exact h
  | isFalse h =>
    have hg := Nat.ge_of_not_lt h
    have hA := amp_link_g F n t2 c d2 _ hT2 hcd hc hRn hq G y0 hy (by rw [hKt]; exact hg)
    rw [hKt] at hA
    exact absurd hA (hNo G hMG hW hg)

end

/-- **The seed scan from any witness of an x without advice-easy agreeing witnesses.** -/
theorem scan_wit_ampK (V : List Bool → List Bool → Bool) (x y0 : List Bool)
    (m t kk M d Mm : Nat) (D : AF) (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1))
    (hM : M ≤ (k m + 1) ^ kk) (hD : ModLe Mm D)
    (n t2 μ e : Nat) (ht2 : t2 + 1 = (k m + 1) * 2 ^ t) (hme : μ + e = (t2 + 1) + t2)
    (hn : 2 * n * (2 ^ μ * 2 ^ μ) ≤ 2 ^ (t2 + 1)) (hy : y0.length = n) (hV : V x y0 = true)
    (hne : ¬ EasyAdvK V (gfF (t2 + 1)) t2 n ((k m + 1) * 2 ^ (t + 1)) (Wsc m t kk D) Mm
      (2 ^ (t2 + 1) * 2 ^ t2 + 2 ^ e) x)
    (hd : 2 ^ ((k m + 1) * 2 ^ (t + 1)) * 2 ^ M * 2 ^ e ≤ d) :
    let fT := lookT (cube ((k m + 1) * 2 ^ (t + 1))) (encAG (gfF (t2 + 1)) t2 y0)
    (cntT (fun L => evA (asgB L) D) (cube M) = 0 →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = false) ∧
    (2 ^ M ≤ 2 * cntT (fun L => evA (asgB L) D) (cube M) →
      2 * (M * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M →
      scanB (nwD fT (tkL M (desC m t kk))) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true) := by
  have hs := gf_size (t2 + 1) (Nat.succ_le_succ (Nat.zero_le t2))
  have hq' : 2 ^ ((k m + 1) * 2 ^ (t + 1)) = 2 * (2 ^ (t2 + 1) * 2 ^ t2) := by
    rw [q_split (k m + 1) t t2 ht2, pw_add, pw_add]
    show 2 ^ (t2 + 1) * 2 ^ t2 * (1 * 2) = _
    generalize 2 ^ (t2 + 1) = a; generalize 2 ^ t2 = b; lib_nat
  have hcd : 2 ^ (t2 + 1) * 2 ^ t2 = 2 ^ μ * 2 ^ e := by rw [← pw_add, ← pw_add, hme]
  have h2q : 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) = 2 ^ ((k m + 1) * 2 ^ (t + 1)) * 2 ^ ((k m + 1) * 2 ^ (t + 1)) := by
    rw [← pw_add]; exact congrArg (2 ^ ·) (by generalize (k m + 1) * 2 ^ (t + 1) = Q; lib_nat)
  have hK : 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M * 2 * (2 ^ (t2 + 1) * 2 ^ t2 + 2 ^ e) ≤
      2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ M + 2 * d) := by
    rw [h2q]
    have hq2 := hq'
    generalize 2 ^ ((k m + 1) * 2 ^ (t + 1)) = X at hq2 hd ⊢
    generalize 2 ^ (t2 + 1) * 2 ^ t2 = H at hq2 ⊢
    generalize 2 ^ M = Y at hd ⊢
    generalize 2 ^ e = E at hd ⊢
    have e1 : X * X * Y * 2 * (H + E) = X * X * Y * (2 * H) + 2 * X * (X * Y * E) := by lib_nat
    have e2 : X * (X * X * Y + 2 * d) = X * X * Y * X + 2 * X * d := by lib_nat
    rw [e1, e2, ← hq2]
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl _) hd) _
  exact scan_amp_gK (gfF (t2 + 1)) m t kk M d Mm D hp hT hM hD n t2 (2 ^ μ) (2 ^ e) (2 ^ (t2 + 1) * 2 ^ t2 + 2 ^ e)
    (by rw [hs]; exact Nat.le_refl _) (by rw [hs]; exact hcd) (pw_pos 2 (Nat.le_succ 1) μ) (by rw [hs]; exact hn)
    (by rw [hs]; exact hq') (by rw [hs]) y0 hy
    (fun G hMG hW hg hA => hne ⟨y0, hy, hV, G, hMG, hW, hg, hA⟩) hK

end LibAccAmpWitK

#print axioms LibAccAmpWitK.scan_amp_gK
#print axioms LibAccAmpWitK.scan_wit_ampK
