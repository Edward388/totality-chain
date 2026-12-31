/-
  lib/ASigUpper.lean — T46 shared library (upper abundancy bounds, mixed with exact local factors):
    UMode            free B  (factor (B+1)/B, needs 1 ≤ B ≤ p - 1)   or   exact e  (factor σ(p^e)/p^e, needs exponent = e)
    up_free          σ(p^a) · B ≤ p^a · (B + 1)     for 1 ≤ B ≤ p - 1
    sig_exact        σ(p^a) = sg(p, a)
    sig_upper        σ(n) · uD ≤ n · uN
    not_perfect_upper  uN < 2 uD  ⇒  n is not perfect
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigLower

namespace LibASigUpper
open DetChain LibInt LibAOddPerfectList LibAOddEuler LibASigLower

inductive UMode where
  | free (B : Nat)
  | exact (e : Nat)

def validU : List (Nat × Nat) → List UMode → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: L, UMode.free B :: ms => 1 ≤ B ∧ B ≤ x.1 ∧ validU L ms
  | x :: L, UMode.exact e :: ms => x.2 = e ∧ validU L ms

def uN : List (Nat × Nat) → List UMode → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | _ :: L, UMode.free B :: ms => (B + 1) * uN L ms
  | x :: L, UMode.exact e :: ms => sg (x.1 + 1) e * uN L ms

def uD : List (Nat × Nat) → List UMode → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | _ :: L, UMode.free B :: ms => B * uD L ms
  | x :: L, UMode.exact e :: ms => (x.1 + 1) ^ e * uD L ms

theorem up_free {P : Nat} (hp : LibPrimePow.Prime (P + 1)) {B a Sx : Nat} (hB : 1 ≤ B) (hBP : B ≤ P)
    (hS : LibDivFun.sig intR 1 ((P + 1) ^ a) = (Sx : Int)) : Sx * B ≤ (P + 1) ^ a * (B + 1) := by
  have hc := closed_nat hp a Sx hS
  have hP : 0 < P := Nat.lt_of_lt_of_le hB hBP
  have h1 : P * Sx ≤ (P + 1) * (P + 1) ^ a := by rw [← hc]; exact Nat.le_succ _
  have h2 : (P + 1) * B ≤ (B + 1) * P := by
    have e1 : (P + 1) * B = P * B + B := by lib_nat
    have e2 : (B + 1) * P = P * B + P := by lib_nat
    rw [e1, e2]; exact Nat.add_le_add_left hBP _
  apply Nat.le_of_mul_le_mul_left _ hP
  have h3 : P * (Sx * B) ≤ (P + 1) * (P + 1) ^ a * B := by
    have := Nat.mul_le_mul_right B h1
    have e : P * (Sx * B) = P * Sx * B := by lib_nat
    rw [e]; exact this
  have h4 : (P + 1) * (P + 1) ^ a * B ≤ P * ((P + 1) ^ a * (B + 1)) := by
    have := Nat.mul_le_mul_left ((P + 1) ^ a) h2
    have e1 : (P + 1) * (P + 1) ^ a * B = (P + 1) ^ a * ((P + 1) * B) := by generalize (P + 1) ^ a = X; lib_nat
    have e2 : P * ((P + 1) ^ a * (B + 1)) = (P + 1) ^ a * ((B + 1) * P) := by generalize (P + 1) ^ a = X; lib_nat
    rw [e1, e2]; exact this
  exact Nat.le_trans h3 h4

theorem sig_exact {P : Nat} (hp : LibPrimePow.Prime (P + 1)) {a Sx : Nat}
    (hS : LibDivFun.sig intR 1 ((P + 1) ^ a) = (Sx : Int)) : Sx = sg (P + 1) a := by
  have hc := closed_nat hp a Sx hS
  have hs := sg_closed P a
  have hP : 0 < P := Nat.lt_of_succ_lt_succ hp.1
  have e : (P + 1) * (P + 1) ^ a = P * sg (P + 1) a + 1 :=
    (Nat.mul_comm _ _).trans (show (P + 1) ^ (a + 1) = _ from hs.symm)
  exact Nat.eq_of_mul_eq_mul_left hP (Nat.succ.inj (hc.trans e))

theorem step_le {Sx d X n SL dL nL uL' : Nat} (h1 : Sx * d ≤ X * n) (h2 : SL * dL ≤ nL * uL') :
    Sx * SL * (d * dL) ≤ X * nL * (n * uL') := by
  have e1 : Sx * SL * (d * dL) = (Sx * d) * (SL * dL) := by
    generalize Sx = u; generalize SL = v; generalize d = w; generalize dL = z; lib_nat
  have e2 : X * nL * (n * uL') = (X * n) * (nL * uL') := by
    generalize X = u; generalize nL = v; generalize n = w; generalize uL' = z; lib_nat
  rw [e1, e2]; exact Nat.mul_le_mul h1 h2

theorem sig_step (x : Nat × Nat) (L : List (Nat × Nat)) (m : UMode) (ms : List UMode) (hp : primesP (x :: L))
    (hd : distinctP (x :: L)) (hv : validU (x :: L) (m :: ms)) (SL : Nat)
    (hSL : LibDivFun.sig intR 1 (nval L) = (SL : Int)) (hle : SL * uD L ms ≤ nval L * uN L ms) :
    ∃ S : Nat, LibDivFun.sig intR 1 (nval (x :: L)) = (S : Int) ∧
      S * uD (x :: L) (m :: ms) ≤ nval (x :: L) * uN (x :: L) (m :: ms) := by
  obtain ⟨Sx, hSx⟩ := sig_nat ((x.1 + 1) ^ x.2)
  refine ⟨Sx * SL, by rw [sig_cons x L hp hd, hSx, hSL]; rfl, ?_⟩
  cases m with
  | free B =>
    show Sx * SL * (B * uD L ms) ≤ (x.1 + 1) ^ x.2 * nval L * ((B + 1) * uN L ms)
    exact step_le (up_free hp.1 hv.1 hv.2.1 hSx) hle
  | exact e =>
    show Sx * SL * ((x.1 + 1) ^ e * uD L ms) ≤ (x.1 + 1) ^ x.2 * nval L * (sg (x.1 + 1) e * uN L ms)
    have hx : Sx = sg (x.1 + 1) x.2 := sig_exact hp.1 hSx
    have he : x.2 = e := hv.1
    rw [hx, he]
    exact step_le (Nat.le_of_eq (Nat.mul_comm _ _)) hle

/-- **Upper bound for σ(n).** -/
theorem sig_upper (L : List (Nat × Nat)) : ∀ (ms : List UMode), primesP L → distinctP L → validU L ms →
    ∃ S : Nat, LibDivFun.sig intR 1 (nval L) = (S : Int) ∧ S * uD L ms ≤ nval L * uN L ms := by
  induction L with
  | nil =>
    intro ms _ _ hv
    cases ms with
    | nil => exact ⟨1, LibHeckeSigmaRel.sig_one intR, Nat.le_refl _⟩
    | cons _ _ => exact hv.elim
  | cons x L ih =>
    intro ms hp hd hv
    cases ms with
    | nil => exact hv.elim
    | cons m ms =>
      have hv2 : validU L ms := by
        cases m with
        | free B => exact hv.2.2
        | exact e => exact hv.2
      obtain ⟨SL, hSL, hle⟩ := ih ms hp.2 hd.2 hv2
      exact sig_step x L m ms hp hd hv SL hSL hle

/-- **Not perfect when the upper abundancy bound is below 2.** -/
theorem not_perfect_upper (L : List (Nat × Nat)) (ms : List UMode) (hp : primesP L) (hd : distinctP L)
    (hv : validU L ms) (hb : uN L ms < 2 * uD L ms) :
    LibDivFun.sig intR 1 (nval L) ≠ 2 * ((nval L : Nat) : Int) := fun h => by
  obtain ⟨S, hS, hle⟩ := sig_upper L ms hp hd hv
  rw [hS] at h
  have hS2 : S = 2 * nval L := Int.ofNat.inj h
  rw [hS2] at hle
  have e : 2 * nval L * uD L ms = nval L * (2 * uD L ms) := by
    generalize nval L = u; generalize uD L ms = v; lib_nat
  rw [e] at hle
  have h2 := Nat.le_of_mul_le_mul_left hle (nval_pos L)
  exact absurd (Nat.lt_of_lt_of_le hb h2) (Nat.lt_irrefl _)

end LibASigUpper

#print axioms LibASigUpper.up_free
#print axioms LibASigUpper.sig_exact
#print axioms LibASigUpper.sig_upper
#print axioms LibASigUpper.not_perfect_upper

#print axioms LibASigUpper.step_le
#print axioms LibASigUpper.sig_step
