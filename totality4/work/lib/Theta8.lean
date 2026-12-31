/-
  lib/Theta8.lean — T46 shared library (G1536b, theta series of x² + 2y²): the theta series of discriminant −8
  is an Eisenstein series.

    chi8           χ₋₈(n) = 1, 1, −1, −1 for n ≡ 1, 3, 5, 7 (mod 8), 0 for n even
    chi8_cmult     χ₋₈ is completely multiplicative
    norm8          p = x² + 2y² ⇒ χ₋₈(p) ≠ −1
    inert8         χ₋₈(p) = −1 ⇒ p ∣ x² + 2y² forces p ∣ x, p ∣ y      (no root of t² + 2, Split2.inert2)
    split8         χ₋₈(p) = 1 ⇒ p = x² + 2y²                           (Root2.root2, Split2.pi_of_root2)
    prime_data     every prime is split, inert, or ramified (p = 2 = N(0, 1))
    theta8_half    n > 0 ⇒ RH(n) = Σ_{d ∣ n} χ₋₈(d)
    theta8         n > 0 ⇒ #{(x, y) ∈ ℤ² : x² + 2y² = n} = 2 Σ_{d ∣ n} χ₋₈(d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Root2
import lib.Split2
import lib.NormP0F
import lib.Theta11

namespace LibTheta8
open LibMod LibGcd LibIntBox LibNormPiA LibNormP0B LibNormP0F LibChi11 LibSplit2

def F8 : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | 5 => -1
  | 6 => 0
  | 7 => -1
  | _ + 8 => 0

def chi8 (n : Nat) : Int := F8 (md 8 n)

def chkMul : Bool := allB 8 (fun u => allB 8 (fun v => ieq (F8 (md 8 (u * v))) (F8 u * F8 v)))

theorem chkMul_true : chkMul = true := by decide

theorem F8_mul {u v : Nat} (hu : u < 8) (hv : v < 8) : F8 (md 8 (u * v)) = F8 u * F8 v :=
  eq_of_ieq (allB_spec _ _ (allB_spec _ _ chkMul_true u hu) v hv)

theorem chi8_mul (x y : Nat) : chi8 (x * y) = chi8 x * chi8 y := by
  unfold chi8
  rw [md_mul (n := 8) (by decide) x y]
  exact F8_mul (md_lt (n := 8) (by decide) x) (md_lt (n := 8) (by decide) y)

theorem chi8_cmult : LibDirTwist.CMult LibInt.intR chi8 := ⟨rfl, chi8_mul⟩

def chkCases : Bool := allB 8 (fun r => ieq (F8 r) 1 || ieq (F8 r) (-1) || (ieq (F8 r) 0 && Nat.beq (md 2 r) 0))

theorem chkCases_true : chkCases = true := by decide

theorem chi8_cases (n : Nat) : chi8 n = 1 ∨ chi8 n = -1 ∨ (chi8 n = 0 ∧ 2 ∣ n) := by
  have hr : md 8 n < 8 := md_lt (by decide) n
  have t := allB_spec 8 _ chkCases_true (md 8 n) hr
  rcases LibTheta11.or3 t with h | h | h
  · exact Or.inl (LibTheta11.ieq_eq h)
  · exact Or.inr (Or.inl (LibTheta11.ieq_eq h))
  · obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split h
    refine Or.inr (Or.inr ⟨LibTheta11.ieq_eq h1, ?_⟩)
    have s := spec 8 n
    generalize dv 8 n = q at s
    generalize md 8 n = r at s h2
    obtain ⟨c, hc⟩ := dvd_of_md_zero (n := 2) (Nat.eq_of_beq_eq_true h2)
    exact ⟨4 * q + c, by rw [s, hc]; lib_nat⟩

def chkNorm : Bool := allB 8 (fun r => allB 8 (fun s => !(ieq (F8 (md 8 (r * r + 2 * (s * s)))) (-1))))

theorem chkNorm_true : chkNorm = true := by decide

theorem norm8 {x y : Int} {p : Nat} (h : N2 x y = (p : Int)) : chi8 p ≠ -1 := by
  have hp : p = x.natAbs * x.natAbs + 2 * (y.natAbs * y.natAbs) := by
    have hi : (p : Int) = ((x.natAbs * x.natAbs + 2 * (y.natAbs * y.natAbs) : Nat) : Int) := by
      rw [← h]; unfold N2
      rw [sq_natAbs x, sq_natAbs y]; rfl
    exact Int.ofNat.inj hi
  have sx := spec 8 x.natAbs
  have sy := spec 8 y.natAbs
  have rx := md_lt (n := 8) (by decide) x.natAbs
  have ry := md_lt (n := 8) (by decide) y.natAbs
  generalize x.natAbs = X at hp sx rx
  generalize y.natAbs = Y at hp sy ry
  generalize dv 8 X = a at sx
  generalize dv 8 Y = b at sy
  generalize md 8 X = r at sx rx
  generalize md 8 Y = s at sy ry
  have e : p = (r * r + 2 * (s * s)) + 8 * (8 * a * a + 2 * a * r + 2 * (8 * b * b + 2 * b * s)) := by
    rw [hp, sx, sy]; lib_nat
  unfold chi8
  rw [e, md_add_mul (by decide)]
  have hs := allB_spec _ _ (allB_spec _ _ chkNorm_true r rx) s ry
  intro hm
  rw [hm, ieq_self] at hs
  exact Bool.noConfusion hs

theorem inert8 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi8 p = -1) :
    ∀ x y : Int, IDv (p : Int) (N0 (1 + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have hnr : ∀ t : Int, ¬ IDv (p : Int) (t * t + 2) := fun t ⟨b, hb⟩ => by
    obtain ⟨tn, a, ha⟩ := res_nat hp0 t
    have ht : IDv (p : Int) ((tn : Int) * tn + 2) := ⟨b + a * ((tn : Int) + t), by
      have e : (tn : Int) * tn + 2 = (t * t + 2) + ((tn : Int) - t) * ((tn : Int) + t) := by lib_int
      rw [e, hb, ha]; lib_int⟩
    obtain ⟨u, v, huv⟩ := pi_of_root2 hP tn ht
    exact norm8 huv hc
  exact inert2 hP hnr

theorem ndvd8 {p : Nat} (hP : LibPrimePow.Prime p) (h2 : ¬ p ∣ 2) : ¬ p ∣ 4 * 2 := fun hd => by
  have hd' : p ∣ 2 * (2 * 2) := hd
  cases euclid_prime hP.2 hd' with
  | inl a => exact h2 a
  | inr a => cases euclid_prime hP.2 a with
    | inl b => exact h2 b
    | inr b => exact h2 b

/-- p = 2h + 1 with h = m + 1, χ₋₈(p) = 1 ⇒ h ≡ 0, 1 (mod 4). -/
theorem h_mod4 (m : Nat) (hc : chi8 (LibEulerCrit.k m + 1) = 1) :
    (∃ b, m + 1 = 4 * b) ∨ (∃ b, m + 1 = 4 * b + 1) := by
  have s := spec 4 (m + 1)
  have hr := md_lt (n := 4) (by decide) (m + 1)
  generalize dv 4 (m + 1) = q at s
  generalize md 4 (m + 1) = r at s hr
  have e : LibEulerCrit.k m + 1 = (2 * r + 1) + 8 * q := by
    show 2 * (m + 1) + 1 = _; rw [s]; lib_nat
  unfold chi8 at hc
  rw [e, md_add_mul (by decide)] at hc
  match r, hr with
  | 0, _ => exact Or.inl ⟨q, by rw [s]; try lib_nat⟩
  | 1, _ => exact Or.inr ⟨q, by rw [s]; try lib_nat⟩
  | 2, _ => exact absurd hc (by decide)
  | 3, _ => exact absurd hc (by decide)
  | r + 4, hr => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)))) (Nat.not_lt_zero r)

theorem split8 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi8 p = 1) :
    (∃ u v : Int, N0 (1 + 1) u v = (p : Int)) ∧ ¬ p ∣ 4 * 2 := by
  have h2 : ¬ p ∣ 2 := fun hd2 => by
    have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
    cases p2.2 p hd2 with
    | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
    | inr e => rw [e] at hc; exact absurd hc (by decide)
  obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP h2
  have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
  obtain ⟨t, ht⟩ := LibRoot2.root2 m hp1 (h_mod4 m (hm ▸ hc))
  rw [← hm] at ht
  obtain ⟨u, v, huv⟩ := pi_of_root2 hP t ht
  exact ⟨⟨u, v, huv⟩, ndvd8 hP h2⟩

theorem prime_data (p : Nat) (hP : LibPrimePow.Prime p) :
    (chi8 p = 1 ∧ (∃ u v : Int, N0 (1 + 1) u v = (p : Int)) ∧ ¬ p ∣ 4 * (1 + 1))
      ∨ (chi8 p = -1 ∧ ∀ x y : Int, IDv (p : Int) (N0 (1 + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
      ∨ (chi8 p = 0 ∧ ∃ u v : Int, N0 (1 + 1) u v = (p : Int) ∧
          ∀ x y : Int, IDv (p : Int) (N0 (1 + 1) x y) → piB (1 + 1) u v p x y = true) := by
  rcases chi8_cases p with hc | hc | ⟨hc, hd⟩
  · exact Or.inl ⟨hc, split8 hP hc⟩
  · exact Or.inr (Or.inl ⟨hc, inert8 hP hc⟩)
  · have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
    have e : p = 2 := by
      cases hP.2 2 hd with
      | inl e => exact absurd e (by decide)
      | inr e => exact e.symm
    subst e
    exact Or.inr (Or.inr ⟨hc, 0, 1, rfl, LibNormP0E.ram_dvd2⟩)

set_option maxRecDepth 100000 in
theorem RH_one : RH 1 1 = 1 := by decide

theorem theta8_half {n : Nat} (hn : 0 < n) :
    (RH 1 n : Int) = LibEisGen.e LibInt.intR chi8 (LibDivFun.one1 LibInt.intR) n :=
  theta_eis 1 chi8 chi8_cmult prime_data RH_one hn

/-- **Theta series of x² + 2y².** n > 0 ⇒ #{x² + 2y² = n} = 2 Σ_{d ∣ n} χ₋₈(d). -/
theorem theta8 {n : Nat} (hn : 0 < n) :
    (RZ 1 n : Int) = 2 * LibEisGen.e LibInt.intR chi8 (LibDivFun.one1 LibInt.intR) n := by
  rw [RZ_eq_RH 1 hn, LibTwoSqJacobi.cast_add, theta8_half hn]; lib_int

end LibTheta8

#print axioms LibTheta8.chi8_cmult
#print axioms LibTheta8.chi8_cases
#print axioms LibTheta8.norm8
#print axioms LibTheta8.inert8
#print axioms LibTheta8.split8
#print axioms LibTheta8.prime_data
#print axioms LibTheta8.RH_one
#print axioms LibTheta8.theta8

#print axioms LibTheta8.chkMul_true
#print axioms LibTheta8.F8_mul
#print axioms LibTheta8.chi8_mul
#print axioms LibTheta8.chkCases_true
#print axioms LibTheta8.chkNorm_true
#print axioms LibTheta8.ndvd8
#print axioms LibTheta8.h_mod4
#print axioms LibTheta8.theta8_half
