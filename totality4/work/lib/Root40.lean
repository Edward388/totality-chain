/-
  lib/Root40.lean — T46 shared library (G1559d, discriminant −40): the character χ₋₄₀, roots of t² + 10, and inert primes
  (g₁ = x² + 10y² = gd1 5, g₂ = 2x² + 5y² = gd2 5).

    chi40          χ₋₄₀ (mod 40): 1 at 1, 7, 9, 11, 13, 19, 23, 37; −1 at 3, 17, 21, 27, 29, 31, 33, 39; 0 otherwise
    chi40_cmult    completely multiplicative
    legB_5         (5/p) = (p/5)                                       (quadratic reciprocity, 5 ≡ 1 mod 4)
    sq_neg10       χ₋₄₀(p) = 1 ⇒ ∃ x, p ∣ x² + 10                      ((−10/p) = (−2/p)(5/p), Root24.legB_m2)
    split40        χ₋₄₀(p) = 1 ⇒ p = g₁(u, v) or p = g₂(u, v)
    no_root40      χ₋₄₀(p) = −1 ⇒ p ∤ t² + 10                           (genus tables Comp40; p = 3 directly)
    inert40_g1/g2  χ₋₄₀(p) = −1, p ∣ g(x, y) ⇒ p ∣ x, p ∣ y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split40
import lib.Root24

namespace LibRoot40
open LibMod LibGcd LibIntBox LibNormPiA LibChi11 LibPairDiag LibComp40 LibEulerCrit LibZp LibRing

def F40 : Nat → Int
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 1
  | 10 => 0 | 11 => 1 | 12 => 0 | 13 => 1 | 14 => 0 | 15 => 0 | 16 => 0 | 17 => -1 | 18 => 0 | 19 => 1
  | 20 => 0 | 21 => -1 | 22 => 0 | 23 => 1 | 24 => 0 | 25 => 0 | 26 => 0 | 27 => -1 | 28 => 0 | 29 => -1
  | 30 => 0 | 31 => -1 | 32 => 0 | 33 => -1 | 34 => 0 | 35 => 0 | 36 => 0 | 37 => 1 | 38 => 0 | 39 => -1
  | _ + 40 => 0

def chi40 (n : Nat) : Int := F40 (md 40 n)

def chkMul : Bool := allB 40 (fun u => allB 40 (fun v => ieq (F40 (md 40 (u * v))) (F40 u * F40 v)))

set_option maxRecDepth 100000 in
theorem chkMul_true : chkMul = true := by decide

theorem chi40_mul (x y : Nat) : chi40 (x * y) = chi40 x * chi40 y := by
  unfold chi40
  rw [md_mul (n := 40) (by decide) x y]
  exact eq_of_ieq (allB_spec _ _ (allB_spec _ _ chkMul_true _ (md_lt (n := 40) (by decide) x)) _ (md_lt (n := 40) (by decide) y))

theorem chi40_cmult : LibDirTwist.CMult LibInt.intR chi40 := ⟨rfl, chi40_mul⟩

def chkZ : Bool := allB 40 (fun r => !(Nat.beq (md 2 r) 0 || Nat.beq (md 5 r) 0) || ieq (F40 r) 0)
def chkP : Bool := allB 40 (fun r => !(ieq (F40 r) (-1)) || !(inL r 1 9 11 19 || inL r 7 13 23 37))
def chkQ : Bool := allB 40 (fun r => !(ieq (F40 r) 1) ||
  ((Nat.beq (md 8 r) 1 || Nat.beq (md 8 r) 3) == QRChain.legB 5 (md 5 r)))

set_option maxRecDepth 100000 in
theorem chkZ_true : chkZ = true := by decide
set_option maxRecDepth 100000 in
theorem chkP_true : chkP = true := by decide
set_option maxRecDepth 100000 in
theorem chkQ_true : chkQ = true := by decide

theorem prime_to_10 {n : Nat} (hc : chi40 n ≠ 0) : ¬ 2 ∣ n ∧ ¬ 5 ∣ n := by
  have t := allB_spec _ _ chkZ_true (md 40 n) (md_lt (by decide) n)
  rcases LibRoot20.or2 t with h | h
  · have h' := LibRoot20.not_true h
    constructor
    · intro hd
      have e : md 2 (md 40 n) = 0 := by rw [← md2_of_md40]; exact md_zero_of_dvd (by decide) hd
      rw [e] at h'; exact Bool.noConfusion h'
    · intro hd
      have e : md 5 (md 40 n) = 0 := by rw [← md5_of_md40]; exact md_zero_of_dvd (by decide) hd
      rw [e] at h'
      cases hb : Nat.beq (md 2 (md 40 n)) 0 <;> rw [hb] at h' <;> exact Bool.noConfusion h'
  · exact absurd (LibTheta11.ieq_eq h) hc

theorem md8_of_md40 (p : Nat) : md 8 p = md 8 (md 40 p) := by
  have s := spec 40 p
  have e : p = md 40 p + 8 * (5 * dv 40 p) := by
    have : md 40 p + 8 * (5 * dv 40 p) = 40 * dv 40 p + md 40 p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul (by decide) _ _

variable (m : Nat)

/-- Quadratic reciprocity with q = 5. -/
theorem legB_5 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 5) :
    QRChain.legB (k m + 1) 5 = QRChain.legB 5 (md 5 (k m + 1)) := by
  have ek : k m + 1 = (m + 1) + (m + 1) + 1 := by show 2 * (m + 1) + 1 = _; lib_nat
  have hP : FTAChain.Pr ((m + 1) + (m + 1) + 1) := by
    rw [← ek]; exact LibLLNum.pr_of_prime1 (k m) (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hQ : FTAChain.Pr (2 + 2 + 1) := LibFTAB.pr_of_isPrimeB (by decide)
  have hne' : m + 1 ≠ 2 := fun e => hne (by rw [ek, e])
  have q := QRChain.qr_law (m + 1) 2 hP hQ hne'
  rw [show (m + 1) * 2 = (m + 1) + (m + 1) by lib_nat, LibQR5.par_double, ← ek, show 2 + 2 + 1 = 5 from rfl] at q
  rw [LibRoot24.bx_solve q, ← LibRoot20.leg5_md]
  cases QRChain.legB 5 (k m + 1) <;> rfl

theorem sq_neg10 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 5) (hc : chi40 (k m + 1) = 1) :
    ∃ x : Nat, IDv ((k m + 1 : Nat) : Int) ((x : Int) * x + 10) := by
  have hl := LibLegMul.legB_mul m hp (LibRoot24.mk_m2_ne' m hp) (LibRoot20.mk5_ne m hne)
  rw [LibRoot24.legB_m2 m hp, legB_5 m hp hne, md8_of_md40, md5_of_md40] at hl
  have t := allB_spec _ _ chkQ_true (md 40 (k m + 1)) (md_lt (by decide) _)
  have hi : ieq (F40 (md 40 (k m + 1))) 1 = true := by
    have : F40 (md 40 (k m + 1)) = 1 := hc
    rw [this]; exact ieq_self 1
  rw [hi] at t
  have ht : QRChain.legB (k m + 1) (k m * 2 * 5) = true := by
    rw [hl]; exact t
  obtain ⟨x, hx⟩ := (QRChain.legB_iff (k m) (k m * 2 * 5)).1 ht
  rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at hx
  obtain ⟨c, hc'⟩ := LibThue.idv_of_md hx
  refine ⟨x, c + 10, ?_⟩
  have e1 : ((k m * 2 * 5 : Nat) : Int) = ((k m : Nat) : Int) * 10 := by
    show ((k m : Nat) : Int) * 2 * 5 = _; lib_int
  have e2 : ((k m + 1 : Nat) : Int) = ((k m : Nat) : Int) + 1 := rfl
  have e3 : ((x * x : Nat) : Int) = (x : Int) * x := rfl
  rw [e1, e3] at hc'
  rw [e2] at hc' ⊢
  have : (x : Int) * x = ((k m : Nat) : Int) * 10 + (((k m : Nat) : Int) + 1) * c := by
    rw [← hc']; lib_int
  rw [this]; lib_int

theorem prime3 {p : Nat} (hP : LibPrimePow.Prime p) (hd : 3 ∣ p) : p = 3 := by
  cases hP.2 3 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact e.symm

theorem not3 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi40 p = 1) : ¬ 3 ∣ p := fun hd => by
  rw [prime3 hP hd] at hc; exact absurd hc (by decide)

theorem split40 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi40 p = 1) :
    ∃ u v : Int, gd1 5 u v = (p : Int) ∨ gd2 5 u v = (p : Int) := by
  have h25 := prime_to_10 (n := p) (by rw [hc]; decide)
  obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP (LibRoot20.ndvd2 hP h25.1)
  have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
  have hne : k m + 1 ≠ 5 := fun e => h25.2 (by rw [hm, e]; exact ⟨1, rfl⟩)
  obtain ⟨t, ht⟩ := sq_neg10 m hp1 hne (hm ▸ hc)
  rw [← hm] at ht
  exact LibSplit40.rep_of_root40 hP (not3 hP hc) t ht

theorem no_root40 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi40 p = -1) : ∀ t : Int, ¬ IDv (p : Int) (t * t + 10) := by
  intro t ⟨b, hb⟩
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have h25 := prime_to_10 (n := p) (by rw [hc]; decide)
  cases hb3 : Nat.beq (md 3 p) 0 with
  | true =>
    have h3 : 3 ∣ p := dvd_of_md_zero (Nat.eq_of_beq_eq_true hb3)
    have e := prime3 hP h3
    subst e
    have h' : IDv ((3 : Nat) : Int) (t * t + 1 * 1) := ⟨b - 3, by
      have e1 : t * t + 1 * 1 = (t * t + 10) - 9 := by lib_int
      rw [e1, hb, LibGenus20.c3]; lib_int⟩
    obtain ⟨_, h1⟩ := LibSplit40.three_sq h'
    have := idv_natAbs h1
    exact absurd (LibGcd.dvd_one' this) (by decide)
  | false =>
    have h3 : ¬ 3 ∣ p := fun hd => by
      rw [md_zero_of_dvd (by decide) hd, LibMod.beq_self] at hb3; exact Bool.noConfusion hb3
    obtain ⟨tn, a, ha⟩ := res_nat hp0 t
    have ht : IDv (p : Int) ((tn : Int) * tn + 10) := ⟨b + a * ((tn : Int) + t), by
      have e : (tn : Int) * tn + 10 = (t * t + 10) + ((tn : Int) - t) * ((tn : Int) + t) := by lib_int
      rw [e, hb, ha]; lib_int⟩
    have hres : (inL (md 40 p) 1 9 11 19 || inL (md 40 p) 7 13 23 37) = true := by
      obtain ⟨u, v, h | h⟩ := LibSplit40.rep_of_root40 hP h3 tn ht
      · rw [gen1 h h25.1 h25.2]; rfl
      · rw [gen2 h h25.1 h25.2]; cases inL (md 40 p) 1 9 11 19 <;> rfl
    have t2 := allB_spec _ _ chkP_true (md 40 p) (md_lt (by decide) p)
    have hi : ieq (F40 (md 40 p)) (-1) = true := by
      have : F40 (md 40 p) = -1 := hc
      rw [this]; exact ieq_self (-1)
    rw [hi] at t2
    have t3 := LibRoot20.not_true t2
    rw [hres] at t3; exact Bool.noConfusion t3

theorem inert40_g1 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi40 p = -1) :
    ∀ x y : Int, IDv (p : Int) (gd1 5 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
    cases e : dB p y
    · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
    · exact Or.inl (dB_true e)) with
  | inl hy =>
    have hx2 : IDv (p : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN hy 1 (-(10 * y)))
      (by unfold gd1; lib_int)
    exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
  | inr hy =>
    exfalso
    obtain ⟨w, hw⟩ := inv_mod hP.2 hy
    exact no_root40 hP hc (w * x) (LibNormPiC.idv_eq (idv_lin (LibNormPiC.idv_mul_l (w * w) hN) hw 1 (-(10 * (1 + w * y))))
      (by unfold gd1; lib_int))

theorem inert40_g2 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi40 p = -1) :
    ∀ x y : Int, IDv (p : Int) (gd2 5 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have h25 := prime_to_10 (n := p) (by rw [hc]; decide)
  have h1 : IDv (p : Int) (gd1 5 (2 * x) y) := LibNormPiC.idv_eq (LibNormPiC.idv_mul_l 2 hN) (by unfold gd1 gd2; lib_int)
  obtain ⟨h2x, hy⟩ := inert40_g1 hP hc _ _ h1
  cases euclid_int hP.2 (show IDv (p : Int) (2 * x) from h2x) with
  | inl h => exact absurd (idv_natAbs h) (LibRoot20.ndvd2 hP h25.1)
  | inr h => exact ⟨h, hy⟩

end LibRoot40

#print axioms LibRoot40.chi40_cmult
#print axioms LibRoot40.legB_5
#print axioms LibRoot40.sq_neg10
#print axioms LibRoot40.split40
#print axioms LibRoot40.no_root40
#print axioms LibRoot40.inert40_g1
#print axioms LibRoot40.inert40_g2

#print axioms LibRoot40.chkMul_true
#print axioms LibRoot40.chi40_mul
#print axioms LibRoot40.chkZ_true
#print axioms LibRoot40.chkP_true
#print axioms LibRoot40.chkQ_true
#print axioms LibRoot40.prime_to_10
#print axioms LibRoot40.md8_of_md40
#print axioms LibRoot40.prime3
#print axioms LibRoot40.not3
