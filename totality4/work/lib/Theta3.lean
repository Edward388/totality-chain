/-
  lib/Theta3.lean — T46 shared library (G1519c): the theta series of x² + xy + y² is an Eisenstein series.

    leg3_of_chi    χ₋₃(p) = 1 ⇒ p is a square mod 3
    leg_p3         p = 2(m+1)+1 prime ≠ 3, χ₋₃(p) = 1 ⇒ (3/p) = (−1/p)          (quadratic reciprocity)
    root3          … ⇒ ∃ t, p ∣ t² + t + 1
    chi3_cases     χ₋₃(n) ∈ {1, −1, 0}, χ₋₃(n) = 0 ⇒ 3 ∣ n
    prime_data     every prime is split (χ = 1), inert (χ = −1) or ramified (p = 3 = N(1, 1))
    RH_one         RH 0 1 = 3      (six units)
    theta3_half    n > 0 ⇒ RH(n) = 3 Σ_{d ∣ n} χ₋₃(d)                           (HeckeScale.eis_scale)
    theta3         n > 0 ⇒ #{(x, y) ∈ ℤ² : x² + xy + y² = n} = 6 Σ_{d ∣ n} χ₋₃(d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Split3
import lib.Theta11
import lib.HeckeScale

namespace LibTheta3
open LibMod LibGcd LibEulerCrit LibZp LibIntBox LibNormPiA LibNormPiB LibNormPiF LibChi11 LibSplit3

def chkLeg : Bool := allB 3 (fun r => !(ieq (F3 r) 1) || QRChain.legB 3 r)

theorem chkLeg_true : chkLeg = true := by decide

theorem leg3_of_chi {p : Nat} (hc : chi3 p = 1) : QRChain.legB 3 p = true := by
  have hr : md 3 p < 3 := md_lt (by decide) p
  have hrem : FTAChain.rem 3 p = FTAChain.rem 3 (md 3 p) := by
    rw [show (3 : Nat) = 2 + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, md_md (Nat.succ_pos 2)]
  have e : QRChain.legB 3 p = QRChain.legB 3 (md 3 p) := LibQR11.sqS_congr 3 p (md 3 p) hrem 3
  rw [e]
  have t := allB_spec 3 _ chkLeg_true (md 3 p) hr
  have hi : ieq (F3 (md 3 p)) 1 = true := by
    have : F3 (md 3 p) = 1 := hc
    rw [this]; exact ieq_self 1
  rw [hi] at t
  exact t

variable (m : Nat)

theorem leg_p3 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 3) (hc : chi3 (k m + 1) = 1) :
    QRChain.legB (k m + 1) 3 = !QRChain.par (m + 1) := by
  have ek : k m + 1 = (m + 1) + (m + 1) + 1 := by show 2 * (m + 1) + 1 = _; lib_nat
  have hP : FTAChain.Pr ((m + 1) + (m + 1) + 1) := by
    rw [← ek]; exact LibLLNum.pr_of_prime1 (k m) (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hQ : FTAChain.Pr (1 + 1 + 1) := LibFTAB.pr_of_isPrimeB (by decide)
  have hne' : m + 1 ≠ 1 := fun e => hne (by rw [ek, e])
  have q := QRChain.qr_law (m + 1) 1 hP hQ hne'
  have h3 : QRChain.legB (1 + 1 + 1) ((m + 1) + (m + 1) + 1) = true := by
    rw [← ek]; exact leg3_of_chi hc
  rw [h3, show (m + 1) * 1 = m + 1 by lib_nat] at q
  have q' : QRChain.bx true (QRChain.legB ((m + 1) + (m + 1) + 1) (1 + 1 + 1)) = QRChain.par (m + 1) := by
    cases hb : QRChain.legB ((m + 1) + (m + 1) + 1) (1 + 1 + 1) <;> rw [hb] at q <;> exact q
  rw [LibQR11.bx_true] at q'
  rw [ek, ← q', LibQR11.not_not']

theorem mk3_ne (hne : k m + 1 ≠ 3) : mk (k m) 3 ≠ (znR (k m)).zero := fun e => by
  have h1 := congrArg Subtype.val e
  have h2 : md (k m + 1) 0 = 0 := md_of_lt (pos (k m)) (pos (k m))
  have h0 : md (k m + 1) 3 = 0 := by rw [← h2]; exact h1
  have hd : k m + 1 ∣ 3 := dvd_of_md_zero h0
  have p3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases p3.2 _ hd with
  | inl e1 => exact Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e1)
  | inr e1 => exact hne e1

theorem sq_neg3 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 3) (hc : chi3 (k m + 1) = 1) :
    ∃ x : Nat, IDv ((k m + 1 : Nat) : Int) ((x : Int) * x + 3) := by
  have hl := LibLegMul.legB_mul m hp (LibLegNeg.mk_ne m) (mk3_ne m hne)
  rw [LibLegNeg.legB_neg_one m hp, leg_p3 m hp hne hc] at hl
  have ht : QRChain.legB (k m + 1) (k m * 3) = true := by
    rw [hl]; cases QRChain.par (m + 1) <;> rfl
  obtain ⟨x, hx⟩ := (QRChain.legB_iff (k m) (k m * 3)).1 ht
  rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at hx
  obtain ⟨c, hc'⟩ := LibThue.idv_of_md hx
  refine ⟨x, c + 3, ?_⟩
  have e1 : ((k m * 3 : Nat) : Int) = ((k m : Nat) : Int) * 3 := rfl
  have e2 : ((k m + 1 : Nat) : Int) = ((k m : Nat) : Int) + 1 := rfl
  have e3 : ((x * x : Nat) : Int) = (x : Int) * x := rfl
  rw [e1, e3] at hc'
  rw [e2] at hc' ⊢
  have : (x : Int) * x = ((k m : Nat) : Int) * 3 + (((k m : Nat) : Int) + 1) * c := by
    rw [← hc']; lib_int
  rw [this]; lib_int

theorem root3 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 3) (hc : chi3 (k m + 1) = 1) :
    ∃ t : Nat, IDv ((k m + 1 : Nat) : Int) ((t : Int) * t + t + 1) := by
  obtain ⟨x, c, hx⟩ := sq_neg3 m hp hne hc
  have hodd : ∃ j, k m + 1 = 2 * j + 1 := ⟨m + 1, rfl⟩
  have h1 : k m + 1 ≠ 1 := fun e => Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e)
  have h2 : k m + 1 ≠ 2 := fun e => Nat.noConfusion (show 2 * m + 1 = 0 from Nat.succ.inj (Nat.succ.inj (by
    show 2 * (m + 1) + 1 = 2; exact e)))
  have hN : ∃ T : Int, IDv ((k m + 1 : Nat) : Int) (T * T + T + 1) := by
    obtain ⟨T, hT | hT⟩ := LibQR11.odd_rep (k m + 1) hodd x
    · refine ⟨T, LibQR11.four_dvd hp h1 h2 (d := c) ?_⟩
      have : 4 * (T * T + T + 1) = (2 * T + 1) * (2 * T + 1) + 3 := by lib_int
      rw [this, hT]; exact hx
    · refine ⟨T, LibQR11.four_dvd hp h1 h2 (d := c + 2 * x + ((k m + 1 : Nat) : Int)) ?_⟩
      have : 4 * (T * T + T + 1) = (2 * T + 1) * (2 * T + 1) + 3 := by lib_int
      rw [this, hT]
      have e : (x + ((k m + 1 : Nat) : Int)) * (x + ((k m + 1 : Nat) : Int)) + 3
          = (x * x + 3) + ((k m + 1 : Nat) : Int) * (2 * x + ((k m + 1 : Nat) : Int)) := by lib_int
      rw [e, hx]; lib_int
  obtain ⟨T, a, ha⟩ := hN
  obtain ⟨tn, b, hb⟩ := res_nat (pos (k m)) T
  refine ⟨tn, a + b * ((tn : Int) + T + 1), ?_⟩
  have e : (tn : Int) * tn + tn + 1 = (T * T + T + 1) + ((tn : Int) - T) * ((tn : Int) + T + 1) := by lib_int
  rw [e, ha, hb]; lib_int

def chkCases : Bool := allB 3 (fun r => ieq (F3 r) 1 || ieq (F3 r) (-1) || (ieq (F3 r) 0 && Nat.beq r 0))

theorem chkCases_true : chkCases = true := by decide

theorem chi3_cases (n : Nat) : chi3 n = 1 ∨ chi3 n = -1 ∨ (chi3 n = 0 ∧ 3 ∣ n) := by
  have hr : md 3 n < 3 := md_lt (by decide) n
  have t := allB_spec 3 _ chkCases_true (md 3 n) hr
  rcases LibTheta11.or3 t with h | h | h
  · exact Or.inl (ieq_eq h)
  · exact Or.inr (Or.inl (ieq_eq h))
  · obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split h
    exact Or.inr (Or.inr ⟨ieq_eq h1, dvd_of_md_zero (Nat.eq_of_beq_eq_true h2)⟩)

theorem p3_eq {p : Nat} (hP : LibPrimePow.Prime p) (h : 3 ∣ p) : p = 3 := by
  cases hP.2 3 h with
  | inl e => exact absurd e (by decide)
  | inr e => exact e.symm

theorem ndvd3 {p : Nat} (hP : LibPrimePow.Prime p) (hne : p ≠ 3) : ¬ p ∣ 3 := fun hd => by
  have p3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases p3.2 p hd with
  | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
  | inr e => exact hne e

theorem n3_2 : ¬ 3 ∣ 2 := fun hd => by
  have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases p2.2 3 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)

theorem prime_data (p : Nat) (hP : LibPrimePow.Prime p) :
    (chi3 p = 1 ∧ (∃ u v : Int, Nf (0 + 1) u v = (p : Int)) ∧ ¬ p ∣ 4 * 0 + 3)
      ∨ (chi3 p = -1 ∧ ∀ x y : Int, IDv (p : Int) (Nf (0 + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
      ∨ (chi3 p = 0 ∧ (∃ u v : Int, Nf (0 + 1) u v = (p : Int)) ∧ ¬ p ∣ 2 ∧ p ∣ 4 * 0 + 3) := by
  rcases chi3_cases p with hc | hc | ⟨hc, hd⟩
  · have hne : p ≠ 3 := fun e => by rw [e] at hc; exact absurd hc (by decide)
    have h2 : ¬ p ∣ 2 := fun hd2 => by
      have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
      cases p2.2 p hd2 with
      | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
      | inr e => rw [e] at hc; exact absurd hc (by decide)
    obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP h2
    have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
    obtain ⟨t, ht⟩ := root3 m hp1 (hm ▸ hne) (hm ▸ hc)
    rw [← hm] at ht
    exact Or.inl ⟨hc, pi_of_root3 hP h2 t ht, ndvd3 hP hne⟩
  · exact Or.inr (Or.inl ⟨hc, inert3 hP hc⟩)
  · have e := p3_eq hP hd
    subst e
    exact Or.inr (Or.inr ⟨hc, ⟨1, 1, rfl⟩, n3_2, ⟨1, rfl⟩⟩)

theorem RH_one : RH 0 1 = 3 := by decide

theorem theta3_half {n : Nat} (hn : 0 < n) :
    (RH 0 n : Int) = 3 * LibEisGen.e LibInt.intR chi3 (LibDivFun.one1 LibInt.intR) n := by
  have h := LibHeckeScale.eis_scale LibInt.intR chi3 (LibDivFun.one1 LibInt.intR) chi3_cmult
    (LibEisBridge.one1_cmult LibInt.intR) (fun n => (RH 0 n : Int)) (RH_eig 0 chi3 prime_data) hn
  have h1 : ((RH 0 1 : Nat) : Int) = 3 := by rw [RH_one]; rfl
  rw [h1] at h
  exact h

theorem theta3 {n : Nat} (hn : 0 < n) :
    (RZ 0 n : Int) = 6 * LibEisGen.e LibInt.intR chi3 (LibDivFun.one1 LibInt.intR) n := by
  rw [RZ_eq_RH 0 hn, LibTwoSqJacobi.cast_add, theta3_half hn]; lib_int

end LibTheta3

#print axioms LibTheta3.leg3_of_chi
#print axioms LibTheta3.leg_p3
#print axioms LibTheta3.mk3_ne
#print axioms LibTheta3.sq_neg3
#print axioms LibTheta3.root3
#print axioms LibTheta3.chi3_cases
#print axioms LibTheta3.prime_data
#print axioms LibTheta3.RH_one
#print axioms LibTheta3.theta3_half
#print axioms LibTheta3.theta3

#print axioms LibTheta3.chkLeg_true
#print axioms LibTheta3.chkCases_true
#print axioms LibTheta3.p3_eq
#print axioms LibTheta3.ndvd3
#print axioms LibTheta3.n3_2
