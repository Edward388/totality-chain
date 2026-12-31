/-
  lib/QR11.lean — T46 shared library (G1520d): split primes of Q(√−11) have a root of t² + t + 3.

    sqS_congr      sqS m a n depends on a only through rem m a
    leg11_of_chi   χ₋₁₁(p) = 1 ⇒ p is a square mod 11          (finite table)
    par_five       par (5 n) = par n
    leg_p11        p = 2(m+1)+1 prime ≠ 11, χ₋₁₁(p) = 1 ⇒ 11 is a square mod p ⇔ (−1/p)   (quadratic reciprocity)
    sq_neg11       … ⇒ ∃ x, p ∣ x² + 11
    root11         … ⇒ ∃ t : Nat, p ∣ t² + t + 3                (odd representative s = 2t + 1, 4(t² + t + 3) = s² + 11)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Chi11
import lib.LegNegOne
import lib.LLNum
import lib.QR5

namespace LibQR11
open LibMod LibGcd LibEulerCrit LibZp LibChi11 LibNormPiA

theorem sqS_congr (m a b : Nat) (h : FTAChain.rem m a = FTAChain.rem m b) :
    ∀ n, QRChain.sqS m a n = QRChain.sqS m b n
  | 0 => by show Nat.beq _ (FTAChain.rem m a) = Nat.beq _ (FTAChain.rem m b); rw [h]
  | n + 1 => by
    show (QRChain.sqS m a n || Nat.beq _ (FTAChain.rem m a)) = (QRChain.sqS m b n || Nat.beq _ (FTAChain.rem m b))
    rw [sqS_congr m a b h n, h]

def chkLeg : Bool := allB 11 (fun r => !(LibIntBox.ieq (F11 r) 1) || QRChain.legB 11 r)

set_option maxRecDepth 100000 in
theorem chkLeg_true : chkLeg = true := by decide

theorem leg11_of_chi {p : Nat} (hc : chi11 p = 1) : QRChain.legB 11 p = true := by
  have hr : md 11 p < 11 := md_lt (by decide) p
  have hrem : FTAChain.rem 11 p = FTAChain.rem 11 (md 11 p) := by
    rw [show (11 : Nat) = 10 + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, md_md (Nat.succ_pos 10)]
  have e : QRChain.legB 11 p = QRChain.legB 11 (md 11 p) := sqS_congr 11 p (md 11 p) hrem 11
  rw [e]
  have t := allB_spec 11 _ chkLeg_true (md 11 p) hr
  have hi : LibIntBox.ieq (F11 (md 11 p)) 1 = true := by
    have : F11 (md 11 p) = 1 := hc
    rw [this]; exact LibIntBox.ieq_self 1
  rw [hi] at t
  exact t

theorem par_five (n : Nat) : QRChain.par (5 * n) = QRChain.par n := by
  rw [show 5 * n = (n + n + (n + n)) + n by lib_nat, QRChain.par_add,
    show n + n + (n + n) = (n + n) + (n + n) from rfl, LibQR5.par_double]
  rfl

theorem bx_true (b : Bool) : QRChain.bx true b = !b := rfl

theorem not_not' (b : Bool) : (!(!b)) = b := by cases b <;> rfl

variable (m : Nat)

theorem leg_p11 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 11) (hc : chi11 (k m + 1) = 1) :
    QRChain.legB (k m + 1) 11 = !QRChain.par (m + 1) := by
  have ek : k m + 1 = (m + 1) + (m + 1) + 1 := by show 2 * (m + 1) + 1 = _; lib_nat
  have hP : FTAChain.Pr ((m + 1) + (m + 1) + 1) := by
    rw [← ek]; exact LibLLNum.pr_of_prime1 (k m) (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hQ : FTAChain.Pr (5 + 5 + 1) := LibFTAB.pr_of_isPrimeB (by decide)
  have hne' : m + 1 ≠ 5 := fun e => hne (by rw [ek, e])
  have q := QRChain.qr_law (m + 1) 5 hP hQ hne'
  have h11 : QRChain.legB (5 + 5 + 1) ((m + 1) + (m + 1) + 1) = true := by
    rw [← ek]; exact leg11_of_chi hc
  rw [h11, show (m + 1) * 5 = 5 * (m + 1) by lib_nat, par_five] at q
  have q' : QRChain.bx true (QRChain.legB ((m + 1) + (m + 1) + 1) (5 + 5 + 1)) = QRChain.par (m + 1) := by
    cases hb : QRChain.legB ((m + 1) + (m + 1) + 1) (5 + 5 + 1) <;> rw [hb] at q <;> exact q
  rw [bx_true] at q'
  rw [ek, ← q', not_not']

theorem mk11_ne (hne : k m + 1 ≠ 11) : mk (k m) 11 ≠ (znR (k m)).zero := fun e => by
  have h1 := congrArg Subtype.val e
  have h2 : md (k m + 1) 0 = 0 := md_of_lt (pos (k m)) (pos (k m))
  have h0 : md (k m + 1) 11 = 0 := by rw [← h2]; exact h1
  have hd : k m + 1 ∣ 11 := dvd_of_md_zero h0
  have p11 : LibPrimePow.Prime 11 := LibPrimeB.prime_of_isPrimeB (by decide)
  cases p11.2 _ hd with
  | inl e1 => exact Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e1)
  | inr e1 => exact hne e1

theorem sq_neg11 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 11) (hc : chi11 (k m + 1) = 1) :
    ∃ x : Nat, IDv ((k m + 1 : Nat) : Int) ((x : Int) * x + 11) := by
  have hl := LibLegMul.legB_mul m hp (LibLegNeg.mk_ne m) (mk11_ne m hne)
  rw [LibLegNeg.legB_neg_one m hp, leg_p11 m hp hne hc] at hl
  have ht : QRChain.legB (k m + 1) (k m * 11) = true := by
    rw [hl]; cases QRChain.par (m + 1) <;> rfl
  obtain ⟨x, hx⟩ := (QRChain.legB_iff (k m) (k m * 11)).1 ht
  rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at hx
  obtain ⟨c, hc'⟩ := LibThue.idv_of_md hx
  refine ⟨x, c + 11, ?_⟩
  have e1 : ((k m * 11 : Nat) : Int) = ((k m : Nat) : Int) * 11 := rfl
  have e2 : ((k m + 1 : Nat) : Int) = ((k m : Nat) : Int) + 1 := rfl
  have e3 : ((x * x : Nat) : Int) = (x : Int) * x := rfl
  rw [e1, e3] at hc'
  rw [e2] at hc' ⊢
  have : (x : Int) * x = ((k m : Nat) : Int) * 11 + (((k m : Nat) : Int) + 1) * c := by
    rw [← hc']; lib_int
  rw [this]; lib_int

theorem odd_rep (P : Nat) (hP : ∃ j, P = 2 * j + 1) (x : Int) :
    ∃ T : Int, (2 * T + 1 = x ∨ 2 * T + 1 = x + (P : Int)) := by
  obtain ⟨j, hj⟩ := hP
  obtain ⟨T, hT | hT⟩ := LibSplit11.int_parity x
  · refine ⟨T + (j : Int), Or.inr ?_⟩
    rw [hT, hj]; show _ = 2 * T + ((2 * j + 1 : Nat) : Int)
    show _ = 2 * T + (2 * (j : Int) + 1); lib_int
  · exact ⟨T, Or.inl hT.symm⟩

theorem four_dvd {P : Nat} (hP : ∀ d, d ∣ P → d = 1 ∨ d = P) (h1 : P ≠ 1) (h2 : P ≠ 2) {N d : Int}
    (h : 4 * N = (P : Int) * d) : IDv (P : Int) N := by
  have h4 : IDv (P : Int) (4 * N) := ⟨d, h⟩
  cases euclid_int hP h4 with
  | inr hn => exact hn
  | inl h4' =>
    have hd4 : P ∣ 2 * 2 := idv_natAbs h4'
    have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
    have hd2 : P ∣ 2 := by cases euclid_prime hP hd4 with | inl a => exact a | inr a => exact a
    cases p2.2 P hd2 with
    | inl e => exact absurd e h1
    | inr e => exact absurd e h2

theorem root11 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 11) (hc : chi11 (k m + 1) = 1) :
    ∃ t : Nat, IDv ((k m + 1 : Nat) : Int) ((t : Int) * t + t + 3) := by
  obtain ⟨x, c, hx⟩ := sq_neg11 m hp hne hc
  have hodd : ∃ j, k m + 1 = 2 * j + 1 := ⟨m + 1, rfl⟩
  have h1 : k m + 1 ≠ 1 := fun e => Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e)
  have h2 : k m + 1 ≠ 2 := fun e => Nat.noConfusion (show 2 * m + 1 = 0 from Nat.succ.inj (Nat.succ.inj (by
    show 2 * (m + 1) + 1 = 2; exact e)))
  have hN : ∃ T : Int, IDv ((k m + 1 : Nat) : Int) (T * T + T + 3) := by
    obtain ⟨T, hT | hT⟩ := odd_rep (k m + 1) hodd x
    · refine ⟨T, four_dvd hp h1 h2 (d := c) ?_⟩
      have : 4 * (T * T + T + 3) = (2 * T + 1) * (2 * T + 1) + 11 := by lib_int
      rw [this, hT]; exact hx
    · refine ⟨T, four_dvd hp h1 h2 (d := c + 2 * x + ((k m + 1 : Nat) : Int)) ?_⟩
      have : 4 * (T * T + T + 3) = (2 * T + 1) * (2 * T + 1) + 11 := by lib_int
      rw [this, hT]
      have e : (x + ((k m + 1 : Nat) : Int)) * (x + ((k m + 1 : Nat) : Int)) + 11
          = (x * x + 11) + ((k m + 1 : Nat) : Int) * (2 * x + ((k m + 1 : Nat) : Int)) := by lib_int
      rw [e, hx]; lib_int
  obtain ⟨T, a, ha⟩ := hN
  obtain ⟨tn, b, hb⟩ := res_nat (pos (k m)) T
  refine ⟨tn, a + b * ((tn : Int) + T + 1), ?_⟩
  have e : (tn : Int) * tn + tn + 3 = (T * T + T + 3) + ((tn : Int) - T) * ((tn : Int) + T + 1) := by lib_int
  rw [e, ha, hb]; lib_int

end LibQR11

#print axioms LibQR11.sqS_congr
#print axioms LibQR11.leg11_of_chi
#print axioms LibQR11.par_five
#print axioms LibQR11.leg_p11
#print axioms LibQR11.mk11_ne
#print axioms LibQR11.sq_neg11
#print axioms LibQR11.odd_rep
#print axioms LibQR11.four_dvd
#print axioms LibQR11.root11

#print axioms LibQR11.chkLeg_true
#print axioms LibQR11.bx_true
#print axioms LibQR11.not_not'
