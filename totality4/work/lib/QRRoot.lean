/-
  lib/QRRoot.lean — T46 shared library (G1523): roots of t² + t + (h+1) at split primes of ℚ(√−q), q = 4h + 3.

  q = 4h + 3 prime, p = 2(m+1) + 1 prime, p ≠ q, p a square mod q (QRChain.legB q p = true):
    par_odd_mul    par ((m+1)(2h+1)) = par (m+1)
    leg_pq         (q/p) = (−1/p)                                   (quadratic reciprocity QRChain.qr_law)
    sq_negq        ∃ x, p ∣ x² + q
    root_q         ∃ t, p ∣ t² + t + (h + 1)                        (odd representative s = 2t + 1: s² + q = 4(t² + t + h + 1))
  The discriminant −q cases: h = 0 (−3), 1 (−7), 2 (−11), 4 (−19), 10 (−43), 16 (−67), 40 (−163).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QR11

namespace LibQRRoot
open LibMod LibGcd LibEulerCrit LibZp LibNormPiA LibChi11

theorem par_odd_mul (n h : Nat) : QRChain.par (n * (2 * h + 1)) = QRChain.par n := by
  rw [show n * (2 * h + 1) = (n * h + n * h) + n by lib_nat, QRChain.par_add, LibQR5.par_double]
  rfl

variable (m h : Nat)

theorem leg_pq (hp : Prime1 (k m)) (hq : FTAChain.Pr ((2 * h + 1) + (2 * h + 1) + 1))
    (hne : k m + 1 ≠ (2 * h + 1) + (2 * h + 1) + 1)
    (hleg : QRChain.legB ((2 * h + 1) + (2 * h + 1) + 1) (k m + 1) = true) :
    QRChain.legB (k m + 1) ((2 * h + 1) + (2 * h + 1) + 1) = !QRChain.par (m + 1) := by
  have ek : k m + 1 = (m + 1) + (m + 1) + 1 := by show 2 * (m + 1) + 1 = _; lib_nat
  have hP : FTAChain.Pr ((m + 1) + (m + 1) + 1) := by
    rw [← ek]; exact LibLLNum.pr_of_prime1 (k m) (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hne' : m + 1 ≠ 2 * h + 1 := fun e => hne (by rw [ek, e])
  have q := QRChain.qr_law (m + 1) (2 * h + 1) hP hq hne'
  rw [← ek, hleg, par_odd_mul] at q
  have q' : QRChain.bx true (QRChain.legB (k m + 1) ((2 * h + 1) + (2 * h + 1) + 1)) = QRChain.par (m + 1) := by
    cases hb : QRChain.legB (k m + 1) ((2 * h + 1) + (2 * h + 1) + 1) <;> rw [hb] at q <;> exact q
  rw [LibQR11.bx_true] at q'
  rw [← q', LibQR11.not_not']

theorem mkq_ne (hq : FTAChain.Pr ((2 * h + 1) + (2 * h + 1) + 1)) (hne : k m + 1 ≠ (2 * h + 1) + (2 * h + 1) + 1) :
    mk (k m) ((2 * h + 1) + (2 * h + 1) + 1) ≠ (znR (k m)).zero := fun e => by
  have h1 := congrArg Subtype.val e
  have h2 : md (k m + 1) 0 = 0 := md_of_lt (pos (k m)) (pos (k m))
  have h0 : md (k m + 1) ((2 * h + 1) + (2 * h + 1) + 1) = 0 := by rw [← h2]; exact h1
  have hd : k m + 1 ∣ (2 * h + 1) + (2 * h + 1) + 1 := dvd_of_md_zero h0
  cases (LibPrimeB.prime_of_Pr hq).2 _ hd with
  | inl e1 => exact Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e1)
  | inr e1 => exact hne e1

theorem sq_negq (hp : Prime1 (k m)) (hq : FTAChain.Pr ((2 * h + 1) + (2 * h + 1) + 1))
    (hne : k m + 1 ≠ (2 * h + 1) + (2 * h + 1) + 1)
    (hleg : QRChain.legB ((2 * h + 1) + (2 * h + 1) + 1) (k m + 1) = true) :
    ∃ x : Nat, IDv ((k m + 1 : Nat) : Int) ((x : Int) * x + (((2 * h + 1) + (2 * h + 1) + 1 : Nat) : Int)) := by
  have hl := LibLegMul.legB_mul m hp (LibLegNeg.mk_ne m) (mkq_ne m h hq hne)
  rw [LibLegNeg.legB_neg_one m hp, leg_pq m h hp hq hne hleg] at hl
  have ht : QRChain.legB (k m + 1) (k m * ((2 * h + 1) + (2 * h + 1) + 1)) = true := by
    rw [hl]; cases QRChain.par (m + 1) <;> rfl
  obtain ⟨x, hx⟩ := (QRChain.legB_iff (k m) _).1 ht
  rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at hx
  obtain ⟨c, hc'⟩ := LibThue.idv_of_md hx
  generalize ((2 * h + 1) + (2 * h + 1) + 1 : Nat) = Q at hc' ⊢
  refine ⟨x, c + (Q : Int), ?_⟩
  have e1 : ((k m * Q : Nat) : Int) = ((k m : Nat) : Int) * (Q : Int) := rfl
  have e2 : ((k m + 1 : Nat) : Int) = ((k m : Nat) : Int) + 1 := rfl
  have e3 : ((x * x : Nat) : Int) = (x : Int) * x := rfl
  rw [e1, e3] at hc'
  rw [e2] at hc' ⊢
  have : (x : Int) * x = ((k m : Nat) : Int) * (Q : Int) + (((k m : Nat) : Int) + 1) * c := by
    rw [← hc']; lib_int
  rw [this]; lib_int

theorem root_q (hp : Prime1 (k m)) (hq : FTAChain.Pr ((2 * h + 1) + (2 * h + 1) + 1))
    (hne : k m + 1 ≠ (2 * h + 1) + (2 * h + 1) + 1)
    (hleg : QRChain.legB ((2 * h + 1) + (2 * h + 1) + 1) (k m + 1) = true) :
    ∃ t : Nat, IDv ((k m + 1 : Nat) : Int) ((t : Int) * t + t + ((h + 1 : Nat) : Int)) := by
  obtain ⟨x, c, hx⟩ := sq_negq m h hp hq hne hleg
  have eQ : (((2 * h + 1) + (2 * h + 1) + 1 : Nat) : Int) = 4 * ((h + 1 : Nat) : Int) - 1 := by
    show ((((2 * h + 1) + (2 * h + 1) + 1 : Nat)) : Int) = _
    rw [show (2 * h + 1) + (2 * h + 1) + 1 = 4 * h + 3 by lib_nat]
    show (4 * (h : Int) + 3) = 4 * ((h : Int) + 1) - 1; lib_int
  rw [eQ] at hx
  generalize ((h + 1 : Nat) : Int) = C at hx ⊢
  have hodd : ∃ j, k m + 1 = 2 * j + 1 := ⟨m + 1, rfl⟩
  have h1 : k m + 1 ≠ 1 := fun e => Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e)
  have h2 : k m + 1 ≠ 2 := fun e => Nat.noConfusion (show 2 * m + 1 = 0 from Nat.succ.inj (Nat.succ.inj (by
    show 2 * (m + 1) + 1 = 2; exact e)))
  have hN : ∃ T : Int, IDv ((k m + 1 : Nat) : Int) (T * T + T + C) := by
    obtain ⟨T, hT | hT⟩ := LibQR11.odd_rep (k m + 1) hodd x
    · refine ⟨T, LibQR11.four_dvd hp h1 h2 (d := c) ?_⟩
      have : 4 * (T * T + T + C) = (2 * T + 1) * (2 * T + 1) + (4 * C - 1) := by lib_int
      rw [this, hT]; exact hx
    · refine ⟨T, LibQR11.four_dvd hp h1 h2 (d := c + 2 * x + ((k m + 1 : Nat) : Int)) ?_⟩
      have : 4 * (T * T + T + C) = (2 * T + 1) * (2 * T + 1) + (4 * C - 1) := by lib_int
      rw [this, hT]
      have e : (x + ((k m + 1 : Nat) : Int)) * (x + ((k m + 1 : Nat) : Int)) + (4 * C - 1)
          = (x * x + (4 * C - 1)) + ((k m + 1 : Nat) : Int) * (2 * x + ((k m + 1 : Nat) : Int)) := by lib_int
      rw [e, hx]; lib_int
  obtain ⟨T, a, ha⟩ := hN
  obtain ⟨tn, b, hb⟩ := res_nat (pos (k m)) T
  refine ⟨tn, a + b * ((tn : Int) + T + 1), ?_⟩
  have e : (tn : Int) * tn + tn + C = (T * T + T + C) + ((tn : Int) - T) * ((tn : Int) + T + 1) := by lib_int
  rw [e, ha, hb]; lib_int

end LibQRRoot

#print axioms LibQRRoot.par_odd_mul
#print axioms LibQRRoot.leg_pq
#print axioms LibQRRoot.mkq_ne
#print axioms LibQRRoot.sq_negq
#print axioms LibQRRoot.root_q
