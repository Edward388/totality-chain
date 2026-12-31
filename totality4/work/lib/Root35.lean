/-
  lib/Root35.lean — T46 shared library (G1563b, discriminant −35): roots of t² + t + 9 and inert primes for f₁ = x² + xy + 9y², f₂ = 3x² + xy + 3y² (LibSplit35).

    legB_7         (7/p) ⊕ (p/7) = [p ≡ 3 (mod 4)]                         (quadratic reciprocity)
    sq_neg35       p odd, χ₋₃₅(p) = 1 ⇒ ∃ x, p ∣ x² + 35                    ((−35/p) = (−1/p)(5/p)(7/p))
    split35        χ₋₃₅(p) = 1 ⇒ p = f₁(u, v) or f₂(u, v)
    no_root35      χ₋₃₅(p) = −1 ⇒ p ∤ t² + t + 9
    inert35_f1/f2  χ₋₃₅(p) = −1, p ∣ f(x, y) ⇒ p ∣ x, p ∣ y                 (3f₂(x, y) = f₁(3x, y))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Comp35
import lib.Root15
import lib.Split7
import lib.Theta15

namespace LibRoot35
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11 LibPairSymA LibSplit35 LibComp35 LibEulerCrit LibZp LibRing

def chkQ : Bool := allB 140 (fun r => !(ieq (F35 (md 35 r)) 1) || Nat.beq (md 2 r) 0 ||
  (((!(Nat.beq (md 4 r) 3)) == QRChain.legB 5 (md 5 r)) == QRChain.bx (Nat.beq (md 4 r) 3) (QRChain.legB 7 (md 7 r))))

set_option maxRecDepth 100000 in
theorem chkQ_true : chkQ = true := by decide

theorem odd_of_ne {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi35 p = 1) : ¬ 2 ∣ p := fun hd => by
  cases hP.2 2 hd with
  | inl e => exact Nat.noConfusion (Nat.succ.inj e)
  | inr e => rw [← e] at hc; exact absurd hc (by decide)

theorem leg7_md (p : Nat) : QRChain.legB 7 p = QRChain.legB 7 (md 7 p) := by
  have hrem : FTAChain.rem 7 p = FTAChain.rem 7 (md 7 p) := by
    rw [show (7 : Nat) = 6 + 1 from rfl, LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, md_md (Nat.succ_pos 6)]
  exact LibQR11.sqS_congr 7 p (md 7 p) hrem 7

variable (m : Nat)

theorem par3 (n : Nat) : QRChain.par (n * 3) = QRChain.par n := by
  rw [show n * 3 = (n + n) + n by lib_nat, QRChain.par_add, LibQR5.par_double]; rfl

/-- Quadratic reciprocity with q = 7. -/
theorem legB_7 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 7) :
    QRChain.legB (k m + 1) 7 = QRChain.bx (Nat.beq (md 4 (k m + 1)) 3) (QRChain.legB 7 (md 7 (k m + 1))) := by
  have ek : k m + 1 = (m + 1) + (m + 1) + 1 := by show 2 * (m + 1) + 1 = _; lib_nat
  have hP : FTAChain.Pr ((m + 1) + (m + 1) + 1) := by
    rw [← ek]; exact LibLLNum.pr_of_prime1 (k m) (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hQ : FTAChain.Pr (3 + 3 + 1) := LibFTAB.pr_of_isPrimeB (by decide)
  have hne' : m + 1 ≠ 3 := fun e => hne (by rw [ek, e])
  have q := QRChain.qr_law (m + 1) 3 hP hQ hne'
  rw [par3, ← ek, show 3 + 3 + 1 = 7 from rfl] at q
  rw [LibRoot24.bx_solve q, LibRoot20.par_md4 m, ← leg7_md]

theorem mk7_ne (hne : k m + 1 ≠ 7) : mk (k m) 7 ≠ (znR (k m)).zero := fun e => by
  have h1 := congrArg Subtype.val e
  have h2 : md (k m + 1) 0 = 0 := md_of_lt (pos (k m)) (pos (k m))
  have h0 : md (k m + 1) 7 = 0 := by rw [← h2]; exact h1
  have hd : k m + 1 ∣ 7 := dvd_of_md_zero h0
  cases P7.2 _ hd with
  | inl e1 => exact Nat.noConfusion (show 2 * (m + 1) = 0 from Nat.succ.inj e1)
  | inr e1 => exact hne e1

theorem mk5x_ne (hp : Prime1 (k m)) (hne : k m + 1 ≠ 5) : mk (k m) (k m * 5) ≠ (znR (k m)).zero :=
  LibThetaQ.mk_ne_of m (LibThetaQ.md_mul_ne m hp (LibRoot15.beq_of_mk_ne m (LibLegNeg.mk_ne m))
    (LibRoot15.beq_of_mk_ne m (LibRoot20.mk5_ne m hne)))

theorem sq_neg35 (hp : Prime1 (k m)) (hne5 : k m + 1 ≠ 5) (hne7 : k m + 1 ≠ 7) (hc : chi35 (k m + 1) = 1) :
    ∃ x : Nat, IDv ((k m + 1 : Nat) : Int) ((x : Int) * x + 35) := by
  have hl1 := LibLegMul.legB_mul m hp (LibLegNeg.mk_ne m) (LibRoot20.mk5_ne m hne5)
  have hl := LibLegMul.legB_mul m hp (mk5x_ne m hp hne5) (mk7_ne m hne7)
  rw [hl1, LibLegNeg.legB_neg_one m hp, LibRoot15.leg5 m hp hne5, legB_7 m hp hne7, LibRoot20.par_md4 m,
    LibRoot15.md_of_md_mul 4 35 (k m + 1) (by decide), LibRoot15.md_of_md_mul 5 28 (k m + 1) (by decide),
    LibRoot15.md_of_md_mul 7 20 (k m + 1) (by decide)] at hl
  have t := allB_spec _ _ chkQ_true (md 140 (k m + 1)) (md_lt (by decide) _)
  have hi : ieq (F35 (md 35 (md 140 (k m + 1)))) 1 = true := by
    have : F35 (md 35 (md 140 (k m + 1))) = 1 := by
      rw [← LibRoot15.md_of_md_mul 35 4 (k m + 1) (by decide)]; exact hc
    rw [this]; exact ieq_self 1
  have hodd : Nat.beq (md 2 (md 140 (k m + 1))) 0 = false := by
    rw [← LibRoot15.md_of_md_mul 2 70 (k m + 1) (by decide)]
    have e : md 2 (k m + 1) = 1 := (md_unique (by decide) (show k m + 1 = 2 * (m + 1) + 1 from rfl)).1
    rw [e]; rfl
  rw [hi, hodd] at t
  have ht : QRChain.legB (k m + 1) (k m * 5 * 7) = true := by
    rw [hl]; exact t
  obtain ⟨x, hx⟩ := (QRChain.legB_iff (k m) (k m * 5 * 7)).1 ht
  rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at hx
  obtain ⟨c, hc'⟩ := LibThue.idv_of_md hx
  refine ⟨x, c + 35, ?_⟩
  have e1 : ((k m * 5 * 7 : Nat) : Int) = ((k m : Nat) : Int) * 35 := by
    show ((k m : Nat) : Int) * 5 * 7 = _; lib_int
  have e2 : ((k m + 1 : Nat) : Int) = ((k m : Nat) : Int) + 1 := rfl
  have e3 : ((x * x : Nat) : Int) = (x : Int) * x := rfl
  rw [e1, e3] at hc'
  rw [e2] at hc' ⊢
  have : (x : Int) * x = ((k m : Nat) : Int) * 35 + (((k m : Nat) : Int) + 1) * c := by
    rw [← hc']; lib_int
  rw [this]; lib_int

theorem root_t {p : Nat} (hP : LibPrimePow.Prime p) (h2 : ¬ 2 ∣ p) {x : Int} (hx : IDv (p : Int) (x * x + 35)) :
    ∃ t : Nat, IDv (p : Int) ((t : Int) * t + t + 9) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have hy : ∃ y : Int, IDv (p : Int) (y * y + 35) ∧ ∃ j : Int, y = 2 * j + 1 := by
    obtain ⟨j, hj⟩ := LibSplit11.int_parity x
    rcases hj with hj | hj
    · obtain ⟨q, hq⟩ := LibSplit11.int_parity (p : Int)
      rcases hq with hq | hq
      · exact absurd (idv_natAbs (show IDv ((2 : Nat) : Int) (p : Int) from ⟨q, hq⟩)) h2
      · refine ⟨x + (p : Int), ?_, j + q, by rw [hj, hq]; lib_int⟩
        obtain ⟨c, hc⟩ := hx
        exact ⟨c + 2 * x + (p : Int), by
          have e : (x + (p : Int)) * (x + (p : Int)) + 35 = (x * x + 35) + (p : Int) * (2 * x + (p : Int)) := by lib_int
          rw [e, hc]; lib_int⟩
    · exact ⟨x, hx, j, hj⟩
  obtain ⟨y, hy35, j, hj⟩ := hy
  have h4 : IDv (p : Int) (2 * (2 * (j * j + j + 9))) := idv_eq hy35 (by rw [hj]; lib_int)
  have hj4 := LibRoot15.two_ne_dvd hP h2 (LibRoot15.two_ne_dvd hP h2 h4)
  obtain ⟨tn, a, ha⟩ := (show ∃ tn : Nat, ∃ a : Int, (tn : Int) - j = (p : Int) * a from by
    obtain ⟨tn, ⟨a, ha⟩⟩ := res_nat hp0 j
    exact ⟨tn, a, ha⟩)
  refine ⟨tn, idv_eq (idv_lin hj4 (idv_self (p : Int)) 1 (a * ((tn : Int) + j + 1))) ?_⟩
  have e : (tn : Int) = j + (p : Int) * a := by rw [← ha]; lib_int
  rw [e]; lib_int

theorem split35 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi35 p = 1) :
    ∃ u v : Int, f1q (Qc 2) u v = (p : Int) ∨ f2q (Qc 2) u v = (p : Int) := by
  have h57 := prime_to_35 (n := p) (by rw [hc]; decide)
  have h2 := odd_of_ne hP hc
  obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP (LibRoot20.ndvd2 hP h2)
  have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
  have hne5 : k m + 1 ≠ 5 := fun e => h57.1 (by rw [hm, e]; exact ⟨1, rfl⟩)
  have hne7 : k m + 1 ≠ 7 := fun e => h57.2 (by rw [hm, e]; exact ⟨1, rfl⟩)
  obtain ⟨x, hx⟩ := sq_neg35 m hp1 hne5 hne7 (hm ▸ hc)
  rw [← hm] at hx
  obtain ⟨t, ht⟩ := root_t hP h2 hx
  exact rep_of_root35 hP h2 t ht

theorem no_root35 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi35 p = -1) :
    ∀ t : Int, ¬ IDv (p : Int) (t * t + t + 9) := by
  intro t ⟨b, hb⟩
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have h57 := prime_to_35 (n := p) (by rw [hc]; decide)
  obtain ⟨tn, a, ha⟩ := res_nat hp0 t
  have ht : IDv (p : Int) ((tn : Int) * tn + tn + 9) := ⟨b + a * ((tn : Int) + t + 1), by
    have e : (tn : Int) * tn + tn + 9 = (t * t + t + 9) + ((tn : Int) - t) * ((tn : Int) + t + 1) := by lib_int
    rw [e, hb, ha]; lib_int⟩
  cases LibTheta15.dec2 p with
  | inl hd =>
    cases hP.2 2 hd with
    | inl e => exact Nat.noConfusion (Nat.succ.inj e)
    | inr e =>
      subst e
      obtain ⟨j, hj⟩ := LibSplit11.int_parity (tn : Int)
      obtain ⟨c, hc'⟩ := ht
      rcases hj with hj | hj
      · exact LibSplit11.not_two_odd (2 * (j * j) + j + 4) ⟨c, by rw [show (2 : Int) * c = ((2 : Nat) : Int) * c from rfl, ← hc', hj]; lib_int⟩
      · exact LibSplit11.not_two_odd (2 * (j * j) + 3 * j + 5) ⟨c, by rw [show (2 : Int) * c = ((2 : Nat) : Int) * c from rfl, ← hc', hj]; lib_int⟩
  | inr h2 =>
    have hv : LibSplit7.chi7 p * LibTheta20D.chi5 p = 1 := by
      obtain ⟨u, v, h | h⟩ := rep_of_root35 hP h2 tn ht
      · obtain ⟨e1, e2⟩ := gen1 h h57.1 h57.2
        rw [e1, e2]; rfl
      · obtain ⟨e1, e2⟩ := gen2 h h57.1 h57.2
        rw [e1, e2]; rfl
    rw [chi35_eq, hv] at hc
    exact absurd hc (by decide)

theorem inert35_f1 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi35 p = -1) :
    ∀ x y : Int, IDv (p : Int) (f1q (Qc 2) x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
    cases e : dB p y
    · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
    · exact Or.inl (dB_true e)) with
  | inl hy =>
    have hx2 : IDv (p : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN hy 1 (-(x + 9 * y)))
      (by unfold f1q; rw [Q3]; lib_int)
    exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
  | inr hy =>
    exfalso
    obtain ⟨w, hw⟩ := inv_mod hP.2 hy
    exact no_root35 hP hc (w * x) (LibNormPiC.idv_eq (idv_lin (LibNormPiC.idv_mul_l (w * w) hN) hw 1 (-(w * x + 9 * (w * y + 1))))
      (by unfold f1q; rw [Q3]; lib_int))

theorem inert35_f2 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi35 p = -1) :
    ∀ x y : Int, IDv (p : Int) (f2q (Qc 2) x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have h1 : IDv (p : Int) (f1q (Qc 2) (3 * x) y) := LibNormPiC.idv_eq (LibNormPiC.idv_mul_l 3 hN) (by unfold f1q f2q; rw [Q3]; lib_int)
  obtain ⟨h3x, hy⟩ := inert35_f1 hP hc _ _ h1
  refine ⟨(euclid_int hP.2 h3x).resolve_left (fun h => ?_), hy⟩
  have hd : p ∣ 3 := idv_natAbs (show IDv (p : Int) ((3 : Nat) : Int) from h)
  cases P3.2 p hd with
  | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
  | inr e => rw [e] at hc; exact absurd hc (by decide)

end LibRoot35

#print axioms LibRoot35.legB_7
#print axioms LibRoot35.sq_neg35
#print axioms LibRoot35.split35
#print axioms LibRoot35.no_root35
#print axioms LibRoot35.inert35_f1
#print axioms LibRoot35.inert35_f2

#print axioms LibRoot35.chkQ_true
#print axioms LibRoot35.odd_of_ne
#print axioms LibRoot35.leg7_md
#print axioms LibRoot35.par3
#print axioms LibRoot35.mk7_ne
#print axioms LibRoot35.mk5x_ne
#print axioms LibRoot35.root_t
