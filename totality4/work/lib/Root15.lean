/-
  lib/Root15.lean — T46 shared library (G1557b, discriminant −15): the character χ₋₁₅, roots of t² + t + 4,
  and inert primes.

    chi15          χ₋₁₅(n) = 1 for n ≡ 1, 2, 4, 8 (mod 15), −1 for n ≡ 7, 11, 13, 14, 0 otherwise
    chi15_cmult    completely multiplicative
    leg5           (5/p) = (p/5)                                      (quadratic reciprocity, 5 ≡ 1 mod 4)
    sq_neg15       p odd, χ₋₁₅(p) = 1 ⇒ ∃ x, p ∣ x² + 15             ((−15/p) = (−1/p)(3/p)(5/p))
    root_t         p odd, p ∣ x² + 15 ⇒ ∃ t, p ∣ t² + t + 4            (2t + 1 ≡ x)
    split15        χ₋₁₅(p) = 1 ⇒ p = f₁(u, v) or p = f₂(u, v)          (p = 2 = f₂(1, 0) separately)
    no_root15      χ₋₁₅(p) = −1 ⇒ p ∤ t² + t + 4 for every t          (genus tables, Comp15)
    inert15_f1     χ₋₁₅(p) = −1, p ∣ f₁(x, y) ⇒ p ∣ x, p ∣ y
    inert15_f2     χ₋₁₅(p) = −1, p ∣ f₂(x, y) ⇒ p ∣ x, p ∣ y            (2f₂(x, y) = f₁(2x, y))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Comp15
import lib.Root24
import lib.ThetaQ

namespace LibRoot15
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibChi11 LibSplit15 LibComp15 LibEulerCrit LibZp LibRing

def F15 : Nat → Int
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0 | 6 => 0 | 7 => -1 | 8 => 1 | 9 => 0
  | 10 => 0 | 11 => -1 | 12 => 0 | 13 => -1 | 14 => -1
  | _ + 15 => 0

def chi15 (n : Nat) : Int := F15 (md 15 n)

def chkMul : Bool := allB 15 (fun u => allB 15 (fun v => ieq (F15 (md 15 (u * v))) (F15 u * F15 v)))

set_option maxRecDepth 100000 in
theorem chkMul_true : chkMul = true := by decide

theorem chi15_mul (x y : Nat) : chi15 (x * y) = chi15 x * chi15 y := by
  unfold chi15
  rw [md_mul (n := 15) (by decide) x y]
  exact eq_of_ieq (allB_spec _ _ (allB_spec _ _ chkMul_true _ (md_lt (n := 15) (by decide) x)) _ (md_lt (n := 15) (by decide) y))

theorem chi15_cmult : LibDirTwist.CMult LibInt.intR chi15 := ⟨rfl, chi15_mul⟩

/-- χ ≠ 0 ⇒ prime to 15; χ = −1 ⇒ residue not 1, 4, 2, 8;
    χ = 1 and r odd ⇒ ((−1/p) == (3/p)) == (5/p) is true -/
def chkZ : Bool := allB 15 (fun r => !(Nat.beq (md 3 r) 0 || Nat.beq (md 5 r) 0) || ieq (F15 r) 0)
def chkP : Bool := allB 15 (fun r => !(ieq (F15 r) (-1)) || !(Nat.beq r 1 || Nat.beq r 4 || Nat.beq r 2 || Nat.beq r 8))
def chkQ : Bool := allB 60 (fun r => !(ieq (F15 (md 15 r)) 1) || Nat.beq (md 2 r) 0 ||
  (((!(Nat.beq (md 4 r) 3)) == QRChain.bx (Nat.beq (md 4 r) 3) (QRChain.legB 3 (md 3 r))) == QRChain.legB 5 (md 5 r)))

set_option maxRecDepth 100000 in
theorem chkZ_true : chkZ = true := by decide
set_option maxRecDepth 100000 in
theorem chkP_true : chkP = true := by decide
set_option maxRecDepth 100000 in
theorem chkQ_true : chkQ = true := by decide

theorem md_of_md_mul (a b p : Nat) (ha : 0 < a) : md a p = md a (md (a * b) p) := by
  have s := spec (a * b) p
  have e : p = md (a * b) p + a * (b * dv (a * b) p) := by
    have : md (a * b) p + a * (b * dv (a * b) p) = a * b * dv (a * b) p + md (a * b) p := by lib_nat
    rw [this]; exact s
  conv => lhs; rw [e]
  exact md_add_mul ha _ _

theorem prime_to_15 {n : Nat} (hc : chi15 n ≠ 0) : ¬ 3 ∣ n ∧ ¬ 5 ∣ n := by
  have t := allB_spec _ _ chkZ_true (md 15 n) (md_lt (by decide) n)
  rcases LibRoot20.or2 t with h | h
  · have h' := LibRoot20.not_true h
    constructor
    · intro hd
      have e : md 3 (md 15 n) = 0 := by rw [← md3_of_md15]; exact md_zero_of_dvd (by decide) hd
      rw [e] at h'; exact Bool.noConfusion h'
    · intro hd
      have e : md 5 (md 15 n) = 0 := by rw [← md5_of_md15]; exact md_zero_of_dvd (by decide) hd
      rw [e] at h'
      cases hb : Nat.beq (md 3 (md 15 n)) 0 <;> rw [hb] at h' <;> exact Bool.noConfusion h'
  · exact absurd (LibTheta11.ieq_eq h) hc

theorem P2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem odd_of_neg {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi15 p = -1) : ¬ 2 ∣ p := fun hd => by
  cases hP.2 2 hd with
  | inl e => exact Nat.noConfusion (Nat.succ.inj e)
  | inr e => rw [← e] at hc; exact absurd hc (by decide)

variable (m : Nat)

theorem leg5 (hp : Prime1 (k m)) (hne : k m + 1 ≠ 5) :
    QRChain.legB (k m + 1) 5 = QRChain.legB 5 (md 5 (k m + 1)) := by
  have ek : k m + 1 = (m + 1) + (m + 1) + 1 := by show 2 * (m + 1) + 1 = _; lib_nat
  have hP : FTAChain.Pr ((m + 1) + (m + 1) + 1) := by
    rw [← ek]; exact LibLLNum.pr_of_prime1 (k m) (Nat.succ_le_succ (Nat.zero_le _)) hp
  have hQ : FTAChain.Pr (2 + 2 + 1) := LibFTAB.pr_of_isPrimeB (by decide)
  have hne' : m + 1 ≠ 2 := fun e => hne (by rw [ek, e])
  have q := QRChain.qr_law (m + 1) 2 hP hQ hne'
  rw [show (m + 1) * 2 = (m + 1) + (m + 1) by lib_nat, LibQR5.par_double] at q
  have q' : QRChain.legB ((m + 1) + (m + 1) + 1) (2 + 2 + 1) = QRChain.legB (2 + 2 + 1) ((m + 1) + (m + 1) + 1) := by
    cases ha : QRChain.legB ((m + 1) + (m + 1) + 1) (2 + 2 + 1) <;> cases hb : QRChain.legB (2 + 2 + 1) ((m + 1) + (m + 1) + 1) <;>
      rw [ha, hb] at q <;> first | rfl | exact Bool.noConfusion q
  rw [← ek] at q'
  rw [show (5 : Nat) = 2 + 2 + 1 from rfl, q', show 2 + 2 + 1 = 5 from rfl, LibRoot20.leg5_md]

theorem beq_of_mk_ne {a : Nat} (h : mk (k m) a ≠ (znR (k m)).zero) : Nat.beq (md (k m + 1) a) 0 = false := by
  cases e : Nat.beq (md (k m + 1) a) 0
  · rfl
  · exfalso; apply h
    apply LibMod.ext
    show md (k m + 1) a = md (k m + 1) 0
    rw [Nat.eq_of_beq_eq_true e, md_of_lt (pos (k m)) (pos (k m))]

theorem mk3_ne (hp : Prime1 (k m)) (hne : k m + 1 ≠ 3) : mk (k m) (k m * 3) ≠ (znR (k m)).zero :=
  LibThetaQ.mk_ne_of m (LibThetaQ.md_mul_ne m hp (beq_of_mk_ne m (LibLegNeg.mk_ne m)) (beq_of_mk_ne m (LibRoot24.mk3_ne m hne)))

theorem sq_neg15 (hp : Prime1 (k m)) (hne3 : k m + 1 ≠ 3) (hne5 : k m + 1 ≠ 5) (hc : chi15 (k m + 1) = 1) :
    ∃ x : Nat, IDv ((k m + 1 : Nat) : Int) ((x : Int) * x + 15) := by
  have hl1 := LibLegMul.legB_mul m hp (LibLegNeg.mk_ne m) (LibRoot24.mk3_ne m hne3)
  have hl := LibLegMul.legB_mul m hp (mk3_ne m hp hne3) (LibRoot20.mk5_ne m hne5)
  rw [hl1, LibLegNeg.legB_neg_one m hp, LibRoot24.legB_3 m hp hne3, leg5 m hp hne5, LibRoot20.par_md4 m,
    md_of_md_mul 4 15 (k m + 1) (by decide), md_of_md_mul 3 20 (k m + 1) (by decide),
    md_of_md_mul 5 12 (k m + 1) (by decide)] at hl
  have t := allB_spec _ _ chkQ_true (md 60 (k m + 1)) (md_lt (by decide) _)
  have hi : ieq (F15 (md 15 (md 60 (k m + 1)))) 1 = true := by
    have : F15 (md 15 (md 60 (k m + 1))) = 1 := by
      rw [← md_of_md_mul 15 4 (k m + 1) (by decide)]; exact hc
    rw [this]; exact ieq_self 1
  have hodd : Nat.beq (md 2 (md 60 (k m + 1))) 0 = false := by
    rw [← md_of_md_mul 2 30 (k m + 1) (by decide)]
    have e : md 2 (k m + 1) = 1 := (md_unique (by decide) (show k m + 1 = 2 * (m + 1) + 1 from rfl)).1
    rw [e]; rfl
  rw [hi, hodd] at t
  have ht : QRChain.legB (k m + 1) (k m * 3 * 5) = true := by
    rw [hl]; exact t
  obtain ⟨x, hx⟩ := (QRChain.legB_iff (k m) (k m * 3 * 5)).1 ht
  rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md] at hx
  obtain ⟨c, hc'⟩ := LibThue.idv_of_md hx
  refine ⟨x, c + 15, ?_⟩
  have e1 : ((k m * 3 * 5 : Nat) : Int) = ((k m : Nat) : Int) * 15 := by
    show ((k m : Nat) : Int) * 3 * 5 = _; lib_int
  have e2 : ((k m + 1 : Nat) : Int) = ((k m : Nat) : Int) + 1 := rfl
  have e3 : ((x * x : Nat) : Int) = (x : Int) * x := rfl
  rw [e1, e3] at hc'
  rw [e2] at hc' ⊢
  have : (x : Int) * x = ((k m : Nat) : Int) * 15 + (((k m : Nat) : Int) + 1) * c := by
    rw [← hc']; lib_int
  rw [this]; lib_int

theorem two_ne_dvd {p : Nat} (hP : LibPrimePow.Prime p) (h2 : ¬ 2 ∣ p) {z : Int} (h : IDv (p : Int) (2 * z)) :
    IDv (p : Int) z :=
  (euclid_int hP.2 h).resolve_left (fun h' => LibRoot20.ndvd2 hP h2 (idv_natAbs h'))

theorem root_t {p : Nat} (hP : LibPrimePow.Prime p) (h2 : ¬ 2 ∣ p) {x : Int} (hx : IDv (p : Int) (x * x + 15)) :
    ∃ t : Nat, IDv (p : Int) ((t : Int) * t + t + 4) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  -- an odd representative y ≡ x (mod p)
  have hy : ∃ y : Int, IDv (p : Int) (y * y + 15) ∧ ∃ j : Int, y = 2 * j + 1 := by
    obtain ⟨j, hj⟩ := LibSplit11.int_parity x
    rcases hj with hj | hj
    · obtain ⟨q, hq⟩ := LibSplit11.int_parity (p : Int)
      rcases hq with hq | hq
      · exact absurd (idv_natAbs (show IDv ((2 : Nat) : Int) (p : Int) from ⟨q, hq⟩)) h2
      · refine ⟨x + (p : Int), ?_, j + q, by rw [hj, hq]; lib_int⟩
        obtain ⟨c, hc⟩ := hx
        exact ⟨c + 2 * x + (p : Int), by
          have e : (x + (p : Int)) * (x + (p : Int)) + 15 = (x * x + 15) + (p : Int) * (2 * x + (p : Int)) := by lib_int
          rw [e, hc]; lib_int⟩
    · exact ⟨x, hx, j, hj⟩
  obtain ⟨y, hy15, j, hj⟩ := hy
  have h4 : IDv (p : Int) (2 * (2 * (j * j + j + 4))) := idv_eq hy15 (by rw [hj]; lib_int)
  have hj4 := two_ne_dvd hP h2 (two_ne_dvd hP h2 h4)
  obtain ⟨tn, a, ha⟩ := (show ∃ tn : Nat, ∃ a : Int, (tn : Int) - j = (p : Int) * a from by
    obtain ⟨tn, ⟨a, ha⟩⟩ := res_nat hp0 j
    exact ⟨tn, a, ha⟩)
  refine ⟨tn, idv_eq (idv_lin hj4 (idv_self (p : Int)) 1 (a * ((tn : Int) + j + 1))) ?_⟩
  have e : (tn : Int) = j + (p : Int) * a := by rw [← ha]; lib_int
  rw [e]; lib_int

theorem split15 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi15 p = 1) :
    ∃ u v : Int, f1 u v = (p : Int) ∨ f2 u v = (p : Int) := by
  have h35 := prime_to_15 (n := p) (by rw [hc]; decide)
  cases (show 2 ∣ p ∨ ¬ 2 ∣ p from by
    cases e : Nat.beq (md 2 p) 0
    · exact Or.inr (fun hd => by rw [md_zero_of_dvd (by decide) hd] at e; exact Bool.noConfusion e)
    · exact Or.inl (dvd_of_md_zero (Nat.eq_of_beq_eq_true e))) with
  | inl hd =>
    cases hP.2 2 hd with
    | inl e => exact absurd (Nat.succ.inj e) (by decide)
    | inr e => exact ⟨1, 0, Or.inr (by rw [← e]; unfold f2; rfl)⟩
  | inr h2 =>
    obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP (LibRoot20.ndvd2 hP h2)
    have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
    have hne3 : k m + 1 ≠ 3 := fun e => h35.1 (by rw [hm, e]; exact ⟨1, rfl⟩)
    have hne5 : k m + 1 ≠ 5 := fun e => h35.2 (by rw [hm, e]; exact ⟨1, rfl⟩)
    obtain ⟨x, hx⟩ := sq_neg15 m hp1 hne3 hne5 (hm ▸ hc)
    rw [← hm] at hx
    obtain ⟨t, ht⟩ := root_t hP h2 hx
    exact rep_of_root15 hP t ht

theorem no_root15 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi15 p = -1) :
    ∀ t : Int, ¬ IDv (p : Int) (t * t + t + 4) := by
  intro t ⟨b, hb⟩
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  have h35 := prime_to_15 (n := p) (by rw [hc]; decide)
  obtain ⟨tn, a, ha⟩ := res_nat hp0 t
  have ht : IDv (p : Int) ((tn : Int) * tn + tn + 4) := ⟨b + a * ((tn : Int) + t + 1), by
    have e : (tn : Int) * tn + tn + 4 = (t * t + t + 4) + ((tn : Int) - t) * ((tn : Int) + t + 1) := by lib_int
    rw [e, hb, ha]; lib_int⟩
  have hres : md 15 p = 1 ∨ md 15 p = 4 ∨ md 15 p = 2 ∨ md 15 p = 8 := by
    obtain ⟨u, v, h | h⟩ := rep_of_root15 hP tn ht
    · rcases inL2_spec (gen1 h h35.1 h35.2) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rcases inL2_spec (gen2 h h35.1 h35.2) with e | e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
  have t2 := allB_spec _ _ chkP_true (md 15 p) (md_lt (by decide) p)
  have hi : ieq (F15 (md 15 p)) (-1) = true := by
    have : F15 (md 15 p) = -1 := hc
    rw [this]; exact ieq_self (-1)
  rw [hi] at t2
  have t3 : (Nat.beq (md 15 p) 1 || Nat.beq (md 15 p) 4 || Nat.beq (md 15 p) 2 || Nat.beq (md 15 p) 8) = false :=
    LibRoot20.not_true t2
  rcases hres with e | e | e | e <;> rw [e] at t3 <;> exact Bool.noConfusion t3

theorem inert15_f1 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi15 p = -1) :
    ∀ x y : Int, IDv (p : Int) (f1 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
    cases e : dB p y
    · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
    · exact Or.inl (dB_true e)) with
  | inl hy =>
    have hx2 : IDv (p : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN hy 1 (-(x + 4 * y)))
      (by unfold f1; lib_int)
    exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
  | inr hy =>
    exfalso
    obtain ⟨w, hw⟩ := inv_mod hP.2 hy
    exact no_root15 hP hc (w * x) (LibNormPiC.idv_eq (idv_lin (LibNormPiC.idv_mul_l (w * w) hN) hw 1 (-(w * x + 4 * (w * y + 1))))
      (by unfold f1; lib_int))

theorem inert15_f2 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi15 p = -1) :
    ∀ x y : Int, IDv (p : Int) (f2 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have h1 : IDv (p : Int) (f1 (2 * x) y) := LibNormPiC.idv_eq (LibNormPiC.idv_mul_l 2 hN) (by unfold f1 f2; lib_int)
  obtain ⟨h2x, hy⟩ := inert15_f1 hP hc _ _ h1
  exact ⟨two_ne_dvd hP (odd_of_neg hP hc) h2x, hy⟩

end LibRoot15

#print axioms LibRoot15.chi15_cmult
#print axioms LibRoot15.leg5
#print axioms LibRoot15.sq_neg15
#print axioms LibRoot15.root_t
#print axioms LibRoot15.split15
#print axioms LibRoot15.no_root15
#print axioms LibRoot15.inert15_f1
#print axioms LibRoot15.inert15_f2

#print axioms LibRoot15.chkMul_true
#print axioms LibRoot15.chi15_mul
#print axioms LibRoot15.chkZ_true
#print axioms LibRoot15.chkP_true
#print axioms LibRoot15.chkQ_true
#print axioms LibRoot15.md_of_md_mul
#print axioms LibRoot15.prime_to_15
#print axioms LibRoot15.P2
#print axioms LibRoot15.odd_of_neg
#print axioms LibRoot15.beq_of_mk_ne
#print axioms LibRoot15.mk3_ne
#print axioms LibRoot15.two_ne_dvd
