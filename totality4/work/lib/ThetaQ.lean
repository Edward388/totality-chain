/-
  lib/ThetaQ.lean — T46 shared library (G1525a): theta series of x² + xy + (h+1)y² for a prime q = 4h + 3,
  from finite data at the primes below h + 3 (class number one).

  Q = k (2h) + 1 = 4h + 3 prime (LibEulerCrit.k m = 2(m+1)), χ(n) = (n/Q) (Legendre symbol, 0 on multiples of Q):
    legB_res       legB Q n = legB Q (n mod Q)
    chiQ_one, chiQ_mul, chiQ_cmult    χ is completely multiplicative
    norm_legB      p = N(x, y), Q ∤ p ⇒ p is a square mod Q                (4N = (2x + y)² + Q y²)
    inertQ         χ(p) = −1 ⇒ p ∣ N(x, y) ⇒ p ∣ x, p ∣ y                 (ClassOne.norm_of_root + norm_legB)
    prime_dataQ    split (χ = 1: QRRoot.root_q + ClassOne.norm_of_root), inert, ramified (Q = N(−1, 2))
    thetaQ_half    n > 0 ⇒ RH(n) = RH(1) · Σ_{d ∣ n} χ(d)                  (HeckeScale.eis_scale)
  Hypotheses left to each Q: primality of Q, the small-prime data (ClassOne.Data, by tables), χ(2) ≠ 1, RH(1).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ClassOne
import lib.QRRoot
import lib.Theta3

namespace LibThetaQ
open LibMod LibGcd LibEulerCrit LibZp LibIntBox LibNormPiA LibNormPiB LibNormPiF LibChi11 LibClassOne

theorem legB_res (M n : Nat) : QRChain.legB (M + 1) n = QRChain.legB (M + 1) (md (M + 1) n) := by
  have hrem : FTAChain.rem (M + 1) n = FTAChain.rem (M + 1) (md (M + 1) n) := by
    rw [LibFTAB.rem_eq_md, LibFTAB.rem_eq_md, md_md (Nat.succ_pos M)]
  exact LibQR11.sqS_congr (M + 1) n (md (M + 1) n) hrem (M + 1)

theorem legB_sq (M x : Nat) : QRChain.legB (M + 1) (x * x) = true :=
  (QRChain.legB_iff M (x * x)).2 ⟨x, rfl⟩

def chiQ (Q n : Nat) : Int := cond (Nat.beq (md Q n) 0) 0 (cond (QRChain.legB Q n) 1 (-1))

variable (M : Nat)

theorem mk_ne_of {a : Nat} (h : Nat.beq (md (k M + 1) a) 0 = false) : mk (k M) a ≠ (znR (k M)).zero := fun e => by
  have h1 := congrArg Subtype.val e
  have h2 : md (k M + 1) 0 = 0 := md_of_lt (pos (k M)) (pos (k M))
  have h0 : md (k M + 1) a = 0 := by rw [← h2]; exact h1
  rw [h0] at h; exact Bool.noConfusion h

theorem md_mul_zero_l {a : Nat} (b : Nat) (h : md (k M + 1) a = 0) : md (k M + 1) (a * b) = 0 := by
  rw [md_mul (pos (k M)), h, Nat.zero_mul]; exact md_of_lt (pos (k M)) (pos (k M))

theorem md_mul_zero_r (a : Nat) {b : Nat} (h : md (k M + 1) b = 0) : md (k M + 1) (a * b) = 0 := by
  rw [md_mul (pos (k M)), h, Nat.mul_zero]; exact md_of_lt (pos (k M)) (pos (k M))

theorem md_mul_ne (hp : Prime1 (k M)) {a b : Nat} (ha : Nat.beq (md (k M + 1) a) 0 = false)
    (hb : Nat.beq (md (k M + 1) b) 0 = false) : Nat.beq (md (k M + 1) (a * b)) 0 = false := by
  cases e : Nat.beq (md (k M + 1) (a * b)) 0
  · rfl
  · exfalso
    have hd : k M + 1 ∣ a * b := dvd_of_md_zero (Nat.eq_of_beq_eq_true e)
    cases euclid_prime hp hd with
    | inl h => rw [md_zero_of_dvd (pos (k M)) h] at ha; exact Bool.noConfusion ha
    | inr h => rw [md_zero_of_dvd (pos (k M)) h] at hb; exact Bool.noConfusion hb

theorem chiQ_mul (hp : Prime1 (k M)) (x y : Nat) : chiQ (k M + 1) (x * y) = chiQ (k M + 1) x * chiQ (k M + 1) y := by
  unfold chiQ
  cases ex : Nat.beq (md (k M + 1) x) 0
  · cases ey : Nat.beq (md (k M + 1) y) 0
    · rw [md_mul_ne M hp ex ey, LibLegMul.legB_mul M hp (mk_ne_of M ex) (mk_ne_of M ey)]
      cases QRChain.legB (k M + 1) x <;> cases QRChain.legB (k M + 1) y <;> rfl
    · rw [md_mul_zero_r M x (Nat.eq_of_beq_eq_true ey)]
      show (0 : Int) = _ * 0; lib_int
  · rw [md_mul_zero_l M y (Nat.eq_of_beq_eq_true ex)]
    show (0 : Int) = 0 * _; lib_int

theorem chiQ_one : chiQ (k M + 1) 1 = 1 := by
  unfold chiQ
  have h1 : md (k M + 1) 1 = 1 := md_of_lt (pos (k M)) (Nat.succ_lt_succ (Nat.succ_pos _))
  rw [h1, show (1 : Nat) = 1 * 1 from rfl, legB_sq]; rfl

theorem chiQ_cmult (hp : Prime1 (k M)) : LibDirTwist.CMult LibInt.intR (chiQ (k M + 1)) :=
  ⟨chiQ_one M, chiQ_mul M hp⟩

theorem chiQ_cases (n : Nat) :
    (chiQ (k M + 1) n = 1 ∧ Nat.beq (md (k M + 1) n) 0 = false ∧ QRChain.legB (k M + 1) n = true)
    ∨ (chiQ (k M + 1) n = -1 ∧ Nat.beq (md (k M + 1) n) 0 = false ∧ QRChain.legB (k M + 1) n = false)
    ∨ (chiQ (k M + 1) n = 0 ∧ k M + 1 ∣ n) := by
  unfold chiQ
  cases e : Nat.beq (md (k M + 1) n) 0
  · cases l : QRChain.legB (k M + 1) n
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, dvd_of_md_zero (Nat.eq_of_beq_eq_true e)⟩)

theorem norm_legB (hp : Prime1 (k M)) (c' : Nat) (hc : 4 * c' + 3 = k M + 1) {x y : Int} {p : Nat}
    (h : Nf (c' + 1) x y = (p : Int)) (hp0 : Nat.beq (md (k M + 1) p) 0 = false) :
    QRChain.legB (k M + 1) p = true := by
  have h4 : Nat.beq (md (k M + 1) 4) 0 = false := by
    cases e : Nat.beq (md (k M + 1) 4) 0
    · rfl
    · exfalso
      have hd : k M + 1 ∣ 2 * 2 := dvd_of_md_zero (Nat.eq_of_beq_eq_true e)
      have hd2 : k M + 1 ∣ 2 := by cases euclid_prime hp hd with | inl a => exact a | inr a => exact a
      have hle : k M + 1 ≤ 2 := LibPrimePow.le_of_dvd (by decide) hd2
      have h3 : 3 ≤ k M + 1 := Nat.succ_le_succ (show 2 ≤ 2 * (M + 1) from
        Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.zero_le M)))
      exact Nat.not_succ_le_self 2 (Nat.le_trans h3 hle)
  have hm := LibLegMul.legB_mul M hp (mk_ne_of M h4) (mk_ne_of M hp0)
  have hsq : IDv ((k M + 1 : Nat) : Int) (((4 * p : Nat) : Int) - (((2 * x + y).natAbs * (2 * x + y).natAbs : Nat) : Int)) := by
    refine ⟨y * y, ?_⟩
    rw [← sq_natAbs]
    show 4 * (p : Int) - (2 * x + y) * (2 * x + y) = _
    rw [← h, ← hc]; unfold Nf
    show 4 * (x * x + x * y + ((c' : Int) + 1) * (y * y)) - (2 * x + y) * (2 * x + y) = (4 * (c' : Int) + 3) * (y * y)
    lib_int
  have e := md_eq_of_idv (pos (k M)) hsq
  have hl4p : QRChain.legB (k M + 1) (4 * p) = true := by
    rw [legB_res, e, ← legB_res]; exact legB_sq _ _
  have hl4 : QRChain.legB (k M + 1) 4 = true := legB_sq _ 2
  rw [hm, hl4] at hl4p
  cases hb : QRChain.legB (k M + 1) p
  · rw [hb] at hl4p; exact Bool.noConfusion hl4p
  · rfl

theorem inertQ (hp : Prime1 (k M)) (c' : Nat) (hc : 4 * c' + 3 = k M + 1)
    (hdata : ∀ q, LibPrimePow.Prime q → q < c' + 3 → Data (c' + 1) q)
    {p : Nat} (hP : LibPrimePow.Prime p) (hχ : chiQ (k M + 1) p = -1) :
    ∀ x y : Int, IDv (p : Int) (Nf (c' + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
    cases e : dB p y
    · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
    · exact Or.inl (dB_true e)) with
  | inl hy =>
    have hx2 : IDv (p : Int) (x * x) := LibNormPiC.idv_eq (idv_lin hN hy 1 (-(x + ((c' : Int) + 1) * y)))
      (by unfold Nf; show _ = 1 * (x * x + x * y + ((c' : Int) + 1) * (y * y)) + _; lib_int)
    exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
  | inr hy =>
    exfalso
    obtain ⟨w, hw⟩ := inv_mod hP.2 hy
    have ht : IDv (p : Int) ((w * x) * (w * x) + w * x + ((c' + 1 : Nat) : Int)) :=
      LibNormPiC.idv_eq (idv_lin (LibNormPiC.idv_mul_l (w * w) hN) hw 1 (-(w * x + ((c' : Int) + 1) * (1 + w * y))))
        (by unfold Nf; show _ = 1 * (w * w * (x * x + x * y + ((c' : Int) + 1) * (y * y))) + _
            show (w * x) * (w * x) + w * x + ((c' : Int) + 1) = _; lib_int)
    obtain ⟨tn, htn⟩ := res_nat hp0 (w * x)
    have ht' : IDv (p : Int) ((tn : Int) * tn + tn + ((c' + 1 : Nat) : Int)) :=
      LibNormPiC.idv_eq (idv_lin ht htn 1 ((tn : Int) + w * x + 1)) (by lib_int)
    obtain ⟨u, v, huv⟩ := norm_of_root c' hdata hP tn ht'
    rcases chiQ_cases M p with ⟨h1, _, _⟩ | ⟨_, hne, hl⟩ | ⟨h0, _⟩
    · rw [h1] at hχ; exact absurd hχ (by decide)
    · rw [norm_legB M hp c' hc huv hne] at hl; exact Bool.noConfusion hl
    · rw [h0] at hχ; exact absurd hχ (by decide)

theorem prime_dataQ (hp : Prime1 (k M)) (c' : Nat) (hc : 4 * c' + 3 = k M + 1)
    (hdata : ∀ q, LibPrimePow.Prime q → q < c' + 3 → Data (c' + 1) q)
    (h2 : chiQ (k M + 1) 2 ≠ 1) (p : Nat) (hP : LibPrimePow.Prime p) :
    (chiQ (k M + 1) p = 1 ∧ (∃ u v : Int, Nf (c' + 1) u v = (p : Int)) ∧ ¬ p ∣ 4 * c' + 3)
      ∨ (chiQ (k M + 1) p = -1 ∧ ∀ x y : Int, IDv (p : Int) (Nf (c' + 1) x y) → IDv (p : Int) x ∧ IDv (p : Int) y)
      ∨ (chiQ (k M + 1) p = 0 ∧ (∃ u v : Int, Nf (c' + 1) u v = (p : Int)) ∧ ¬ p ∣ 2 ∧ p ∣ 4 * c' + 3) := by
  have hQ : LibPrimePow.Prime (k M + 1) := LibPrimeB.prime_of_prime1 (Nat.succ_le_succ (Nat.zero_le _)) hp
  rcases chiQ_cases M p with ⟨h1, hne, hl⟩ | ⟨h1, _, _⟩ | ⟨h0, hd⟩
  · have hpq : p ≠ k M + 1 := fun e => by
      rw [e, md_zero_of_dvd (pos (k M)) ⟨1, by lib_nat⟩] at hne; exact Bool.noConfusion hne
    have hodd : ¬ p ∣ 2 := fun hd2 => by
      have p2 : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
      cases p2.2 p hd2 with
      | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
      | inr e => rw [e] at h1; exact h2 h1
    have hndQ : ¬ p ∣ 4 * c' + 3 := fun hd => by
      rw [hc] at hd
      cases hQ.2 p hd with
      | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
      | inr e => exact hpq e
    obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP hodd
    have hp1 : Prime1 (k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
    -- write Q = (2c'+1) + (2c'+1) + 1 for QRRoot
    have eQ : k M + 1 = (2 * c' + 1) + (2 * c' + 1) + 1 := by rw [← hc]; lib_nat
    have hPr : FTAChain.Pr ((2 * c' + 1) + (2 * c' + 1) + 1) := by
      rw [← eQ]; exact LibPrimeB.Pr_of_prime hQ
    have hleg : QRChain.legB ((2 * c' + 1) + (2 * c' + 1) + 1) (k m + 1) = true := by
      rw [← eQ, ← hm]; exact hl
    obtain ⟨t, ht⟩ := LibQRRoot.root_q m c' hp1 hPr (by rw [← eQ, ← hm]; exact hpq) hleg
    rw [← hm] at ht
    exact Or.inl ⟨h1, norm_of_root c' hdata hP t ht, hndQ⟩
  · exact Or.inr (Or.inl ⟨h1, inertQ M hp c' hc hdata hP h1⟩)
  · have e : p = k M + 1 := by
      cases hP.2 (k M + 1) hd with
      | inl e => exact absurd e (fun h' => Nat.noConfusion (show 2 * (M + 1) = 0 from Nat.succ.inj h'))
      | inr e => exact e.symm
    refine Or.inr (Or.inr ⟨h0, ⟨-1, 2, ?_⟩, ?_, by rw [hc, e]; exact ⟨1, by lib_nat⟩⟩)
    · rw [e, ← hc]; unfold Nf
      show (-1) * (-1) + (-1) * 2 + ((c' : Int) + 1) * (2 * 2) = 4 * (c' : Int) + 3; lib_int
    · intro hd2
      have := LibPrimePow.le_of_dvd (by decide) hd2
      rw [e] at this
      exact Nat.lt_irrefl 2 (Nat.lt_of_lt_of_le (by show 2 < 2 * (M + 1) + 1; exact Nat.succ_lt_succ (by
        show 1 < 2 * M + 2; exact Nat.succ_lt_succ (Nat.zero_lt_succ _))) this)

theorem thetaQ_half (hp : Prime1 (k M)) (c' : Nat) (hc : 4 * c' + 3 = k M + 1)
    (hdata : ∀ q, LibPrimePow.Prime q → q < c' + 3 → Data (c' + 1) q)
    (h2 : chiQ (k M + 1) 2 ≠ 1) {n : Nat} (hn : 0 < n) :
    (RH c' n : Int) = (RH c' 1 : Int) * LibEisGen.e LibInt.intR (chiQ (k M + 1)) (LibDivFun.one1 LibInt.intR) n :=
  LibHeckeScale.eis_scale LibInt.intR (chiQ (k M + 1)) (LibDivFun.one1 LibInt.intR) (chiQ_cmult M hp)
    (LibEisBridge.one1_cmult LibInt.intR) (fun n => (RH c' n : Int))
    (RH_eig c' (chiQ (k M + 1)) (prime_dataQ M hp c' hc hdata h2)) hn

theorem thetaQ (hp : Prime1 (k M)) (c' : Nat) (hc : 4 * c' + 3 = k M + 1)
    (hdata : ∀ q, LibPrimePow.Prime q → q < c' + 3 → Data (c' + 1) q)
    (h2 : chiQ (k M + 1) 2 ≠ 1) (h1 : RH c' 1 = 1) {n : Nat} (hn : 0 < n) :
    (RZ c' n : Int) = 2 * LibEisGen.e LibInt.intR (chiQ (k M + 1)) (LibDivFun.one1 LibInt.intR) n := by
  rw [RZ_eq_RH c' hn, LibTwoSqJacobi.cast_add, thetaQ_half M hp c' hc hdata h2 hn, h1]
  show (1 : Int) * _ + 1 * _ = _; lib_int

end LibThetaQ

#print axioms LibThetaQ.legB_res
#print axioms LibThetaQ.chiQ_mul
#print axioms LibThetaQ.chiQ_cmult
#print axioms LibThetaQ.chiQ_cases
#print axioms LibThetaQ.norm_legB
#print axioms LibThetaQ.inertQ
#print axioms LibThetaQ.prime_dataQ
#print axioms LibThetaQ.thetaQ_half
#print axioms LibThetaQ.thetaQ

#print axioms LibThetaQ.legB_sq
#print axioms LibThetaQ.mk_ne_of
#print axioms LibThetaQ.md_mul_zero_l
#print axioms LibThetaQ.md_mul_zero_r
#print axioms LibThetaQ.md_mul_ne
#print axioms LibThetaQ.chiQ_one
