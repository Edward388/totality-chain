/-
  lib/Theta59.lean — T46 shared library (G1588d): discriminant −59, class number 3 (2 inert),
  f₀ = x² + xy + 15y², f₁ = 3x² + xy + 5y², χ = (·/59):

      r₀(n) + 2 r₁(n) = 2 Σ_{d ∣ n} χ(d)   (n > 0),    2·(T_p D)(n) = D(p)·D(n)   (D = r₀ − r₁, every prime p)

  Packages: LibPairQd (Q, d) = (3, 5) and LibPair59; √−59 = −1 + 2ω; 12p = (6x + y)² + 59y² for f₁.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaGenus3
import lib.Split59
import lib.ThetaQ
import lib.Split23

namespace LibTheta59
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRel3 LibFormRam LibChi11
  LibSplit59 LibPair59 LibThetaGenus3

def chi59 (n : Nat) : Int := LibThetaQ.chiQ 59 n

theorem P59' : LibZp.Prime1 (LibEulerCrit.k 28) := LibPrimeB.prime1_of_prime (LibPrimeB.prime_of_isPrimeB (by decide))
theorem P59 : LibPrimePow.Prime 59 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem chi59_cmult : LibDirTwist.CMult LibInt.intR chi59 := LibThetaQ.chiQ_cmult 28 P59'

/-! ### The ramified prime 59 -/

def A0r (x y : Int) : Int × Int := (-x - 30 * y, 2 * x + y)
def B0r (x y : Int) : Int × Int := (x + 30 * y, -(2 * x) - y)
def A1r (x y : Int) : Int × Int := (-x - 10 * y, 6 * x + y)
def B1r (x y : Int) : Int × Int := (x + 10 * y, -(6 * x) - y)

theorem c59 : ((59 : Nat) : Int) = 59 := rfl

set_option maxHeartbeats 2000000 in
theorem ram59_0 (n : Nat) : RF f0 (59 * n) = RF f0 n :=
  ram_gen f0 f0 A0r B0r (p := 59) (by decide) n (LibPairQd.f0_bound 2 4) (LibPairQd.f0_bound 2 4)
    (fun x y => by unfold A0r; dsimp only; rw [c59]; unfold f0; lib_int)
    (fun x y => by unfold B0r; dsimp only; rw [c59]; unfold f0; lib_int)
    (fun x y => by unfold A0r B0r; dsimp only; rw [c59]; lib_int)
    (fun x y => by unfold A0r B0r; dsimp only; rw [c59]; lib_int)
    (fun x y => by unfold A0r B0r; dsimp only; rw [c59]; lib_int)
    (fun x y => by unfold A0r B0r; dsimp only; rw [c59]; lib_int)
    (fun k a b => by unfold A0r; dsimp only; lib_int)
    (fun k a b => by unfold A0r; dsimp only; lib_int)
    (LibPairQd.f0_s 2 4)
    (fun x y h => by
      have h1 : IDv ((59 : Nat) : Int) ((2 * x + y) * (2 * x + y)) :=
        idv_eq (idv_lin h (idv_self ((59 : Nat) : Int)) 4 (-(y * y))) (by rw [c59]; unfold f0; lib_int)
      have h2 := (euclid_int P59.2 h1).elim id id
      show (dB 59 (x + 30 * y) && dB 59 (-(2 * x) - y)) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq (idv_lin h2 (idv_self ((59 : Nat) : Int)) 30 (-x)) (by rw [c59]; lib_int)),
        LibPairQd.dB_t (by decide) (idv_eq (idv_mul_l (-1) h2) (by lib_int))]; rfl)

theorem f1_bound (m : Nat) (x y : Int) (h : f1 x y = (m : Int)) : x.natAbs ≤ m ∧ y.natAbs ≤ m := by
  have i1 : ((2 * m : Nat) : Int) = ((5 * (x.natAbs * x.natAbs) + 9 * (y.natAbs * y.natAbs) + (x + y).natAbs * (x + y).natAbs : Nat) : Int) := by
    show 2 * (m : Int) = 5 * ((x.natAbs * x.natAbs : Nat) : Int) + 9 * ((y.natAbs * y.natAbs : Nat) : Int) + ((x + y).natAbs * (x + y).natAbs : Nat)
    rw [← sq_natAbs, ← sq_natAbs, ← sq_natAbs, ← h]; unfold f1; lib_int
  have n1 := Int.ofNat.inj i1
  refine ⟨LibPairSymA.key2 ?_, LibPairSymA.key2 ?_⟩
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  · rw [n1]; exact Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_add_left _ _)) (Nat.le_add_right _ _)

theorem f1_s (k a b : Int) : f1 (k * a) (k * b) = k * k * f1 a b := by unfold f1; lib_int

set_option maxHeartbeats 2000000 in
theorem ram59_1 (n : Nat) : RF f1 (59 * n) = RF f1 n :=
  ram_gen f1 f1 A1r B1r (p := 59) (by decide) n f1_bound f1_bound
    (fun x y => by unfold A1r; dsimp only; rw [c59]; unfold f1; lib_int)
    (fun x y => by unfold B1r; dsimp only; rw [c59]; unfold f1; lib_int)
    (fun x y => by unfold A1r B1r; dsimp only; rw [c59]; lib_int)
    (fun x y => by unfold A1r B1r; dsimp only; rw [c59]; lib_int)
    (fun x y => by unfold A1r B1r; dsimp only; rw [c59]; lib_int)
    (fun x y => by unfold A1r B1r; dsimp only; rw [c59]; lib_int)
    (fun k a b => by unfold A1r; dsimp only; lib_int)
    (fun k a b => by unfold A1r; dsimp only; lib_int)
    f1_s
    (fun x y h => by
      have h1 : IDv ((59 : Nat) : Int) ((6 * x + y) * (6 * x + y)) :=
        idv_eq (idv_lin h (idv_self ((59 : Nat) : Int)) 12 (-(y * y))) (by rw [c59]; unfold f1; lib_int)
      have h2 := (euclid_int P59.2 h1).elim id id
      show (dB 59 (x + 10 * y) && dB 59 (-(6 * x) - y)) = true
      rw [LibPairQd.dB_t (by decide) (idv_eq (idv_lin h2 (idv_self ((59 : Nat) : Int)) 10 (-x)) (by rw [c59]; lib_int)),
        LibPairQd.dB_t (by decide) (idv_eq (idv_mul_l (-1) h2) (by lib_int))]; rfl)

/-! ### Split and inert primes -/

set_option maxRecDepth 100000 in
theorem legB_f1 {x y : Int} {p : Nat} (h : f1 x y = (p : Int)) (hp0 : Nat.beq (md 59 p) 0 = false) :
    QRChain.legB 59 p = true := by
  have h8 : Nat.beq (md 59 12) 0 = false := rfl
  have hm := LibLegMul.legB_mul 28 P59' (LibThetaQ.mk_ne_of 28 h8) (LibThetaQ.mk_ne_of 28 hp0)
  have hsq : IDv ((59 : Nat) : Int) (((12 * p : Nat) : Int) - (((6 * x + y).natAbs * (6 * x + y).natAbs : Nat) : Int)) := by
    refine ⟨y * y, ?_⟩
    rw [← sq_natAbs]
    show 12 * (p : Int) - (6 * x + y) * (6 * x + y) = _
    rw [← h]; unfold f1; rw [c59]; lib_int
  have e := md_eq_of_idv (by decide) hsq
  have hl8p : QRChain.legB 59 (12 * p) = true := by
    rw [LibThetaQ.legB_res 58, e, ← LibThetaQ.legB_res 58]; exact LibThetaQ.legB_sq _ _
  have hl8 : QRChain.legB 59 12 = true := by decide
  have hm' : QRChain.legB 59 (12 * p) = (QRChain.legB 59 12 == QRChain.legB 59 p) := hm
  rw [hm', hl8] at hl8p
  cases hb : QRChain.legB 59 p
  · rw [hb] at hl8p; exact Bool.noConfusion hl8p
  · rfl

theorem f0_nf (x y : Int) : f0 x y = Nf (14 + 1) x y := by unfold f0 Nf; rfl

theorem chi_of_rep {p : Nat} (_hP : LibPrimePow.Prime p) (h59 : Nat.beq (md 59 p) 0 = false)
    (h : ∃ u v : Int, f0 u v = (p : Int) ∨ f1 u v = (p : Int)) : chi59 p = 1 := by
  obtain ⟨u, v, h | h⟩ := h
  · have hl := LibThetaQ.norm_legB 28 P59' 14 rfl (by rw [← f0_nf]; exact h) h59
    unfold chi59 LibThetaQ.chiQ; rw [h59, hl]; rfl
  · have hl := legB_f1 h h59
    unfold chi59 LibThetaQ.chiQ; rw [h59, hl]; rfl

theorem no_root59 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi59 p = -1) :
    ∀ t : Nat, ¬ IDv (p : Int) ((t : Int) * t + t + 15) := fun t ht => by
  rcases LibThetaQ.chiQ_cases 28 p with ⟨h1, _, _⟩ | ⟨_, hne, _⟩ | ⟨h0, _⟩
  · have : chi59 p = 1 := h1
    rw [this] at hc; exact absurd hc (by decide)
  · have := chi_of_rep hP hne (rep_of_root59 hP t ht)
    rw [this] at hc; exact absurd hc (by decide)
  · have : chi59 p = 0 := h0
    rw [this] at hc; exact absurd hc (by decide)

theorem inert59_f0 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi59 p = -1) :
    ∀ x y : Int, IDv (p : Int) (f0 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
    cases e : dB p y
    · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
    · exact Or.inl (dB_true e)) with
  | inl hy =>
    have hx2 : IDv (p : Int) (x * x) := idv_eq (idv_lin hN hy 1 (-(x + 15 * y))) (by unfold f0; lib_int)
    exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
  | inr hy =>
    exfalso
    obtain ⟨w, hw⟩ := inv_mod hP.2 hy
    have ht : IDv (p : Int) ((w * x) * (w * x) + w * x + 15) :=
      idv_eq (idv_lin (idv_mul_l (w * w) hN) hw 1 (-(w * x + 15 * (1 + w * y)))) (by unfold f0; lib_int)
    obtain ⟨tn, htn⟩ := res_nat hp0 (w * x)
    have ht' : IDv (p : Int) ((tn : Int) * tn + tn + 15) :=
      idv_eq (idv_lin ht htn 1 ((tn : Int) + w * x + 1)) (by lib_int)
    exact no_root59 hP hc tn ht'

set_option maxRecDepth 100000 in
theorem odd_of_chi {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi59 p = -1) : ¬ IDv (p : Int) 3 := fun h => by
  cases LibPair59.P3.2 p (idv_natAbs h) with
  | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
  | inr e => rw [e] at hc; exact absurd hc (by decide)

theorem inert59_f1 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi59 p = -1) :
    ∀ x y : Int, IDv (p : Int) (f1 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  obtain ⟨h2x, hy⟩ := inert59_f0 hP hc (3 * x) y (idv_eq (idv_mul_l 3 hN) (by unfold f0 f1; lib_int))
  exact ⟨(euclid_int hP.2 h2x).resolve_left (odd_of_chi hP hc), hy⟩

/-! ### Local data -/

theorem ne59 {p : Nat} (hP : LibPrimePow.Prime p) (hne : Nat.beq (md 59 p) 0 = false) : ¬ IDv (p : Int) 59 := fun h => by
  cases P59.2 p (idv_natAbs h) with
  | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
  | inr e => rw [e] at hne; exact Bool.noConfusion hne

theorem ne6 {p : Nat} (hP : LibPrimePow.Prime p) (h2 : p ≠ 2) (h3 : p ≠ 3) : ¬ IDv (p : Int) 6 := fun h => by
  cases euclid_int hP.2 (show IDv (p : Int) (2 * 3) from h) with
  | inl h' =>
    cases LibSplit23.P2.2 p (idv_natAbs h') with
    | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
    | inr e => exact h2 e
  | inr h' =>
    cases LibSplit23.P3.2 p (idv_natAbs h') with
    | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
    | inr e => exact h3 e

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- **Local data at every prime** for (x² + xy + 15y², 3x² + xy + 5y²). -/
theorem data59 (p : Nat) (hP : LibPrimePow.Prime p) : LocalData3 f0 f1 chi59 p := by
  rcases LibThetaQ.chiQ_cases 28 p with ⟨h1, hne, hl⟩ | ⟨h1, _, _⟩ | ⟨h0, hd⟩
  · have hc : chi59 p = 1 := h1
    cases Nat.decEq p 3 with
    | isTrue e3 => subst e3; exact LocalData3.splitC ⟨pair01_3⟩ ⟨trip_3⟩ hc
    | isFalse n3 =>
      cases Nat.decEq p 5 with
      | isTrue e5 => subst e5; exact LocalData3.splitC ⟨pair01_5⟩ ⟨trip_5⟩ hc
      | isFalse n5 =>
        have hodd : ¬ p ∣ 2 := fun hd2 => by
          cases LibSplit23.P2.2 p hd2 with
          | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
          | inr e => rw [e] at hc; exact absurd hc (by decide)
        have h3 : ¬ IDv (p : Int) (LibPairQd.Qi 2) := fun h => by
          cases LibPair59.P3.2 p (idv_natAbs (show IDv (p : Int) ((3 : Nat) : Int) from h)) with
          | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
          | inr e => exact n3 e
        have h5 : ¬ IDv (p : Int) (LibPairQd.Di 4) := fun h => by
          cases LibPair59.P5.2 p (idv_natAbs (show IDv (p : Int) ((5 : Nat) : Int) from h)) with
          | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
          | inr e => exact n5 e
        have h15 : ¬ IDv (p : Int) (LibPairQd.Qi 2 * LibPairQd.Di 4) := fun h => by
          cases euclid_int hP.2 h with
          | inl h' => exact h3 h'
          | inr h' => exact h5 h'
        have h59 : ¬ IDv (p : Int) (4 * (LibPairQd.Qi 2 * LibPairQd.Di 4) - 1) := fun h => ne59 hP hne (show IDv (p : Int) 59 from h)
        obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP hodd
        have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
        have hPr : FTAChain.Pr ((2 * 14 + 1) + (2 * 14 + 1) + 1) := LibPrimeB.Pr_of_prime P59
        have hpq : LibEulerCrit.k m + 1 ≠ (2 * 14 + 1) + (2 * 14 + 1) + 1 := fun e => by
          rw [← hm] at e; rw [e] at hne; exact Bool.noConfusion hne
        obtain ⟨t, ht⟩ := LibQRRoot.root_q m 14 hp1 hPr hpq (by rw [← hm]; exact hl)
        rw [← hm] at ht
        obtain ⟨u, v, h | h⟩ := rep_of_root59 hP t ht
        · exact LocalData3.splitP ⟨LibPairQd.pair00 2 4 (h.trans rfl) hP.1 hP.2 h15 h59⟩ ⟨LibPairQd.pair11 2 4 (h.trans rfl) hP.1 hP.2 h15 h59⟩ hc
        · exact LocalData3.splitC ⟨LibPairQd.pair01 2 4 (h.trans rfl) hP.1 hP.2 h3 h5 h59⟩ ⟨LibPair59.trip (h.trans rfl) hP.1 hP.2 h3 h5 h59⟩ hc
  · exact LocalData3.inert (inert59_f0 hP h1) (inert59_f1 hP h1) h1
  · have e : p = 59 := by
      cases hP.2 59 hd with
      | inl e => exact absurd e (by decide)
      | inr e => exact e.symm
    subst e
    exact LocalData3.ram (fun n => ⟨ram59_0 n, ram59_1 n⟩) h0

theorem RF0_one : RF f0 1 = 2 := by decide
theorem RF1_one : RF f1 1 = 0 := by decide

/-- **Theta series of discriminant −59.** n > 0 ⇒ r₀(n) + 2r₁(n) = 2Σ_{d∣n} (d/59). -/
theorem theta59 {n : Nat} (hn : 0 < n) :
    R f0 f1 n = 2 * LibEisGen.e LibInt.intR chi59 (LibDivFun.one1 LibInt.intR) n :=
  theta_sum3 (LibPairQd.f0_bound 2 4) (LibPairQd.fQ_bound 2 4) (LibPairQd.f0_s 2 4) (LibPairQd.fQ_s 2 4) chi59_cmult RF0_one RF1_one data59 hn

/-- **The weight-one cusp form of level 59 is a Hecke eigenform.** D = r₀ − r₁: 2·(T_p D)(n) = D(p)·D(n). -/
theorem cusp59 {p : Nat} (hP : LibPrimePow.Prime p) (n : Nat) :
    2 * LibHeckeOp.hk LibInt.intR p (chi59 p) (D f0 f1) n = D f0 f1 p * D f0 f1 n :=
  cusp_eig (LibPairQd.f0_bound 2 4) (LibPairQd.fQ_bound 2 4) (LibPairQd.f0_s 2 4) (LibPairQd.fQ_s 2 4) RF0_one RF1_one data59 hP n

end LibTheta59

#print axioms LibTheta59.ram59_0
#print axioms LibTheta59.ram59_1
#print axioms LibTheta59.legB_f1
#print axioms LibTheta59.inert59_f1
#print axioms LibTheta59.data59
#print axioms LibTheta59.theta59
#print axioms LibTheta59.cusp59

#print axioms LibTheta59.P59'
#print axioms LibTheta59.P59
#print axioms LibTheta59.chi59_cmult
#print axioms LibTheta59.c59
#print axioms LibTheta59.f1_bound
#print axioms LibTheta59.f1_s
#print axioms LibTheta59.f0_nf
#print axioms LibTheta59.chi_of_rep
#print axioms LibTheta59.no_root59
#print axioms LibTheta59.inert59_f0
#print axioms LibTheta59.odd_of_chi
#print axioms LibTheta59.ne59
#print axioms LibTheta59.ne6
#print axioms LibTheta59.RF0_one
#print axioms LibTheta59.RF1_one
