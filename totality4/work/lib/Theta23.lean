/-
  lib/Theta23.lean — T46 shared library (G1578b, G1579): discriminant −23, class number 3,
  f₀ = x² + xy + 6y², f₁ = 2x² + xy + 3y² (r₁ = r(2x² − xy + 3y²)), χ = (·/23):

      r₀(n) + 2 r₁(n) = 2 Σ_{d ∣ n} χ(d)                                  (n > 0)
      D = r₀ − r₁ is a Hecke eigenform:  2·(T_p D)(n) = D(p)·D(n) for every prime p
                                         (D/2 = η(z)η(23z), the weight-one cusp form of level 23)

    ram23_0, ram23_1   r(23n) = r(n)   (multiplication by √−23 = −1 + 2ω)
    legB_f1            p = f₁(x, y), 23 ∤ p ⇒ p is a square mod 23      (8p = (4x + y)² + 23y²)
    no_root23          χ(p) = −1 ⇒ p ∤ t² + t + 6
    inert23_f0/f1      χ(p) = −1, p ∣ f(x, y) ⇒ p ∣ x, p ∣ y
    data23             LocalData3 at every prime (Pair23A/B/Small, the roots from QRRoot.root_q, Split23)
    theta23            r₀ + 2r₁ = 2E(χ, 1)
    cusp23             2·hk p χ(p) D n = D(p)·D(n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ThetaGenus3
import lib.Pair23Small
import lib.ThetaQ

namespace LibTheta23
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRel3 LibFormRam LibChi11
  LibSplit23 LibPair23A LibPair23B LibPair23Small LibThetaGenus3

def chi23 (n : Nat) : Int := LibThetaQ.chiQ 23 n

theorem P23' : LibZp.Prime1 (LibEulerCrit.k 10) := LibPrimeB.prime1_of_prime (LibPrimeB.prime_of_isPrimeB (by decide))
theorem P23 : LibPrimePow.Prime 23 := LibPrimeB.prime_of_isPrimeB (by decide)

theorem chi23_cmult : LibDirTwist.CMult LibInt.intR chi23 := LibThetaQ.chiQ_cmult 10 P23'

/-! ### The ramified prime 23 -/

def A0r (x y : Int) : Int × Int := (-x - 12 * y, 2 * x + y)
def B0r (x y : Int) : Int × Int := (x + 12 * y, -(2 * x) - y)
def A1r (x y : Int) : Int × Int := (-x - 6 * y, 4 * x + y)
def B1r (x y : Int) : Int × Int := (x + 6 * y, -(4 * x) - y)

theorem c23 : ((23 : Nat) : Int) = 23 := rfl

theorem ram23_0 (n : Nat) : RF f0 (23 * n) = RF f0 n :=
  ram_gen f0 f0 A0r B0r (p := 23) (by decide) n f0_bound f0_bound
    (fun x y => by unfold A0r; dsimp only; rw [c23]; unfold f0; lib_int)
    (fun x y => by unfold B0r; dsimp only; rw [c23]; unfold f0; lib_int)
    (fun x y => by unfold A0r B0r; dsimp only; rw [c23]; lib_int)
    (fun x y => by unfold A0r B0r; dsimp only; rw [c23]; lib_int)
    (fun x y => by unfold A0r B0r; dsimp only; rw [c23]; lib_int)
    (fun x y => by unfold A0r B0r; dsimp only; rw [c23]; lib_int)
    (fun k a b => by unfold A0r; dsimp only; lib_int)
    (fun k a b => by unfold A0r; dsimp only; lib_int)
    f0_s
    (fun x y h => by
      have h1 : IDv ((23 : Nat) : Int) ((2 * x + y) * (2 * x + y)) :=
        idv_eq (idv_lin h (idv_self ((23 : Nat) : Int)) 4 (-(y * y))) (by rw [c23]; unfold f0; lib_int)
      have h2 := (euclid_int P23.2 h1).elim id id
      show (dB 23 (x + 12 * y) && dB 23 (-(2 * x) - y)) = true
      rw [LibPair23A.dB_t (by decide) (idv_eq (idv_lin h2 (idv_self ((23 : Nat) : Int)) 12 (-x)) (by rw [c23]; lib_int)),
        LibPair23A.dB_t (by decide) (idv_eq (idv_mul_l (-1) h2) (by lib_int))]; rfl)

theorem ram23_1 (n : Nat) : RF f1 (23 * n) = RF f1 n :=
  ram_gen f1 f1 A1r B1r (p := 23) (by decide) n f1_bound f1_bound
    (fun x y => by unfold A1r; dsimp only; rw [c23]; unfold f1; lib_int)
    (fun x y => by unfold B1r; dsimp only; rw [c23]; unfold f1; lib_int)
    (fun x y => by unfold A1r B1r; dsimp only; rw [c23]; lib_int)
    (fun x y => by unfold A1r B1r; dsimp only; rw [c23]; lib_int)
    (fun x y => by unfold A1r B1r; dsimp only; rw [c23]; lib_int)
    (fun x y => by unfold A1r B1r; dsimp only; rw [c23]; lib_int)
    (fun k a b => by unfold A1r; dsimp only; lib_int)
    (fun k a b => by unfold A1r; dsimp only; lib_int)
    f1_s
    (fun x y h => by
      have h1 : IDv ((23 : Nat) : Int) ((4 * x + y) * (4 * x + y)) :=
        idv_eq (idv_lin h (idv_self ((23 : Nat) : Int)) 8 (-(y * y))) (by rw [c23]; unfold f1; lib_int)
      have h2 := (euclid_int P23.2 h1).elim id id
      show (dB 23 (x + 6 * y) && dB 23 (-(4 * x) - y)) = true
      rw [LibPair23A.dB_t (by decide) (idv_eq (idv_lin h2 (idv_self ((23 : Nat) : Int)) 6 (-x)) (by rw [c23]; lib_int)),
        LibPair23A.dB_t (by decide) (idv_eq (idv_mul_l (-1) h2) (by lib_int))]; rfl)

/-! ### Split and inert primes -/

set_option maxRecDepth 100000 in
theorem legB_f1 {x y : Int} {p : Nat} (h : f1 x y = (p : Int)) (hp0 : Nat.beq (md 23 p) 0 = false) :
    QRChain.legB 23 p = true := by
  have h8 : Nat.beq (md 23 8) 0 = false := rfl
  have hm := LibLegMul.legB_mul 10 P23' (LibThetaQ.mk_ne_of 10 h8) (LibThetaQ.mk_ne_of 10 hp0)
  have hsq : IDv ((23 : Nat) : Int) (((8 * p : Nat) : Int) - (((4 * x + y).natAbs * (4 * x + y).natAbs : Nat) : Int)) := by
    refine ⟨y * y, ?_⟩
    rw [← sq_natAbs]
    show 8 * (p : Int) - (4 * x + y) * (4 * x + y) = _
    rw [← h]; unfold f1; rw [c23]; lib_int
  have e := md_eq_of_idv (by decide) hsq
  have hl8p : QRChain.legB 23 (8 * p) = true := by
    rw [LibThetaQ.legB_res 22, e, ← LibThetaQ.legB_res 22]; exact LibThetaQ.legB_sq _ _
  have hl8 : QRChain.legB 23 8 = true := by decide
  have hm' : QRChain.legB 23 (8 * p) = (QRChain.legB 23 8 == QRChain.legB 23 p) := hm
  rw [hm', hl8] at hl8p
  cases hb : QRChain.legB 23 p
  · rw [hb] at hl8p; exact Bool.noConfusion hl8p
  · rfl

theorem f0_nf (x y : Int) : f0 x y = Nf (5 + 1) x y := by unfold f0 Nf; rfl

theorem chi_of_rep {p : Nat} (_hP : LibPrimePow.Prime p) (h23 : Nat.beq (md 23 p) 0 = false)
    (h : ∃ u v : Int, f0 u v = (p : Int) ∨ f1 u v = (p : Int)) : chi23 p = 1 := by
  obtain ⟨u, v, h | h⟩ := h
  · have hl := LibThetaQ.norm_legB 10 P23' 5 rfl (by rw [← f0_nf]; exact h) h23
    unfold chi23 LibThetaQ.chiQ; rw [h23, hl]; rfl
  · have hl := legB_f1 h h23
    unfold chi23 LibThetaQ.chiQ; rw [h23, hl]; rfl

theorem no_root23 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi23 p = -1) :
    ∀ t : Nat, ¬ IDv (p : Int) ((t : Int) * t + t + 6) := fun t ht => by
  rcases LibThetaQ.chiQ_cases 10 p with ⟨h1, _, _⟩ | ⟨_, hne, _⟩ | ⟨h0, _⟩
  · have : chi23 p = 1 := h1
    rw [this] at hc; exact absurd hc (by decide)
  · have := chi_of_rep hP hne (rep_of_root23 hP t ht)
    rw [this] at hc; exact absurd hc (by decide)
  · have : chi23 p = 0 := h0
    rw [this] at hc; exact absurd hc (by decide)

theorem inert23_f0 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi23 p = -1) :
    ∀ x y : Int, IDv (p : Int) (f0 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  cases (show IDv (p : Int) y ∨ ¬ IDv (p : Int) y from by
    cases e : dB p y
    · exact Or.inr (fun h => by rw [dB_of hp0 h] at e; exact Bool.noConfusion e)
    · exact Or.inl (dB_true e)) with
  | inl hy =>
    have hx2 : IDv (p : Int) (x * x) := idv_eq (idv_lin hN hy 1 (-(x + 6 * y))) (by unfold f0; lib_int)
    exact ⟨(euclid_int hP.2 hx2).elim id id, hy⟩
  | inr hy =>
    exfalso
    obtain ⟨w, hw⟩ := inv_mod hP.2 hy
    have ht : IDv (p : Int) ((w * x) * (w * x) + w * x + 6) :=
      idv_eq (idv_lin (idv_mul_l (w * w) hN) hw 1 (-(w * x + 6 * (1 + w * y)))) (by unfold f0; lib_int)
    obtain ⟨tn, htn⟩ := res_nat hp0 (w * x)
    have ht' : IDv (p : Int) ((tn : Int) * tn + tn + 6) :=
      idv_eq (idv_lin ht htn 1 ((tn : Int) + w * x + 1)) (by lib_int)
    exact no_root23 hP hc tn ht'

theorem odd_of_chi {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi23 p = -1) : ¬ IDv (p : Int) 2 := fun h => by
  cases LibSplit23.P2.2 p (idv_natAbs h) with
  | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
  | inr e => rw [e] at hc; exact absurd hc (by decide)

theorem inert23_f1 {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi23 p = -1) :
    ∀ x y : Int, IDv (p : Int) (f1 x y) → IDv (p : Int) x ∧ IDv (p : Int) y := by
  intro x y hN
  obtain ⟨h2x, hy⟩ := inert23_f0 hP hc (2 * x) y (idv_eq (idv_mul_l 2 hN) (by unfold f0 f1; lib_int))
  exact ⟨(euclid_int hP.2 h2x).resolve_left (odd_of_chi hP hc), hy⟩

/-! ### Local data -/

theorem ne23 {p : Nat} (hP : LibPrimePow.Prime p) (hne : Nat.beq (md 23 p) 0 = false) : ¬ IDv (p : Int) 23 := fun h => by
  cases P23.2 p (idv_natAbs h) with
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

/-- **Local data at every prime** for (x² + xy + 6y², 2x² + xy + 3y²). -/
theorem data23 (p : Nat) (hP : LibPrimePow.Prime p) : LocalData3 f0 f1 chi23 p := by
  rcases LibThetaQ.chiQ_cases 10 p with ⟨h1, hne, hl⟩ | ⟨h1, _, _⟩ | ⟨h0, hd⟩
  · have hc : chi23 p = 1 := h1
    cases Nat.decEq p 2 with
    | isTrue e2 => subst e2; exact LocalData3.splitC ⟨pair01_2⟩ ⟨trip_2⟩ hc
    | isFalse n2 =>
      cases Nat.decEq p 3 with
      | isTrue e3 => subst e3; exact LocalData3.splitC ⟨pair01_3⟩ ⟨trip_3⟩ hc
      | isFalse n3 =>
        have hodd : ¬ p ∣ 2 := fun hd2 => by
          cases LibSplit23.P2.2 p hd2 with
          | inl e => rw [e] at hP; exact Nat.lt_irrefl 1 hP.1
          | inr e => exact n2 e
        obtain ⟨m, hm⟩ := LibTheta11.odd_prime_k hP hodd
        have hp1 : LibZp.Prime1 (LibEulerCrit.k m) := LibPrimeB.prime1_of_prime (hm ▸ hP)
        have hPr : FTAChain.Pr ((2 * 5 + 1) + (2 * 5 + 1) + 1) := LibPrimeB.Pr_of_prime P23
        have hpq : LibEulerCrit.k m + 1 ≠ (2 * 5 + 1) + (2 * 5 + 1) + 1 := fun e => by
          rw [← hm] at e; rw [e] at hne; exact Bool.noConfusion hne
        obtain ⟨t, ht⟩ := LibQRRoot.root_q m 5 hp1 hPr hpq (by rw [← hm]; exact hl)
        rw [← hm] at ht
        have h23 := ne23 hP hne
        obtain ⟨u, v, h | h⟩ := rep_of_root23 hP t ht
        · exact LocalData3.splitP ⟨pair00 h hP.1 hP.2 h23⟩ ⟨pair11 h hP.1 hP.2 h23⟩ hc
        · exact LocalData3.splitC ⟨pair01 h hP.1 hP.2 (ne6 hP n2 n3) h23⟩ ⟨trip h hP.1 hP.2 (ne6 hP n2 n3) h23⟩ hc
  · exact LocalData3.inert (inert23_f0 hP h1) (inert23_f1 hP h1) h1
  · have e : p = 23 := by
      cases hP.2 23 hd with
      | inl e => exact absurd e (by decide)
      | inr e => exact e.symm
    subst e
    exact LocalData3.ram (fun n => ⟨ram23_0 n, ram23_1 n⟩) h0

theorem RF0_one : RF f0 1 = 2 := by decide
theorem RF1_one : RF f1 1 = 0 := by decide

/-- **Theta series of discriminant −23.** n > 0 ⇒ r₀(n) + 2r₁(n) = 2Σ_{d∣n} (d/23). -/
theorem theta23 {n : Nat} (hn : 0 < n) :
    R f0 f1 n = 2 * LibEisGen.e LibInt.intR chi23 (LibDivFun.one1 LibInt.intR) n :=
  theta_sum3 f0_bound f1_bound f0_s f1_s chi23_cmult RF0_one RF1_one data23 hn

/-- **The weight-one cusp form of level 23 is a Hecke eigenform.** D = r₀ − r₁: 2·(T_p D)(n) = D(p)·D(n). -/
theorem cusp23 {p : Nat} (hP : LibPrimePow.Prime p) (n : Nat) :
    2 * LibHeckeOp.hk LibInt.intR p (chi23 p) (D f0 f1) n = D f0 f1 p * D f0 f1 n :=
  cusp_eig f0_bound f1_bound f0_s f1_s RF0_one RF1_one data23 hP n

end LibTheta23

#print axioms LibTheta23.ram23_0
#print axioms LibTheta23.ram23_1
#print axioms LibTheta23.legB_f1
#print axioms LibTheta23.inert23_f1
#print axioms LibTheta23.data23
#print axioms LibTheta23.theta23
#print axioms LibTheta23.cusp23

#print axioms LibTheta23.P23'
#print axioms LibTheta23.P23
#print axioms LibTheta23.chi23_cmult
#print axioms LibTheta23.c23
#print axioms LibTheta23.f0_nf
#print axioms LibTheta23.chi_of_rep
#print axioms LibTheta23.no_root23
#print axioms LibTheta23.inert23_f0
#print axioms LibTheta23.odd_of_chi
#print axioms LibTheta23.ne23
#print axioms LibTheta23.ne6
#print axioms LibTheta23.RF0_one
#print axioms LibTheta23.RF1_one
