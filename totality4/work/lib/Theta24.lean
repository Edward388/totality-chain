/-
  lib/Theta24.lean — T46 shared library (G1552e): the genus theta series of discriminant −24 (class number 2)
  is an Eisenstein series:
      r₁(n) + r₂(n) = 2 Σ_{d ∣ n} χ₋₂₄(d),   r₁ = #{x² + 6y² = n},  r₂ = #{2x² + 3y² = n},  n > 0.

    R n            r₁(n) + r₂(n) (as Int)
    split_R        χ(p) = 1:  p = g₁ (Pair24A) or p = g₂ (Pair24B)
    inert_R        χ(p) = −1: Root24.inert24_g1/g2 + FormRam.inert_*
    ram2, ram3     χ(p) = 0:  p = 2 (I = (2, √−6)) and p = 3 ((3, √−6)), both swap the two forms
    theta24        n > 0 ⇒ R n = 2 · Σ_{d ∣ n} χ₋₂₄(d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pair24B
import lib.FormRam
import lib.HeckeScale

namespace LibTheta24
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibComp24 LibFormCount LibFormRel LibFormRam LibPair24A LibPair24B LibRoot24 LibChi11

def R (n : Nat) : Int := (RF g1 n : Int) + (RF g2 n : Int)

theorem eig_of (a : Nat → Int) {p : Nat} (hp0 : 0 < p) (c : Int)
    (h1 : ∀ n, ¬ p ∣ n → a (p * n) = (c + 1) * a n)
    (h2 : ∀ m, a (p * (p * m)) + c * a m = (c + 1) * a (p * m)) (n : Nat) :
    LibHeckeOp.hk LibInt.intR p (LibInt.intR.mul c (LibDivFun.one1 LibInt.intR p)) a n
      = LibInt.intR.mul (LibInt.intR.add c (LibDivFun.one1 LibInt.intR p)) (a n) := by
  unfold LibHeckeOp.hk
  cases eb : Nat.beq (md p n) 0
  · have hn : ¬ p ∣ n := fun hd => by
      rw [md_zero_of_dvd hp0 hd, LibMod.beq_self] at eb; exact Bool.noConfusion eb
    show a (p * n) + 0 = (c + 1) * a n
    rw [h1 n hn]; lib_int
  · have sn : n = p * dv p n := by
      have s := spec p n
      rw [Nat.eq_of_beq_eq_true eb, Nat.add_zero] at s; exact s
    show a (p * n) + c * 1 * a (dv p n) = (c + 1) * a n
    generalize dv p n = m at sn ⊢
    subst sn
    have e := h2 m
    generalize a (p * (p * m)) = X at e ⊢
    generalize a m = Y at e ⊢
    generalize a (p * m) = Z at e ⊢
    rw [show X = (c + 1) * Z - c * Y by rw [← e]; lib_int]; lib_int

theorem cast2 (x y : Nat) : ((x + y : Nat) : Int) = (x : Int) + (y : Int) := rfl

section Split
variable {p : Nat} (hP : LibPrimePow.Prime p) (h2 : ¬ p ∣ 2) (h3 : ¬ p ∣ 3)

include hP h2 h3 in
theorem split_R {u v : Int} (huv : g1 u v = (p : Int) ∨ g2 u v = (p : Int)) :
    (∀ n, ¬ p ∣ n → R (p * n) = (1 + 1) * R n) ∧ (∀ m, R (p * (p * m)) + 1 * R m = (1 + 1) * R (p * m)) := by
  rcases huv with h | h
  · let P11 := pairA11 h hP.1 hP.2 h2 h3
    let P22 := pairA22 h hP.1 hP.2 h2 h3
    refine ⟨fun n hn => ?_, fun m => ?_⟩
    · unfold R; rw [split_ndvd P11 hn, split_ndvd P22 hn, cast2, cast2]; lib_int
    · have e1 := congrArg (fun z : Nat => (z : Int)) (split_dvd P11 m)
      have e2 := congrArg (fun z : Nat => (z : Int)) (split_dvd P22 m)
      simp only [cast2] at e1 e2
      unfold R
      generalize (RF g1 (p * (p * m)) : Int) = A1 at e1 ⊢
      generalize (RF g1 m : Int) = B1 at e1 ⊢
      generalize (RF g1 (p * m) : Int) = C1 at e1 ⊢
      generalize (RF g2 (p * (p * m)) : Int) = A2 at e2 ⊢
      generalize (RF g2 m : Int) = B2 at e2 ⊢
      generalize (RF g2 (p * m) : Int) = C2 at e2 ⊢
      rw [show A1 = C1 + C1 - B1 by rw [← e1]; lib_int, show A2 = C2 + C2 - B2 by rw [← e2]; lib_int]; lib_int
  · let P12 := pairB12 h hP.1 hP.2 h2 h3
    let P21 := pairB21 h hP.1 hP.2 h2 h3
    refine ⟨fun n hn => ?_, fun m => ?_⟩
    · unfold R; rw [split_ndvd P12 hn, split_ndvd P21 hn, cast2, cast2]; lib_int
    · have e1 := congrArg (fun z : Nat => (z : Int)) (split_dvd P12 m)
      have e2 := congrArg (fun z : Nat => (z : Int)) (split_dvd P21 m)
      simp only [cast2] at e1 e2
      unfold R
      generalize (RF g1 (p * (p * m)) : Int) = A1 at e1 ⊢
      generalize (RF g1 m : Int) = B1 at e1 ⊢
      generalize (RF g1 (p * m) : Int) = C1 at e1 e2 ⊢
      generalize (RF g2 (p * (p * m)) : Int) = A2 at e2 ⊢
      generalize (RF g2 m : Int) = B2 at e2 ⊢
      generalize (RF g2 (p * m) : Int) = C2 at e1 e2 ⊢
      rw [show A1 = C2 + C2 - B1 by rw [← e1]; lib_int, show A2 = C1 + C1 - B2 by rw [← e2]; lib_int]; lib_int

end Split

theorem inert_R {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi24 p = -1) :
    (∀ n, ¬ p ∣ n → R (p * n) = (-1 + 1) * R n) ∧ (∀ m, R (p * (p * m)) + -1 * R m = (-1 + 1) * R (p * m)) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  refine ⟨fun n hn => ?_, fun m => ?_⟩
  · unfold R
    rw [inert_zero hp0 g1_s (inert24_g1 hP hc) hn, inert_zero hp0 g2_s (inert24_g2 hP hc) hn]
    generalize (RF g1 n : Int) = X; generalize (RF g2 n : Int) = Y
    show (0 : Int) + 0 = (-1 + 1) * (X + Y); lib_int
  · unfold R
    rw [inert_scale hp0 g1_s g1_bound (inert24_g1 hP hc) m, inert_scale hp0 g2_s g2_bound (inert24_g2 hP hc) m]
    generalize (RF g1 m : Int) = X; generalize (RF g2 m : Int) = Y
    generalize (RF g1 (p * m) : Int) = Z; generalize (RF g2 (p * m) : Int) = W; lib_int

theorem two_P : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem three_P : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem n2_3 : ¬ 2 ∣ 3 := fun hd => by
  cases three_P.2 2 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)
theorem n3_2 : ¬ 3 ∣ 2 := fun hd => by
  cases two_P.2 3 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)

/-- p = 2: RF g₁ (2n) = RF g₂ n and RF g₂ (2n) = RF g₁ n (I = (2, √−6) swaps the forms) -/
theorem ram2 (n : Nat) : RF g1 (2 * n) = RF g2 n ∧ RF g2 (2 * n) = RF g1 n := by
  refine ⟨ram_gen g1 g2 (AB12 1 0) (BB12 1 0) (p := 2) (by decide) n g1_bound g2_bound
    (fun x y => by unfold AB12 g1 g2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold BB12 g1 g2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun k u v => by unfold AB12; dsimp only; lib_int) (fun k u v => by unfold AB12; dsimp only; lib_int) g2_s
    (fun x y hF => ?_),
    ram_gen g2 g1 (AB21 1 0) (BB21 1 0) (p := 2) (by decide) n g2_bound g1_bound
    (fun x y => by unfold AB21 g1 g2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold BB21 g1 g2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun k u v => by unfold AB21; dsimp only; lib_int) (fun k u v => by unfold AB21; dsimp only; lib_int) g1_s
    (fun x y hF => ?_)⟩
  · have hs : IDv ((2 : Nat) : Int) (x * x) := idv_eq (idv_lin hF (idv_self ((2 : Nat) : Int)) 1 (-(3 * (y * y))))
      (by unfold g1; rw [LibGenus20.c2]; lib_int)
    have hx := (euclid_int two_P.2 hs).elim id id
    show (dB 2 (1 * x + 3 * (0 * y)) && dB 2 (2 * (1 * y) - 0 * x)) = true
    rw [dB_t (by decide) (idv_eq hx (by lib_int)),
      dB_t (by decide) (⟨y, by rw [LibGenus20.c2]; lib_int⟩ : IDv ((2 : Nat) : Int) (2 * (1 * y) - 0 * x))]; rfl
  · have hs : IDv ((2 : Nat) : Int) (3 * (y * y)) := idv_eq (idv_lin hF (idv_self ((2 : Nat) : Int)) 1 (-(x * x)))
      (by unfold g2; rw [LibGenus20.c2]; lib_int)
    have hy : IDv ((2 : Nat) : Int) y := by
      cases euclid_int two_P.2 hs with
      | inl h => exact absurd (idv_natAbs h) n2_3
      | inr h => exact (euclid_int two_P.2 h).elim id id
    show (dB 2 (2 * (1 * x) + 3 * (0 * y)) && dB 2 (1 * y - 0 * x)) = true
    rw [dB_t (by decide) (⟨x, by rw [LibGenus20.c2]; lib_int⟩ : IDv ((2 : Nat) : Int) (2 * (1 * x) + 3 * (0 * y))),
      dB_t (by decide) (idv_eq hy (by lib_int))]; rfl

/-- p = 3: RF g₁ (3n) = RF g₂ n and RF g₂ (3n) = RF g₁ n ((3, √−6) = (√−6)I⁻¹ swaps the forms) -/
theorem ram3 (n : Nat) : RF g1 (3 * n) = RF g2 n ∧ RF g2 (3 * n) = RF g1 n := by
  refine ⟨ram_gen g1 g2 (AB12 0 1) (BB12 0 1) (p := 3) (by decide) n g1_bound g2_bound
    (fun x y => by unfold AB12 g1 g2; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun x y => by unfold BB12 g1 g2; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun k u v => by unfold AB12; dsimp only; lib_int) (fun k u v => by unfold AB12; dsimp only; lib_int) g2_s
    (fun x y hF => ?_),
    ram_gen g2 g1 (AB21 0 1) (BB21 0 1) (p := 3) (by decide) n g2_bound g1_bound
    (fun x y => by unfold AB21 g1 g2; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun x y => by unfold BB21 g1 g2; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c3]; lib_int)
    (fun k u v => by unfold AB21; dsimp only; lib_int) (fun k u v => by unfold AB21; dsimp only; lib_int) g1_s
    (fun x y hF => ?_)⟩
  · have hs : IDv ((3 : Nat) : Int) (x * x) := idv_eq (idv_lin hF (idv_self ((3 : Nat) : Int)) 1 (-(2 * (y * y))))
      (by unfold g1; rw [LibGenus20.c3]; lib_int)
    have hx := (euclid_int three_P.2 hs).elim id id
    show (dB 3 (0 * x + 3 * (1 * y)) && dB 3 (2 * (0 * y) - 1 * x)) = true
    rw [dB_t (by decide) (⟨y, by rw [LibGenus20.c3]; lib_int⟩ : IDv ((3 : Nat) : Int) (0 * x + 3 * (1 * y))),
      dB_t (by decide) (idv_eq (LibNormPiC.idv_mul_l (-1) hx) (by lib_int))]; rfl
  · have hs : IDv ((3 : Nat) : Int) (2 * (x * x)) := idv_eq (idv_lin hF (idv_self ((3 : Nat) : Int)) 1 (-(y * y)))
      (by unfold g2; rw [LibGenus20.c3]; lib_int)
    have hx : IDv ((3 : Nat) : Int) x := by
      cases euclid_int three_P.2 hs with
      | inl h => exact absurd (idv_natAbs h) n3_2
      | inr h => exact (euclid_int three_P.2 h).elim id id
    show (dB 3 (2 * (0 * x) + 3 * (1 * y)) && dB 3 (0 * y - 1 * x)) = true
    rw [dB_t (by decide) (⟨y, by rw [LibGenus20.c3]; lib_int⟩ : IDv ((3 : Nat) : Int) (2 * (0 * x) + 3 * (1 * y))),
      dB_t (by decide) (idv_eq (LibNormPiC.idv_mul_l (-1) hx) (by lib_int))]; rfl

def chkC : Bool := allB 24 (fun r => ieq (F24 r) 1 || ieq (F24 r) (-1) || (ieq (F24 r) 0 && (Nat.beq (md 2 r) 0 || Nat.beq (md 3 r) 0)))

set_option maxRecDepth 100000 in
theorem chkC_true : chkC = true := by decide

theorem chi24_cases (p : Nat) : chi24 p = 1 ∨ chi24 p = -1 ∨ (chi24 p = 0 ∧ (2 ∣ p ∨ 3 ∣ p)) := by
  have t := allB_spec _ _ chkC_true (md 24 p) (md_lt (by decide) p)
  rcases LibTheta11.or3 t with h | h | h
  · exact Or.inl (LibTheta11.ieq_eq h)
  · exact Or.inr (Or.inl (LibTheta11.ieq_eq h))
  · obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split h
    refine Or.inr (Or.inr ⟨LibTheta11.ieq_eq h1, ?_⟩)
    rcases LibGenus20.or2' h2 with e | e
    · exact Or.inl (dvd_of_md_zero (by rw [md2_of_md24]; exact Nat.eq_of_beq_eq_true e))
    · exact Or.inr (dvd_of_md_zero (by rw [md3_of_md24]; exact Nat.eq_of_beq_eq_true e))

theorem prime_eq {p q : Nat} (hP : LibPrimePow.Prime p) (hQ : LibPrimePow.Prime q) (d : q ∣ p) : p = q := by
  cases hP.2 q d with
  | inl e => exact absurd (e ▸ hQ.1) (Nat.lt_irrefl 1)
  | inr e => exact e.symm

theorem not_dvd_of {p q : Nat} (hP : LibPrimePow.Prime p) (hQ : LibPrimePow.Prime q) (h : ¬ q ∣ p) : ¬ p ∣ q := fun hd => by
  cases hQ.2 p hd with
  | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
  | inr e => exact h (by rw [e]; exact ⟨1, (Nat.mul_one q).symm⟩)

theorem swap_eig {p : Nat} (hp0 : 0 < p) (hs : ∀ n, RF g1 (p * n) = RF g2 n ∧ RF g2 (p * n) = RF g1 n) (n : Nat) :
    LibHeckeOp.hk LibInt.intR p (LibInt.intR.mul 0 (LibDivFun.one1 LibInt.intR p)) R n
      = LibInt.intR.mul (LibInt.intR.add 0 (LibDivFun.one1 LibInt.intR p)) (R n) := by
  refine eig_of R hp0 0 (fun n _ => ?_) (fun m => ?_) n
  · unfold R; rw [(hs n).1, (hs n).2]; generalize (RF g1 n : Int) = X; generalize (RF g2 n : Int) = Y; lib_int
  · unfold R; rw [(hs (p * m)).1, (hs (p * m)).2]
    generalize (RF g1 (p * m) : Int) = X; generalize (RF g2 (p * m) : Int) = Y
    generalize (RF g1 m : Int) = Z; generalize (RF g2 m : Int) = W; lib_int

theorem eig24 (p : Nat) (hP : LibPrimePow.Prime p) (n : Nat) :
    LibHeckeOp.hk LibInt.intR p (LibInt.intR.mul (chi24 p) (LibDivFun.one1 LibInt.intR p)) R n
      = LibInt.intR.mul (LibInt.intR.add (chi24 p) (LibDivFun.one1 LibInt.intR p)) (R n) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  rcases chi24_cases p with hc | hc | ⟨hc, hd⟩
  · have h23 := prime_to_6 (n := p) (by rw [hc]; decide)
    obtain ⟨u, v, huv⟩ := split24 hP hc
    have s := split_R hP (not_dvd_of hP two_P h23.1) (not_dvd_of hP three_P h23.2) huv
    rw [hc]; exact eig_of R hp0 1 s.1 s.2 n
  · have s := inert_R hP hc
    rw [hc]; exact eig_of R hp0 (-1) s.1 s.2 n
  · rw [hc]
    rcases hd with d | d
    · have e := prime_eq hP two_P d
      subst e; exact swap_eig hp0 ram2 n
    · have e := prime_eq hP three_P d
      subst e; exact swap_eig hp0 ram3 n

theorem RF1_one : RF g1 1 = 2 := by decide
theorem RF2_one : RF g2 1 = 0 := by decide

theorem R_one : R 1 = 2 := by unfold R; rw [RF1_one, RF2_one]; rfl

/-- **Genus theta series of discriminant −24.** n > 0 ⇒ #{x² + 6y² = n} + #{2x² + 3y² = n} = 2Σ_{d∣n} χ₋₂₄(d). -/
theorem theta24 {n : Nat} (hn : 0 < n) : R n = 2 * LibEisGen.e LibInt.intR chi24 (LibDivFun.one1 LibInt.intR) n := by
  have h := LibHeckeScale.eis_scale LibInt.intR chi24 (LibDivFun.one1 LibInt.intR) chi24_cmult
    (LibEisBridge.one1_cmult LibInt.intR) R eig24 hn
  rw [h, R_one]; rfl

end LibTheta24

#print axioms LibTheta24.split_R
#print axioms LibTheta24.inert_R
#print axioms LibTheta24.ram2
#print axioms LibTheta24.ram3
#print axioms LibTheta24.chi24_cases
#print axioms LibTheta24.eig24
#print axioms LibTheta24.R_one
#print axioms LibTheta24.theta24

#print axioms LibTheta24.eig_of
#print axioms LibTheta24.cast2
#print axioms LibTheta24.two_P
#print axioms LibTheta24.three_P
#print axioms LibTheta24.n2_3
#print axioms LibTheta24.n3_2
#print axioms LibTheta24.chkC_true
#print axioms LibTheta24.prime_eq
#print axioms LibTheta24.not_dvd_of
#print axioms LibTheta24.swap_eig
#print axioms LibTheta24.RF1_one
#print axioms LibTheta24.RF2_one
