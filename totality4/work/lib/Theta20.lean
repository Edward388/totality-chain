/-
  lib/Theta20.lean — T46 shared library (G1547e2): the genus theta series of discriminant −20 (class number 2)
  is an Eisenstein series:
      r₁(n) + r₂(n) = 2 Σ_{d ∣ n} χ₋₂₀(d),   r₁ = #{x² + 5y² = n},  r₂ = #{2x² + 2xy + 3y² = n},  n > 0.

    R n            r₁(n) + r₂(n) (as Int)
    eig_of         a(pn) = (c+1)a(n) (p ∤ n) and a(p²m) + c·a(m) = (c+1)a(pm)  ⇒  T_p a = (c + 1) a   (c = χ(p))
    split_R        χ(p) = 1:  p = f₁ (Pair20A) or p = f₂ (Pair20B)
    inert_R        χ(p) = −1: Root20.inert20_f1/f2 + FormRam.inert_*
    ram5_R, ram2_R χ(p) = 0:  p = 5 (√−5 ·) and p = 2 (I = (2, 1 + √−5), swaps the two forms)
    R_one          R 1 = 2
    theta20        n > 0 ⇒ R n = 2 · Σ_{d ∣ n} χ₋₂₀(d)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pair20B
import lib.FormRam
import lib.HeckeScale

namespace LibTheta20
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibComp20 LibFormCount LibFormRel LibFormRam LibPair20A LibPair20B LibRoot20 LibChi11

def R (n : Nat) : Int := (RF f1 n : Int) + (RF f2 n : Int)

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
variable {p : Nat} (hP : LibPrimePow.Prime p) (h2 : ¬ p ∣ 2) (h5 : ¬ p ∣ 5)

include hP h2 h5 in
theorem split_R {u v : Int} (huv : f1 u v = (p : Int) ∨ f2 u v = (p : Int)) :
    (∀ n, ¬ p ∣ n → R (p * n) = (1 + 1) * R n) ∧ (∀ m, R (p * (p * m)) + 1 * R m = (1 + 1) * R (p * m)) := by
  rcases huv with h | h
  · let P11 := pairA11 h hP.1 hP.2 h2 h5
    let P22 := pairA22 h hP.1 hP.2 h2 h5
    refine ⟨fun n hn => ?_, fun m => ?_⟩
    · unfold R; rw [split_ndvd P11 hn, split_ndvd P22 hn, cast2, cast2]; lib_int
    · have e1 := congrArg (fun z : Nat => (z : Int)) (split_dvd P11 m)
      have e2 := congrArg (fun z : Nat => (z : Int)) (split_dvd P22 m)
      simp only [cast2] at e1 e2
      unfold R
      generalize (RF f1 (p * (p * m)) : Int) = A1 at e1 ⊢
      generalize (RF f1 m : Int) = B1 at e1 ⊢
      generalize (RF f1 (p * m) : Int) = C1 at e1 ⊢
      generalize (RF f2 (p * (p * m)) : Int) = A2 at e2 ⊢
      generalize (RF f2 m : Int) = B2 at e2 ⊢
      generalize (RF f2 (p * m) : Int) = C2 at e2 ⊢
      rw [show A1 = C1 + C1 - B1 by rw [← e1]; lib_int, show A2 = C2 + C2 - B2 by rw [← e2]; lib_int]; lib_int
  · let P12 := pairB12 h hP.1 hP.2 h2 h5
    let P21 := pairB21 h hP.1 hP.2 h2 h5
    refine ⟨fun n hn => ?_, fun m => ?_⟩
    · unfold R; rw [split_ndvd P12 hn, split_ndvd P21 hn, cast2, cast2]; lib_int
    · have e1 := congrArg (fun z : Nat => (z : Int)) (split_dvd P12 m)
      have e2 := congrArg (fun z : Nat => (z : Int)) (split_dvd P21 m)
      simp only [cast2] at e1 e2
      unfold R
      generalize (RF f1 (p * (p * m)) : Int) = A1 at e1 ⊢
      generalize (RF f1 m : Int) = B1 at e1 ⊢
      generalize (RF f1 (p * m) : Int) = C1 at e1 e2 ⊢
      generalize (RF f2 (p * (p * m)) : Int) = A2 at e2 ⊢
      generalize (RF f2 m : Int) = B2 at e2 ⊢
      generalize (RF f2 (p * m) : Int) = C2 at e1 e2 ⊢
      rw [show A1 = C2 + C2 - B1 by rw [← e1]; lib_int, show A2 = C1 + C1 - B2 by rw [← e2]; lib_int]; lib_int

end Split

theorem inert_R {p : Nat} (hP : LibPrimePow.Prime p) (hc : chi20 p = -1) :
    (∀ n, ¬ p ∣ n → R (p * n) = (-1 + 1) * R n) ∧ (∀ m, R (p * (p * m)) + -1 * R m = (-1 + 1) * R (p * m)) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  refine ⟨fun n hn => ?_, fun m => ?_⟩
  · unfold R
    rw [inert_zero hp0 f1_s (inert20_f1 hP hc) hn, inert_zero hp0 f2_s (inert20_f2 hP hc) hn]
    generalize (RF f1 n : Int) = X; generalize (RF f2 n : Int) = Y
    show (0 : Int) + 0 = (-1 + 1) * (X + Y); lib_int
  · unfold R
    rw [inert_scale hp0 f1_s f1_bound (inert20_f1 hP hc) m, inert_scale hp0 f2_s f2_bound (inert20_f2 hP hc) m]
    generalize (RF f1 m : Int) = X; generalize (RF f2 m : Int) = Y
    generalize (RF f1 (p * m) : Int) = Z; generalize (RF f2 (p * m) : Int) = W; lib_int

theorem five_P : LibPrimePow.Prime 5 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem two_P : LibPrimePow.Prime 2 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem three_P : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)
theorem n5_2 : ¬ 5 ∣ 2 := fun hd => by
  cases two_P.2 5 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)
theorem n2_3 : ¬ 2 ∣ 3 := fun hd => by
  cases three_P.2 2 hd with
  | inl e => exact absurd e (by decide)
  | inr e => exact absurd e (by decide)

/-- p = 5: RF f₁ (5n) = RF f₁ n and RF f₂ (5n) = RF f₂ n -/
theorem ram5 (n : Nat) : RF f1 (5 * n) = RF f1 n ∧ RF f2 (5 * n) = RF f2 n := by
  refine ⟨ram_gen f1 f1 (A11 0 1) (B11 0 1) (p := 5) (by decide) n f1_bound f1_bound
    (fun x y => by unfold A11 f1; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun x y => by unfold B11 f1; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun x y => by unfold A11 B11; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun x y => by unfold A11 B11; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun x y => by unfold A11 B11; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun x y => by unfold A11 B11; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun k u v => by unfold A11; dsimp only; lib_int) (fun k u v => by unfold A11; dsimp only; lib_int) f1_s
    (fun x y hF => ?_),
    ram_gen f2 f2 (A22 0 1) (B22 0 1) (p := 5) (by decide) n f2_bound f2_bound
    (fun x y => by unfold A22 f2; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun x y => by unfold B22 f2; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun x y => by unfold A22 B22; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun x y => by unfold A22 B22; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun x y => by unfold A22 B22; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun x y => by unfold A22 B22; dsimp only; rw [LibGenus20.c5]; lib_int)
    (fun k u v => by unfold A22; dsimp only; lib_int) (fun k u v => by unfold A22; dsimp only; lib_int) f2_s
    (fun x y hF => ?_)⟩
  · have hx2 : IDv ((5 : Nat) : Int) (x * x) := idv_eq (idv_lin hF (idv_self ((5 : Nat) : Int)) 1 (-(y * y)))
      (by unfold f1; rw [LibGenus20.c5]; lib_int)
    have hx := (euclid_int five_P.2 hx2).elim id id
    show (dB 5 (x * 0 + 5 * (y * 1)) && dB 5 (y * 0 - x * 1)) = true
    rw [dB_t (by decide) (⟨y, by rw [LibGenus20.c5]; lib_int⟩ : IDv ((5 : Nat) : Int) (x * 0 + 5 * (y * 1))),
      dB_t (by decide) (idv_eq (LibNormPiC.idv_mul_l (-1) hx) (by lib_int))]; rfl
  · have hs : IDv ((5 : Nat) : Int) (2 * ((x + 3 * y) * (x + 3 * y))) := idv_eq (idv_lin hF (idv_self ((5 : Nat) : Int)) 1 (2 * (x * y) + 3 * (y * y)))
      (by unfold f2; rw [LibGenus20.c5]; lib_int)
    have h3 : IDv ((5 : Nat) : Int) (x + 3 * y) := by
      cases euclid_int five_P.2 hs with
      | inl h => exact absurd (idv_natAbs h) n5_2
      | inr h => exact (euclid_int five_P.2 h).elim id id
    show (dB 5 (0 * x + 1 * x + 3 * (1 * y)) && dB 5 (0 * y - 2 * (1 * x) - 1 * y)) = true
    rw [dB_t (by decide) (idv_eq h3 (by lib_int)),
      dB_t (by decide) (idv_eq (idv_lin h3 (idv_self ((5 : Nat) : Int)) (-2) y) (by rw [LibGenus20.c5]; lib_int))]; rfl

/-- p = 2: RF f₁ (2n) = RF f₂ n and RF f₂ (2n) = RF f₁ n (the class of I = (2, 1 + √−5) swaps the forms) -/
theorem ram2 (n : Nat) : RF f1 (2 * n) = RF f2 n ∧ RF f2 (2 * n) = RF f1 n := by
  refine ⟨ram_gen f1 f2 (AB12 1 0) (BB12 1 0) (p := 2) (by decide) n f1_bound f2_bound
    (fun x y => by unfold AB12 f1 f2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold BB12 f1 f2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB12 BB12; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun k u v => by unfold AB12; dsimp only; lib_int) (fun k u v => by unfold AB12; dsimp only; lib_int) f2_s
    (fun x y hF => ?_),
    ram_gen f2 f1 (AB21 1 0) (BB21 1 0) (p := 2) (by decide) n f2_bound f1_bound
    (fun x y => by unfold AB21 f1 f2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold BB21 f1 f2; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun x y => by unfold AB21 BB21; dsimp only; rw [LibGenus20.c2]; lib_int)
    (fun k u v => by unfold AB21; dsimp only; lib_int) (fun k u v => by unfold AB21; dsimp only; lib_int) f1_s
    (fun x y hF => ?_)⟩
  · have hs : IDv ((2 : Nat) : Int) ((x + y) * (x + y)) := idv_eq (idv_lin hF (idv_self ((2 : Nat) : Int)) 1 (x * y - 2 * (y * y)))
      (by unfold f1; rw [LibGenus20.c2]; lib_int)
    have h3 := (euclid_int two_P.2 hs).elim id id
    show (dB 2 (x * 1 + y * 1 + 3 * (y * 0)) && dB 2 (x * 0 - 2 * (y * 1) - y * 0)) = true
    rw [dB_t (by decide) (idv_eq h3 (by lib_int)),
      dB_t (by decide) (⟨-y, by rw [LibGenus20.c2]; lib_int⟩ : IDv ((2 : Nat) : Int) (x * 0 - 2 * (y * 1) - y * 0))]; rfl
  · have hs : IDv ((2 : Nat) : Int) (3 * (y * y)) := idv_eq (idv_lin hF (idv_self ((2 : Nat) : Int)) 1 (-(x * x + x * y)))
      (by unfold f2; rw [LibGenus20.c2]; lib_int)
    have hy : IDv ((2 : Nat) : Int) y := by
      cases euclid_int two_P.2 hs with
      | inl h => exact absurd (idv_natAbs h) n2_3
      | inr h => exact (euclid_int two_P.2 h).elim id id
    show (dB 2 (2 * (x * 1) + x * 0 + y * 1 + 3 * (y * 0)) && dB 2 (y * 1 - x * 0)) = true
    rw [dB_t (by decide) (idv_eq (idv_lin hy (idv_self ((2 : Nat) : Int)) 1 x) (by rw [LibGenus20.c2]; lib_int)),
      dB_t (by decide) (idv_eq hy (by lib_int))]; rfl

def chkC : Bool := allB 20 (fun r => ieq (F20 r) 1 || ieq (F20 r) (-1) || (ieq (F20 r) 0 && (Nat.beq (md 2 r) 0 || Nat.beq (md 5 r) 0)))

set_option maxRecDepth 100000 in
theorem chkC_true : chkC = true := by decide

theorem chi20_cases (p : Nat) : chi20 p = 1 ∨ chi20 p = -1 ∨ (chi20 p = 0 ∧ (2 ∣ p ∨ 5 ∣ p)) := by
  have t := allB_spec _ _ chkC_true (md 20 p) (md_lt (by decide) p)
  rcases LibTheta11.or3 t with h | h | h
  · exact Or.inl (LibTheta11.ieq_eq h)
  · exact Or.inr (Or.inl (LibTheta11.ieq_eq h))
  · obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split h
    refine Or.inr (Or.inr ⟨LibTheta11.ieq_eq h1, ?_⟩)
    rcases LibGenus20.or2' h2 with e | e
    · exact Or.inl (dvd_of_md_zero (by rw [LibGenus20.md2_of_md20]; exact Nat.eq_of_beq_eq_true e))
    · exact Or.inr (dvd_of_md_zero (by rw [LibGenus20.md5_of_md20]; exact Nat.eq_of_beq_eq_true e))

theorem eig20 (p : Nat) (hP : LibPrimePow.Prime p) (n : Nat) :
    LibHeckeOp.hk LibInt.intR p (LibInt.intR.mul (chi20 p) (LibDivFun.one1 LibInt.intR p)) R n
      = LibInt.intR.mul (LibInt.intR.add (chi20 p) (LibDivFun.one1 LibInt.intR p)) (R n) := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hP.1
  rcases chi20_cases p with hc | hc | ⟨hc, hd⟩
  · have h25 := prime_to_10 (n := p) (by rw [hc]; decide)
    obtain ⟨u, v, huv⟩ := split20 hP hc
    have s := split_R hP (ndvd2 hP h25.1) (fun hd => h25.2 (by
      have p5 := five_P
      cases p5.2 p hd with
      | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
      | inr e => rw [e]; exact ⟨1, rfl⟩)) huv
    rw [hc]; exact eig_of R hp0 1 s.1 s.2 n
  · have s := inert_R hP hc
    rw [hc]; exact eig_of R hp0 (-1) s.1 s.2 n
  · rw [hc]
    have e : p = 2 ∨ p = 5 := by
      rcases hd with d | d
      · cases two_P.2 p (by cases hP.2 2 d with
          | inl e => exact absurd e (by decide)
          | inr e => rw [← e]; exact ⟨1, rfl⟩) with
        | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
        | inr e => exact Or.inl e
      · cases five_P.2 p (by cases hP.2 5 d with
          | inl e => exact absurd e (by decide)
          | inr e => rw [← e]; exact ⟨1, rfl⟩) with
        | inl e => exact absurd (e ▸ hP.1) (Nat.lt_irrefl 1)
        | inr e => exact Or.inr e
    rcases e with e | e <;> subst e
    · refine eig_of R hp0 0 (fun n _ => ?_) (fun m => ?_) n
      · unfold R; rw [(ram2 n).1, (ram2 n).2]; generalize (RF f1 n : Int) = X; generalize (RF f2 n : Int) = Y; lib_int
      · unfold R; rw [(ram2 (2 * m)).1, (ram2 (2 * m)).2]
        generalize (RF f1 (2 * m) : Int) = X; generalize (RF f2 (2 * m) : Int) = Y
        generalize (RF f1 m : Int) = Z; generalize (RF f2 m : Int) = W; lib_int
    · refine eig_of R hp0 0 (fun n _ => ?_) (fun m => ?_) n
      · unfold R; rw [(ram5 n).1, (ram5 n).2]; generalize (RF f1 n : Int) = X; generalize (RF f2 n : Int) = Y; lib_int
      · unfold R; rw [(ram5 (5 * m)).1, (ram5 (5 * m)).2]
        generalize (RF f1 (5 * m) : Int) = X; generalize (RF f2 (5 * m) : Int) = Y
        generalize (RF f1 m : Int) = Z; generalize (RF f2 m : Int) = W; lib_int

theorem RF1_one : RF f1 1 = 2 := by decide
theorem RF2_one : RF f2 1 = 0 := by decide

theorem R_one : R 1 = 2 := by unfold R; rw [RF1_one, RF2_one]; rfl

/-- **Genus theta series of discriminant −20.** n > 0 ⇒ #{x² + 5y² = n} + #{2x² + 2xy + 3y² = n} = 2Σ_{d∣n} χ₋₂₀(d). -/
theorem theta20 {n : Nat} (hn : 0 < n) : R n = 2 * LibEisGen.e LibInt.intR chi20 (LibDivFun.one1 LibInt.intR) n := by
  have h := LibHeckeScale.eis_scale LibInt.intR chi20 (LibDivFun.one1 LibInt.intR) chi20_cmult
    (LibEisBridge.one1_cmult LibInt.intR) R eig20 hn
  rw [h, R_one]; rfl

end LibTheta20

#print axioms LibTheta20.split_R
#print axioms LibTheta20.inert_R
#print axioms LibTheta20.ram5
#print axioms LibTheta20.ram2
#print axioms LibTheta20.chi20_cases
#print axioms LibTheta20.eig20
#print axioms LibTheta20.R_one
#print axioms LibTheta20.theta20

#print axioms LibTheta20.eig_of
#print axioms LibTheta20.cast2
#print axioms LibTheta20.five_P
#print axioms LibTheta20.two_P
#print axioms LibTheta20.three_P
#print axioms LibTheta20.n5_2
#print axioms LibTheta20.n2_3
#print axioms LibTheta20.chkC_true
#print axioms LibTheta20.RF1_one
#print axioms LibTheta20.RF2_one
