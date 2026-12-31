/-
  lib/SqClass.lean — T46 shared library, cycle 81: square classes ℤ∖0 / (squares) and their group structure (agent2 BSD: "group structure of Q*/Q*²").

    sq_dvd             B > 0, B² ∣ Y² ⇒ B ∣ Y                          (quotients by the gcd are coprime + Gauss)
    absN_mul           |xy| = |x||y|
    int_sq_div         b ≠ 0, x·b² = y² ⇒ x is a perfect square                  (including sign)
    SqEq a b           ab is a perfect square (a ~ b; equality in Q*/Q*² on nonzero numbers — the class of a fraction n/d is the class of nd)
    sq_refl, sq_symm, sq_trans (middle ≠ 0)
    sq_mul             a ~ a', b ~ b' ⇒ ab ~ a'b'   (multiplication is well defined on classes)
    sq_sq_one          a² ~ 1                        (every element has order ≤ 2: an elementary abelian 2-group)
    sq_scale           a ~ a·t²   (t ≠ 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RatBase

namespace LibSqClass
open LibInt LibMod LibGcdF LibRat

/-- Quotients by the gcd are coprime. -/
theorem cop_div (a b : Nat) (hb : 0 < b) :
    Cop (dv (gcd a b) a) (dv (gcd a b) b) := by
  have hg0 : 0 < gcd a b := gcd_pos hb
  intro e e1 e2
  obtain ⟨x, hx⟩ := e1
  obtain ⟨y, hy⟩ := e2
  have ha := dvd_spec hg0 (gcd_dvd_left a b)
  have hbb := dvd_spec hg0 (gcd_dvd_right a b)
  have hdg : ∀ d, d ∣ a → d ∣ b → d ∣ gcd a b := fun d => dvd_gcd
  generalize gcd a b = g at hg0 ha hbb hx hy hdg
  have h1 : e * g ∣ a := ⟨x, by rw [ha, hx]; lib_nat⟩
  have h2 : e * g ∣ b := ⟨y, by rw [hbb, hy]; lib_nat⟩
  obtain ⟨z, hz⟩ := hdg _ h1 h2
  have : 1 * g = (e * z) * g := by
    rw [show (e * z) * g = e * g * z by lib_nat, ← hz]; lib_nat
  exact LibGcd.dvd_one' ⟨z, LibBurnside.nat_cancel hg0 1 (e * z) this⟩

/-- **B² ∣ Y² ⇒ B ∣ Y.** -/
theorem sq_dvd {B Y : Nat} (hB : 0 < B) (h : B * B ∣ Y * Y) : B ∣ Y := by
  have hg0 : 0 < gcd Y B := gcd_pos hB
  have hc := cop_div Y B hB
  have hY := dvd_spec hg0 (gcd_dvd_left Y B)
  have hBs := dvd_spec hg0 (gcd_dvd_right Y B)
  generalize dv (gcd Y B) Y = v at hc hY
  generalize dv (gcd Y B) B = u at hc hBs
  generalize gcd Y B = g at hg0 hY hBs
  subst hY; subst hBs
  obtain ⟨c, hcc⟩ := h
  -- v² g² = u² g² c ⇒ v² = u² c
  have hgg : 0 < g * g := LibOrd.pos_mul hg0 hg0
  have e : (v * v) * (g * g) = (u * u * c) * (g * g) := by rw [← show v * g * (v * g) = v * v * (g * g) by lib_nat, hcc]; lib_nat
  have e2 := LibBurnside.nat_cancel hgg _ _ e
  have hu : u ∣ v * v := ⟨u * c, by rw [e2]; lib_nat⟩
  have huv : u ∣ v := LibGcd.gauss (fun d d1 d2 => hc d d2 d1) hu
  have u1 : u = 1 := hc u huv (LibGcd.dvd_refl' u)
  rw [u1]
  exact ⟨v, by lib_nat⟩

theorem absN_negOfNat' : ∀ k, absN (Int.negOfNat k) = k
  | 0 => rfl
  | _ + 1 => rfl

/-- |xy| = |x||y|. -/
theorem absN_mul (x y : Int) : absN (x * y) = absN x * absN y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => rfl
    | negSucc b => show absN (Int.negOfNat (a * (b + 1))) = a * (b + 1); exact absN_negOfNat' _
  | negSucc a =>
    cases y with
    | ofNat b => show absN (Int.negOfNat ((a + 1) * b)) = (a + 1) * b; exact absN_negOfNat' _
    | negSucc b => rfl

theorem sq_ofNat (y : Int) : y * y = Int.ofNat (absN y * absN y) := by
  cases y with
  | ofNat b => rfl
  | negSucc b => rfl

/-- **x·b² = y², b ≠ 0 ⇒ x is a perfect square.** -/
theorem int_sq_div {x b y : Int} (hb : b ≠ 0) (h : x * (b * b) = y * y) : ∃ z, x = z * z := by
  have hB : 0 < absN b := by
    cases b with
    | ofNat k =>
      cases k with
      | zero => exact absurd rfl hb
      | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
    | negSucc k => exact Nat.succ_le_succ (Nat.zero_le k)
  have hn : absN x * (absN b * absN b) = absN y * absN y := by
    rw [← absN_mul, ← absN_mul, ← absN_mul, h]
  have hd : absN b * absN b ∣ absN y * absN y := ⟨absN x, by rw [← hn]; lib_nat⟩
  obtain ⟨Z, hZ⟩ := sq_dvd hB hd
  have hBB : 0 < absN b * absN b := LibOrd.pos_mul hB hB
  have hx : absN x = Z * Z := by
    apply LibBurnside.nat_cancel hBB
    rw [hn, hZ]; lib_nat
  rw [sq_ofNat b, sq_ofNat y] at h
  cases x with
  | ofNat n => exact ⟨Int.ofNat Z, by show Int.ofNat n = Int.ofNat (Z * Z); rw [← hx]; rfl⟩
  | negSucc n =>
    exfalso
    revert h hBB
    generalize absN b * absN b = m
    intro hBB h
    cases m with
    | zero => exact Nat.lt_irrefl 0 hBB
    | succ k =>
      have l : Int.negSucc n * Int.ofNat (k + 1) = Int.negSucc ((n + 1) * k + n) := rfl
      rw [l] at h
      exact Int.noConfusion h

/-! ## Square classes -/

def SqEq (a b : Int) : Prop := ∃ c, a * b = c * c

theorem sq_refl (a : Int) : SqEq a a := ⟨a, rfl⟩

theorem sq_symm {a b : Int} (h : SqEq a b) : SqEq b a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [← hc]; lib_int⟩

theorem sq_trans {a b c : Int} (hb : b ≠ 0) (h1 : SqEq a b) (h2 : SqEq b c) : SqEq a c := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  apply int_sq_div hb (y := u * v)
  calc a * c * (b * b) = (a * b) * (b * c) := by lib_int
    _ = (u * u) * (v * v) := by rw [hu, hv]
    _ = u * v * (u * v) := by lib_int

theorem sq_mul {a a' b b' : Int} (h1 : SqEq a a') (h2 : SqEq b b') : SqEq (a * b) (a' * b') := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨u * v, ?_⟩
  calc a * b * (a' * b') = (a * a') * (b * b') := by lib_int
    _ = (u * u) * (v * v) := by rw [hu, hv]
    _ = u * v * (u * v) := by lib_int

theorem sq_sq_one (a : Int) : SqEq (a * a) 1 := ⟨a, by lib_int⟩

theorem sq_scale (a t : Int) : SqEq a (a * (t * t)) := ⟨a * t, by lib_int⟩

/-- Test: 12 ~ 3; 2 ≁ 3 is out of computational reach, so only the ~ side. -/
example : SqEq 12 3 := ⟨6, by decide⟩

end LibSqClass

#print axioms LibSqClass.cop_div
#print axioms LibSqClass.sq_dvd
#print axioms LibSqClass.int_sq_div
#print axioms LibSqClass.sq_trans
#print axioms LibSqClass.sq_mul

#print axioms LibSqClass.absN_negOfNat'
#print axioms LibSqClass.absN_mul
#print axioms LibSqClass.sq_ofNat
#print axioms LibSqClass.sq_refl
#print axioms LibSqClass.sq_symm
#print axioms LibSqClass.sq_sq_one
#print axioms LibSqClass.sq_scale
