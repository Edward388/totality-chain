/-
  lang/ZPDeg3 — a monic integer polynomial of degree 2 without integer roots is irreducible over ℚ; the cyclotomic
  fields ℚ(ζ_4) = ℚ[x]/(x² + 1) and ℚ(ζ_3) = ℚ[x]/(x² + x + 1) as number fields (tool P1a).
  If f = g h with g, h monic of degree 1, g = x + a, h = x + b, then f₀ = a b, f₁ = a + b and x = −a is a root.
    cf_mul_zero, cf_mul_one    the two lowest coefficients of a product
    sum_two                    a + b = 2 ⇒ a = 0 ∨ b = 0 ∨ (a = 1 ∧ b = 1)
    irr_deg2                   Monic f, degZ f = 2, no integer root ⇒ IrrQ f
    noroot_i, noroot_w         r² + 1 ≠ 0, r² + r + 1 ≠ 0 for integers r
    nfI, nfW                   ℚ(i), ℚ(ζ_3)
  Lean 4 core plus lang/NFQ; proofs by hand, no axioms.
-/
import lang.NFQ

namespace ZPDeg3

open NumField ZPDeg ZPDeg2

theorem cf_mul_zero (h : ZP) : ∀ p : ZP, cf (mulZ p h) 0 = cf p 0 * cf h 0
  | [] => by
    show (0 : Int) = 0 * cf h 0
    lib_int
  | c :: p => by
    rw [cf_mul_cons]
    show c * cf h 0 + 0 = c * cf h 0
    lib_int

theorem cf_mul_one (a : Int) (p h : ZP) : cf (mulZ (a :: p) h) 1 = a * cf h 1 + cf p 0 * cf h 0 := by
  rw [cf_mul_cons]
  show a * cf h 1 + cf (mulZ p h) 0 = _
  rw [cf_mul_zero]

theorem sum_two : ∀ a b : Nat, a + b = 2 → a = 0 ∨ b = 0 ∨ (a = 1 ∧ b = 1)
  | 0, _, _ => Or.inl rfl
  | _ + 1, 0, _ => Or.inr (Or.inl rfl)
  | 1, 1, _ => Or.inr (Or.inr ⟨rfl, rfl⟩)
  | a + 1 + 1, b + 1, h => by
    have h2 : a + b + 1 + 1 + 1 = 0 + 1 + 1 := (by lib_nat : a + b + 1 + 1 + 1 = a + 1 + 1 + (b + 1)).trans h
    exact absurd (Nat.succ.inj (Nat.succ.inj h2)) (fun e => Nat.noConfusion e)
  | 1, b + 1 + 1, h => by
    have h2 : b + 1 + 1 + 1 = 0 + 1 + 1 := (by lib_nat : b + 1 + 1 + 1 = 1 + (b + 1 + 1)).trans h
    exact absurd (Nat.succ.inj (Nat.succ.inj h2)) (fun e => Nat.noConfusion e)

/-- a monic g of degree 1 is a :: p with cf p 0 = 1. -/
theorem deg1_shape (g : ZP) (hg : Monic g) (hd : degZ g = 1) :
    Exists fun a : Int => Exists fun p : ZP => g = a :: p ∧ cf p 0 = 1 := by
  have t := monic_top g hg
  rw [hd] at t
  cases g with
  | nil => exact absurd ((cf_nil 1).symm.trans t.2) zero_ne_one'
  | cons a p => exact ⟨a, p, rfl, t.2⟩

/-- **degree 2 without integer roots ⇒ irreducible**. -/
theorem irr_deg2 (f : ZP) (hf : Monic f) (hd : degZ f = 2)
    (hroot : ∀ r : Int, r * r + cf f 1 * r + cf f 0 ≠ 0) : IrrQ f := by
  intro g h hg hh he
  have tf := monic_top f hf
  rw [hd] at tf
  have hv : VanAbove (mulZ g h) 2 := fun i => (he (i + (2 + 1))).trans (tf.1 i)
  have hc : cf (mulZ g h) 2 ≠ 0 := by
    rw [he 2, tf.2]
    exact fun e => zero_ne_one' e.symm
  have d2 := deg_of_top _ _ hv hc
  rw [deg_mul_monic g h hg hh] at d2
  match sum_two _ _ d2 with
  | Or.inl h0 => exact Or.inr h0
  | Or.inr (Or.inl h0) => exact Or.inl h0
  | Or.inr (Or.inr ⟨dh, dg⟩) =>
    match deg1_shape g hg dg, deg1_shape h hh dh with
    | ⟨a, p, hgp, hp⟩, ⟨b, q, hhq, hq⟩ =>
      have th := monic_top h hh
      rw [dh] at th
      have e0 : cf f 0 = a * b := by
        rw [← he 0, hgp, cf_mul_zero, hhq]
        rfl
      have e1 : cf f 1 = a * 1 + 1 * b := by
        rw [← he 1, hgp, cf_mul_one, hp, th.2, hhq]
        rfl
      exact absurd (by rw [e0, e1]; lib_int : (-a) * (-a) + cf f 1 * (-a) + cf f 0 = 0) (hroot (-a))

theorem neg_succ_eq : ∀ n : Nat, Int.negSucc n = -Int.ofNat n - 1
  | 0 => rfl
  | _ + 1 => rfl

/-- r² + 1 ≠ 0. -/
theorem noroot_i (r : Int) : r * r + 0 * r + 1 ≠ 0 := by
  rw [(by lib_int : r * r + 0 * r + 1 = r * r + 1)]
  cases r with
  | ofNat n => exact fun e => Nat.noConfusion (Int.ofNat.inj (e : Int.ofNat (n * n + 1) = Int.ofNat 0))
  | negSucc n => exact fun e => Nat.noConfusion (Int.ofNat.inj (e : Int.ofNat ((n + 1) * (n + 1) + 1) = Int.ofNat 0))

theorem pos_w (n : Nat) : Int.ofNat n * Int.ofNat n + 1 * Int.ofNat n + 1 ≠ 0 :=
  fun e => Nat.noConfusion (Int.ofNat.inj (e : Int.ofNat (n * n + 1 * n + 1) = Int.ofNat 0))

/-- r² + r + 1 ≠ 0. -/
theorem noroot_w (r : Int) : r * r + 1 * r + 1 ≠ 0 := by
  cases r with
  | ofNat n => exact pos_w n
  | negSucc n =>
    rw [neg_succ_eq n,
      (by lib_int : (-Int.ofNat n - 1) * (-Int.ofNat n - 1) + 1 * (-Int.ofNat n - 1) + 1
        = Int.ofNat n * Int.ofNat n + 1 * Int.ofNat n + 1)]
    exact pos_w n

/-- x² + 1. -/
def fI : ZP := [1, 0, 1]
/-- x² + x + 1. -/
def fW : ZP := [1, 1, 1]

/-- ℚ(i) = ℚ(ζ_4). -/
def nfI : NF where
  f := fI
  monic := rfl
  pos := Nat.le_succ 1
  irr := irr_deg2 fI rfl rfl noroot_i

/-- ℚ(ζ_3). -/
def nfW : NF where
  f := fW
  monic := rfl
  pos := Nat.le_succ 1
  irr := irr_deg2 fW rfl rfl noroot_w

end ZPDeg3

#print axioms ZPDeg3.cf_mul_zero
#print axioms ZPDeg3.cf_mul_one
#print axioms ZPDeg3.sum_two
#print axioms ZPDeg3.deg1_shape
#print axioms ZPDeg3.irr_deg2
#print axioms ZPDeg3.neg_succ_eq
#print axioms ZPDeg3.noroot_i
#print axioms ZPDeg3.pos_w
#print axioms ZPDeg3.noroot_w
#print axioms ZPDeg3.fI
#print axioms ZPDeg3.fW
#print axioms ZPDeg3.nfI
#print axioms ZPDeg3.nfW
