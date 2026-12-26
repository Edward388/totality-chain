/-
  lang/LegendreDeuring — LGL Shimura step, piece E9/E10 (the Hasse invariant on the level-2 moduli, checked by
  counting). For the Legendre curve E_λ : y^2 = x (x − 1)(x − λ) over F_p, with a_p(λ) = p + 1 − #E_λ(F_p) (ap, by
  direct count of affine points plus the point at infinity: sqc, legc, npts) and the Hasse polynomial
  H_p(λ) = Σ_(i≤m) C(m, i)^2 λ^i mod p, m = (p − 1)/2 (ch, hsum, Hp), the Igusa congruence
      a_p(λ) − (−1)^m H_p(λ) ≡ 0   (mod p)                                              (igusa_p_λ)
  holds for every λ ∈ F_p − {0, 1} and p = 3, 5, 7, 11, and the supersingular parameters (a_p = 0) are exactly the
  roots of H_p: λ = 2 (p = 3); none (p = 5); 2, 4, 6 (p = 7); 2, 6, 10 (p = 11) (count_p_λ). Deuring's criterion on
  the λ-line, by computation (rfl on closed natural-number terms).
    sqc, legc, npts, ap, ch, pw, hsum, Hp, count_p_λ, igusa_p_λ
  Lean 4 core; proofs by rfl on closed terms, no axioms.
-/

namespace LegendreDeuring

/-- #{y < n : y^2 ≡ v mod p}. -/
def sqc (p v : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sqc p v n + (match Nat.beq ((n * n) % p) (v % p) with
    | true => 1
    | false => 0)

/-- affine points with x < n. -/
def legc (p l : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => legc p l n + sqc p ((n * (n + p - 1) * (n + p - l)) % p) p

/-- #E_λ(F_p), including the point at infinity. -/
def npts (p l : Nat) : Nat := legc p l p + 1

/-- a_p(λ) = p + 1 − #E_λ(F_p). -/
def ap (p l : Nat) : Int := ((p + 1 : Nat) : Int) - ((npts p l : Nat) : Int)

/-- binomial coefficients. -/
def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ch n k + ch n (k + 1)

def pw (l : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => pw l i * l

/-- Σ_(i<r) C(m, i)^2 λ^i. -/
def hsum (m l : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => hsum m l i + ch m i * ch m i * pw l i

/-- the Hasse polynomial H_p(λ) mod p. -/
def Hp (p l : Nat) : Nat := hsum ((p - 1) / 2) l ((p - 1) / 2 + 1) % p

theorem count_3_2 : ap 3 2 = 0 ∧ Hp 3 2 = 0 := And.intro rfl rfl

theorem igusa_3_2 : (ap 3 2 - (-1) * (Hp 3 2 : Int)) % 3 = 0 := rfl

theorem count_5_2 : ap 5 2 = (-2) ∧ Hp 5 2 = 3 := And.intro rfl rfl

theorem igusa_5_2 : (ap 5 2 - (1) * (Hp 5 2 : Int)) % 5 = 0 := rfl

theorem count_5_3 : ap 5 3 = 2 ∧ Hp 5 3 = 2 := And.intro rfl rfl

theorem igusa_5_3 : (ap 5 3 - (1) * (Hp 5 3 : Int)) % 5 = 0 := rfl

theorem count_5_4 : ap 5 4 = (-2) ∧ Hp 5 4 = 3 := And.intro rfl rfl

theorem igusa_5_4 : (ap 5 4 - (1) * (Hp 5 4 : Int)) % 5 = 0 := rfl

theorem count_7_2 : ap 7 2 = 0 ∧ Hp 7 2 = 0 := And.intro rfl rfl

theorem igusa_7_2 : (ap 7 2 - (-1) * (Hp 7 2 : Int)) % 7 = 0 := rfl

theorem count_7_3 : ap 7 3 = 4 ∧ Hp 7 3 = 3 := And.intro rfl rfl

theorem igusa_7_3 : (ap 7 3 - (-1) * (Hp 7 3 : Int)) % 7 = 0 := rfl

theorem count_7_4 : ap 7 4 = 0 ∧ Hp 7 4 = 0 := And.intro rfl rfl

theorem igusa_7_4 : (ap 7 4 - (-1) * (Hp 7 4 : Int)) % 7 = 0 := rfl

theorem count_7_5 : ap 7 5 = (-4) ∧ Hp 7 5 = 4 := And.intro rfl rfl

theorem igusa_7_5 : (ap 7 5 - (-1) * (Hp 7 5 : Int)) % 7 = 0 := rfl

theorem count_7_6 : ap 7 6 = 0 ∧ Hp 7 6 = 0 := And.intro rfl rfl

theorem igusa_7_6 : (ap 7 6 - (-1) * (Hp 7 6 : Int)) % 7 = 0 := rfl

theorem count_11_2 : ap 11 2 = 0 ∧ Hp 11 2 = 0 := And.intro rfl rfl

theorem igusa_11_2 : (ap 11 2 - (-1) * (Hp 11 2 : Int)) % 11 = 0 := rfl

theorem count_11_3 : ap 11 3 = (-4) ∧ Hp 11 3 = 4 := And.intro rfl rfl

theorem igusa_11_3 : (ap 11 3 - (-1) * (Hp 11 3 : Int)) % 11 = 0 := rfl

theorem count_11_4 : ap 11 4 = (-4) ∧ Hp 11 4 = 4 := And.intro rfl rfl

theorem igusa_11_4 : (ap 11 4 - (-1) * (Hp 11 4 : Int)) % 11 = 0 := rfl

theorem count_11_5 : ap 11 5 = 4 ∧ Hp 11 5 = 7 := And.intro rfl rfl

theorem igusa_11_5 : (ap 11 5 - (-1) * (Hp 11 5 : Int)) % 11 = 0 := rfl

theorem count_11_6 : ap 11 6 = 0 ∧ Hp 11 6 = 0 := And.intro rfl rfl

theorem igusa_11_6 : (ap 11 6 - (-1) * (Hp 11 6 : Int)) % 11 = 0 := rfl

theorem count_11_7 : ap 11 7 = (-4) ∧ Hp 11 7 = 4 := And.intro rfl rfl

theorem igusa_11_7 : (ap 11 7 - (-1) * (Hp 11 7 : Int)) % 11 = 0 := rfl

theorem count_11_8 : ap 11 8 = 4 ∧ Hp 11 8 = 7 := And.intro rfl rfl

theorem igusa_11_8 : (ap 11 8 - (-1) * (Hp 11 8 : Int)) % 11 = 0 := rfl

theorem count_11_9 : ap 11 9 = 4 ∧ Hp 11 9 = 7 := And.intro rfl rfl

theorem igusa_11_9 : (ap 11 9 - (-1) * (Hp 11 9 : Int)) % 11 = 0 := rfl

theorem count_11_10 : ap 11 10 = 0 ∧ Hp 11 10 = 0 := And.intro rfl rfl

theorem igusa_11_10 : (ap 11 10 - (-1) * (Hp 11 10 : Int)) % 11 = 0 := rfl

end LegendreDeuring

#print axioms LegendreDeuring.sqc
#print axioms LegendreDeuring.legc
#print axioms LegendreDeuring.npts
#print axioms LegendreDeuring.ap
#print axioms LegendreDeuring.ch
#print axioms LegendreDeuring.pw
#print axioms LegendreDeuring.hsum
#print axioms LegendreDeuring.Hp
#print axioms LegendreDeuring.count_3_2
#print axioms LegendreDeuring.igusa_3_2
#print axioms LegendreDeuring.count_5_2
#print axioms LegendreDeuring.igusa_5_2
#print axioms LegendreDeuring.count_5_3
#print axioms LegendreDeuring.igusa_5_3
#print axioms LegendreDeuring.count_5_4
#print axioms LegendreDeuring.igusa_5_4
#print axioms LegendreDeuring.count_7_2
#print axioms LegendreDeuring.igusa_7_2
#print axioms LegendreDeuring.count_7_3
#print axioms LegendreDeuring.igusa_7_3
#print axioms LegendreDeuring.count_7_4
#print axioms LegendreDeuring.igusa_7_4
#print axioms LegendreDeuring.count_7_5
#print axioms LegendreDeuring.igusa_7_5
#print axioms LegendreDeuring.count_7_6
#print axioms LegendreDeuring.igusa_7_6
#print axioms LegendreDeuring.count_11_2
#print axioms LegendreDeuring.igusa_11_2
#print axioms LegendreDeuring.count_11_3
#print axioms LegendreDeuring.igusa_11_3
#print axioms LegendreDeuring.count_11_4
#print axioms LegendreDeuring.igusa_11_4
#print axioms LegendreDeuring.count_11_5
#print axioms LegendreDeuring.igusa_11_5
#print axioms LegendreDeuring.count_11_6
#print axioms LegendreDeuring.igusa_11_6
#print axioms LegendreDeuring.count_11_7
#print axioms LegendreDeuring.igusa_11_7
#print axioms LegendreDeuring.count_11_8
#print axioms LegendreDeuring.igusa_11_8
#print axioms LegendreDeuring.count_11_9
#print axioms LegendreDeuring.igusa_11_9
#print axioms LegendreDeuring.count_11_10
#print axioms LegendreDeuring.igusa_11_10
