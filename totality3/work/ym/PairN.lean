/-
  ym/PairN — T45, G78m 6f-A′-2a (n ≥ 1): the σ-grouped pairs of the n-th monotonicity sum are nonnegative
  (i) for every σ when 10x ≤ 7, and (ii) for the m-th pair (σ = n + 2 + 2m) as soon as 5x^{4m+1} ≤ 2 — both
  uniformly in n.
  The pair
    pair_n(σ) = (n+2) Σ_{|δ|≤n} (σ²−δ²) x^{σ²+δ²+2n+3} − (n+1) Σ_{|δ′|≤n+1} ((σ+1)²−δ′²) x^{(σ+1)²+δ′²}
  is written in matched form (each negative term next to the positive term one step inward), c = k + m + 1:
    n = 2k     : pairE k m x = headE k m x + Σ_{(t′,r) ∈ pts k} funE m x (t′,r)
    n = 2k + 1 : pairO k m x = headO k m x + Σ_{(t′,r) ∈ pts k} funO m x (t′,r)
  (equality with the σ–δ form checked exactly over ℚ for k ≤ 4, m ≤ 3; the Lean identity is a later step).
    tm3 A B e d x       = A x^e − B x^{e+d+3}
    tm15 A B1 B2 e d x  = A x^e − (B1 x^{e+d+1} + B2 x^{e+d+5})
    domT    d + 3 = d′ + G, 5x^G ≤ 2, 2B ≤ 5A                        ⇒ 0 ≤ tm3
    domT15  d + 1 = d₁ + G, d + 5 = d₅ + G, 5x^G ≤ 2, 2(B1 + B2) ≤ 5A ⇒ 0 ≤ tm15
    domS15  10x ≤ 7, 10x⁵ ≤ 2, 7B1 + 2B2 ≤ 10A                     ⇒ 0 ≤ tm15
    natE, natFE, natFO, natOT, natOS   the coefficient inequalities (small cores by lib_nat_le, then scaled)
    pairE_small, pairO_small   0 ≤ x, 10x ≤ 7 ⇒ 0 ≤ pair (all k, m)
    pairE_tail, pairO_tail     0 ≤ x ≤ 1, 5x^{4m+1} ≤ 2 ⇒ 0 ≤ pair (all k)
  Lean 4 core only, no axioms.
-/
import ym.N0CellD
import ym.GKS2
import ym.SU2Strong4D
import BridgeChain
import lib.NatLe

namespace PairN

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- A x^e − B x^{e+d+3} -/
def tm3 (A B e d : Nat) (x : R) : R :=
  K.add (K.mul (cN K A) (pwR K x e)) (K.neg (K.mul (cN K B) (pwR K x (e + (d + 3)))))

/-- A x^e − (B1 x^{e+d+1} + B2 x^{e+d+5}) -/
def tm15 (A B1 B2 e d : Nat) (x : R) : R :=
  K.add (K.mul (cN K A) (pwR K x e))
    (K.neg (K.add (K.mul (cN K B1) (pwR K x (e + (d + 1)))) (K.mul (cN K B2) (pwR K x (e + (d + 5))))))

/-- inner index list: (t′, r) with t′ + 1 + r = k -/
def pts : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => (k, 0) :: (pts k).map (fun p => (p.1, p.2 + 1))

/-- even n = 2k, centre term (δ = 0 against δ′ = ±1), c = k + m + 1 -/
def headE (k m : Nat) (x : R) : R :=
  tm3 K ((2 * k + 2) * (4 * (k + m + 1) * (k + m + 1))) ((2 * k + 1) * (8 * (k + m + 1) * (k + m + 1 + 1)))
    (4 * (k + m + 1) * (k + m + 1) + 4 * k + 3) (4 * m) x

/-- even n, the twin terms δ = ±t (t = t′ + 1) against δ′ = ±(t + 1) -/
def funE (m : Nat) (x : R) (p : Nat × Nat) : R :=
  tm3 K (8 * (2 * (p.1 + 1 + p.2) + 2) * (p.2 + 1 + m) * (2 * (p.1 + 1) + p.2 + m + 1))
    (8 * (2 * (p.1 + 1 + p.2) + 1) * (p.2 + 1 + m) * (2 * (p.1 + 1) + p.2 + m + 1 + 1))
    (4 * (p.1 + 1 + p.2 + m + 1) * (p.1 + 1 + p.2 + m + 1) + 4 * (p.1 + 1) * (p.1 + 1) + 4 * (p.1 + 1 + p.2) + 3)
    (4 * m + 4 * (p.1 + 1)) x

/-- odd n = 2k + 1, the twin centre terms against δ′ = 0 and δ′ = ±2, c = k + m + 1 -/
def headO (k m : Nat) (x : R) : R :=
  tm15 K ((2 * k + 3) * (8 * (k + m + 1) * (k + m + 1 + 1))) ((2 * k + 2) * (4 * (k + m + 1 + 1) * (k + m + 1 + 1)))
    ((2 * k + 2) * (8 * (k + m + 1) * (k + m + 1 + 2)))
    (4 * (k + m + 1) * (k + m + 1) + 4 * (k + m + 1) + 4 * k + 7) (4 * m) x

/-- odd n, the twin terms (t = t′ + 1) against δ′ = ±(2t + 2) -/
def funO (m : Nat) (x : R) (p : Nat × Nat) : R :=
  tm3 K (8 * (2 * (p.1 + 1 + p.2) + 3) * (p.2 + 1 + m) * (2 * (p.1 + 1) + p.2 + m + 1 + 1))
    (8 * (2 * (p.1 + 1 + p.2) + 2) * (p.2 + 1 + m) * (2 * (p.1 + 1) + p.2 + m + 1 + 1 + 1))
    (4 * (p.1 + 1 + p.2 + m + 1) * (p.1 + 1 + p.2 + m + 1) + 4 * (p.1 + 1 + p.2 + m + 1) + 2
      + 4 * (p.1 + 1) * (p.1 + 1) + 4 * (p.1 + 1) + 4 * (p.1 + 1 + p.2) + 5)
    (4 * m + 4 * (p.1 + 1) + 2) x

def pairE (k m : Nat) (x : R) : R := K.add (headE K k m x) (sumK K (funE K m x) (pts k))

def pairO (k m : Nat) (x : R) : R := K.add (headO K k m x) (sumK K (funO K m x) (pts k))

/-! ## coefficient inequalities (cores kept small for lib_nat_le) -/

theorem natE (k m : Nat) :
    2 * ((2 * k + 1) * (8 * (k + m + 1) * (k + m + 1 + 1))) ≤ 5 * ((2 * k + 2) * (4 * (k + m + 1) * (k + m + 1))) := by
  have core : 4 * ((2 * k + 1) * (k + m + 1 + 1)) ≤ 5 * ((2 * k + 2) * (k + m + 1)) := by lib_nat_le
  generalize k + m + 1 = c at core ⊢
  have s := Nat.mul_le_mul_left (4 * c) core
  exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans s (Nat.le_of_eq (by lib_nat)))

theorem natFE (a y s : Nat) :
    2 * (8 * (2 * a + 1) * s * (y + 1 + 1)) ≤ 5 * (8 * (2 * a + 2) * s * (y + 1)) := by
  have core : 2 * ((2 * a + 1) * (y + 1 + 1)) ≤ 5 * ((2 * a + 2) * (y + 1)) := by lib_nat_le
  have t := Nat.mul_le_mul_left (8 * s) core
  exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans t (Nat.le_of_eq (by lib_nat)))

theorem natFO (a y s : Nat) :
    2 * (8 * (2 * a + 2) * s * (y + 1 + 1)) ≤ 5 * (8 * (2 * a + 3) * s * (y + 1)) := by
  have core : 2 * ((2 * a + 2) * (y + 1 + 1)) ≤ 5 * ((2 * a + 3) * (y + 1)) := by lib_nat_le
  have t := Nat.mul_le_mul_left (8 * s) core
  exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans t (Nat.le_of_eq (by lib_nat)))

theorem natOT (k m : Nat) :
    2 * ((2 * k + 2) * (4 * (k + m + 1 + 1) * (k + m + 1 + 1)) + (2 * k + 2) * (8 * (k + m + 1) * (k + m + 1 + 2)))
      ≤ 5 * ((2 * k + 3) * (8 * (k + m + 1) * (k + m + 1 + 1))) := by
  generalize k + m = c'
  have core : (c' + 1 + 1) * (c' + 1 + 1) + 2 * ((c' + 1) * (c' + 1 + 2)) ≤ 5 * ((c' + 1) * (c' + 1 + 1)) := by
    lib_nat_le
  generalize c' + 1 = c at core ⊢
  have t := Nat.mul_le_mul_left 8 (Nat.mul_le_mul (show 2 * k + 2 ≤ 2 * k + 3 by lib_nat_le) core)
  exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans t (Nat.le_of_eq (by lib_nat)))

theorem natOS (k m : Nat) :
    7 * ((2 * k + 2) * (4 * (k + m + 1 + 1) * (k + m + 1 + 1))) + 2 * ((2 * k + 2) * (8 * (k + m + 1) * (k + m + 1 + 2)))
      ≤ 10 * ((2 * k + 3) * (8 * (k + m + 1) * (k + m + 1 + 1))) := by
  generalize k + m = c'
  have core : 7 * ((c' + 1 + 1) * (c' + 1 + 1)) + 4 * ((c' + 1) * (c' + 1 + 2)) ≤ 20 * ((c' + 1) * (c' + 1 + 1)) := by
    lib_nat_le
  generalize c' + 1 = c at core ⊢
  have t := Nat.mul_le_mul_left 4 (Nat.mul_le_mul (show 2 * k + 2 ≤ 2 * k + 3 by lib_nat_le) core)
  exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans t (Nat.le_of_eq (by lib_nat)))

/-! ## ring-side domination -/

theorem pw3_cN (a : Nat) : pwR K (cN K a) 3 = cN K (a * a * a) := by
  show K.mul (K.mul (K.mul K.one (cN K a)) (cN K a)) (cN K a) = _
  rw [K.one_mul, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K]

theorem pw5_cN (a : Nat) : pwR K (cN K a) 5 = cN K (a * a * a * a * a) := by
  show K.mul (K.mul (K.mul (K.mul (K.mul K.one (cN K a)) (cN K a)) (cN K a)) (cN K a)) (cN K a) = _
  rw [K.one_mul, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K]

theorem domT (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (A B e d G d' : Nat) (hG : d + 3 = d' + G) (hy : O.le (K.mul (cN K 5) (pwR K x G)) (cN K 2))
    (hN : 2 * B ≤ 5 * A) : O.le K.zero (tm3 K A B e d x) := by
  unfold tm3
  rw [hG]
  apply AltSum.le_sub K O
  have pG := ThetaDup5.pw_nn K O x hx0 h1 G
  have pe := ThetaDup5.pw_nn K O x hx0 h1 e
  have pd1 := HeatClass.pw_le_one K O x hx0 hx1 d'
  have cB := SU2CharExp.cN_nn K O h1 B
  have q : O.le (K.mul (pwR K x d') (pwR K x G)) (pwR K x G) := by
    have := O.mul_le_mul_right _ _ _ pd1 pG
    rw [K.one_mul] at this
    exact this
  have bq := N0CellC.mul_le_l K O _ _ _ cB q
  have c5 := N0CellD.one_le_cN K O h1 5 (by decide)
  have bA : O.le (K.mul (cN K B) (pwR K x G)) (cN K A) := by
    apply O.pos_cancel _ _ (cN K 5) (O.le_trans _ _ _ h1 c5) (N0CellD.ne_of_one_le K O h1 h10 _ c5)
    have s1 := N0CellC.mul_le_l K O _ _ _ cB hy
    have s2 := SU2CharExp.cN_mono K O h1 _ _ hN
    rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K] at s2
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s1
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))))
    · generalize cN K B = b; generalize cN K 5 = c; generalize pwR K x G = p; lib_ring
    · generalize cN K B = b; generalize cN K 2 = c; lib_ring
    · generalize cN K A = a; generalize cN K 5 = c; lib_ring
  have all := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ bq bA) pe
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) all
  rw [GKS.pwR_add K x e (d' + G), GKS.pwR_add K x d' G]
  generalize cN K B = b; generalize pwR K x e = u; generalize pwR K x d' = v; generalize pwR K x G = w; lib_ring

theorem domT15 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (A B1 B2 e d G d1 d5 : Nat) (hG1 : d + 1 = d1 + G) (hG5 : d + 5 = d5 + G)
    (hy : O.le (K.mul (cN K 5) (pwR K x G)) (cN K 2)) (hN : 2 * (B1 + B2) ≤ 5 * A) :
    O.le K.zero (tm15 K A B1 B2 e d x) := by
  unfold tm15
  rw [hG1, hG5]
  apply AltSum.le_sub K O
  have pG := ThetaDup5.pw_nn K O x hx0 h1 G
  have pe := ThetaDup5.pw_nn K O x hx0 h1 e
  have q1 : O.le (K.mul (pwR K x d1) (pwR K x G)) (pwR K x G) := by
    have := O.mul_le_mul_right _ _ _ (HeatClass.pw_le_one K O x hx0 hx1 d1) pG
    rw [K.one_mul] at this
    exact this
  have q5 : O.le (K.mul (pwR K x d5) (pwR K x G)) (pwR K x G) := by
    have := O.mul_le_mul_right _ _ _ (HeatClass.pw_le_one K O x hx0 hx1 d5) pG
    rw [K.one_mul] at this
    exact this
  have c1 := SU2CharExp.cN_nn K O h1 B1
  have c2 := SU2CharExp.cN_nn K O h1 B2
  have c12 : O.le K.zero (K.add (cN K B1) (cN K B2)) := by
    have := O.add_le_add _ _ _ _ c1 c2
    rw [K.zero_add] at this
    exact this
  have bq := O.add_le_add _ _ _ _ (N0CellC.mul_le_l K O _ _ _ c1 q1) (N0CellC.mul_le_l K O _ _ _ c2 q5)
  have c5 := N0CellD.one_le_cN K O h1 5 (by decide)
  have bA : O.le (K.add (K.mul (cN K B1) (pwR K x G)) (K.mul (cN K B2) (pwR K x G))) (cN K A) := by
    apply O.pos_cancel _ _ (cN K 5) (O.le_trans _ _ _ h1 c5) (N0CellD.ne_of_one_le K O h1 h10 _ c5)
    have s1 := N0CellC.mul_le_l K O _ _ _ c12 hy
    have s2 := SU2CharExp.cN_mono K O h1 _ _ hN
    rw [SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2Char.cN_add K] at s2
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s1
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))))
    · generalize cN K B1 = b1; generalize cN K B2 = b2; generalize cN K 5 = c; generalize pwR K x G = p; lib_ring
    · generalize cN K B1 = b1; generalize cN K B2 = b2; generalize cN K 2 = c; lib_ring
    · generalize cN K A = a; generalize cN K 5 = c; lib_ring
  have all := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ bq bA) pe
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) all
  rw [GKS.pwR_add K x e (d1 + G), GKS.pwR_add K x e (d5 + G), GKS.pwR_add K x d1 G, GKS.pwR_add K x d5 G]
  generalize cN K B1 = b1; generalize cN K B2 = b2; generalize pwR K x e = u; generalize pwR K x d1 = v1
  generalize pwR K x d5 = v5; generalize pwR K x G = w; lib_ring

theorem domS15 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one)
    (hx : O.le (K.mul (cN K 10) x) (cN K 7)) (h5 : O.le (K.mul (cN K 10) (pwR K x 5)) (cN K 2))
    (A B1 B2 e d : Nat) (hN : 7 * B1 + 2 * B2 ≤ 10 * A) :
    O.le K.zero (tm15 K A B1 B2 e d x) := by
  unfold tm15
  apply AltSum.le_sub K O
  have p5 := ThetaDup5.pw_nn K O x hx0 h1 5
  have pe := ThetaDup5.pw_nn K O x hx0 h1 e
  have pd1 := HeatClass.pw_le_one K O x hx0 hx1 d
  have c1 := SU2CharExp.cN_nn K O h1 B1
  have c2 := SU2CharExp.cN_nn K O h1 B2
  have q1 : O.le (K.mul (pwR K x d) x) x := by
    have := O.mul_le_mul_right _ _ _ pd1 hx0
    rw [K.one_mul] at this
    exact this
  have q5 : O.le (K.mul (pwR K x d) (pwR K x 5)) (pwR K x 5) := by
    have := O.mul_le_mul_right _ _ _ pd1 p5
    rw [K.one_mul] at this
    exact this
  have bq := O.add_le_add _ _ _ _ (N0CellC.mul_le_l K O _ _ _ c1 q1) (N0CellC.mul_le_l K O _ _ _ c2 q5)
  have c10 := N0CellD.one_le_cN K O h1 10 (by decide)
  have bA : O.le (K.add (K.mul (cN K B1) x) (K.mul (cN K B2) (pwR K x 5))) (cN K A) := by
    apply O.pos_cancel _ _ (cN K 10) (O.le_trans _ _ _ h1 c10) (N0CellD.ne_of_one_le K O h1 h10 _ c10)
    have s1 := O.add_le_add _ _ _ _ (N0CellC.mul_le_l K O _ _ _ c1 hx) (N0CellC.mul_le_l K O _ _ _ c2 h5)
    have s2 := SU2CharExp.cN_mono K O h1 _ _ hN
    rw [SU2Char.cN_add K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K, SU2CharExp.cN_mul K] at s2
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s1
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s2 (N0Close.le_eq K O _ _ ?_))))
    · generalize cN K B1 = b1; generalize cN K B2 = b2; generalize cN K 10 = c; generalize pwR K x 5 = p; lib_ring
    · generalize cN K B1 = b1; generalize cN K B2 = b2; generalize cN K 7 = u1; generalize cN K 2 = u2; lib_ring
    · generalize cN K A = a; generalize cN K 10 = c; lib_ring
  have all := O.mul_le_mul_right _ _ _ (O.le_trans _ _ _ bq bA) pe
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) all
  have e1 : pwR K x 1 = x := K.one_mul x
  rw [GKS.pwR_add K x e (d + 1), GKS.pwR_add K x e (d + 5), GKS.pwR_add K x d 1, GKS.pwR_add K x d 5, e1]
  generalize cN K B1 = b1; generalize cN K B2 = b2; generalize pwR K x e = u; generalize pwR K x d = v
  generalize pwR K x 5 = w; lib_ring

/-- 10x ≤ 7 gives x ≤ 1, 5x³ ≤ 2, 10x⁵ ≤ 2 -/
theorem small_facts (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (h7 : O.le (K.mul (cN K 10) x) (cN K 7)) :
    O.le x K.one ∧ O.le (K.mul (cN K 5) (pwR K x 3)) (cN K 2) ∧ O.le (K.mul (cN K 10) (pwR K x 5)) (cN K 2) := by
  have c10 := N0CellD.one_le_cN K O h1 10 (by decide)
  have y0 : O.le K.zero (K.mul (cN K 10) x) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 10) hx0
  refine ⟨?_, ?_, ?_⟩
  · apply O.pos_cancel _ _ (cN K 10) (O.le_trans _ _ _ h1 c10) (N0CellD.ne_of_one_le K O h1 h10 _ c10)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ (K.mul_comm _ _)) (O.le_trans _ _ _ h7
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 7 10 (by decide)) (N0Close.le_eq K O _ _ (K.one_mul _).symm)))
  · have pm := SU2Strong4D.pw_mono K O h1 _ _ y0 h7 3
    rw [GKS2.pwR_mul K, pw3_cN K, pw3_cN K] at pm
    have c200 := N0CellD.one_le_cN K O h1 200 (by decide)
    apply O.pos_cancel _ _ (cN K 200) (O.le_trans _ _ _ h1 c200) (N0CellD.ne_of_one_le K O h1 h10 _ c200)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ pm
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 (7 * 7 * 7) 400 (by decide)) (N0Close.le_eq K O _ _ ?_)))
    · rw [show cN K (10 * 10 * 10) = K.mul (cN K 5) (cN K 200) from SU2CharExp.cN_mul K 5 200]
      generalize cN K 5 = a; generalize cN K 200 = b; generalize pwR K x 3 = p; lib_ring
    · exact SU2CharExp.cN_mul K 2 200
  · have pm := SU2Strong4D.pw_mono K O h1 _ _ y0 h7 5
    rw [GKS2.pwR_mul K, pw5_cN K, pw5_cN K] at pm
    have c4 := N0CellD.one_le_cN K O h1 10000 (by decide)
    apply O.pos_cancel _ _ (cN K 10000) (O.le_trans _ _ _ h1 c4) (N0CellD.ne_of_one_le K O h1 h10 _ c4)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ pm
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 (7 * 7 * 7 * 7 * 7) 20000 (by decide)) (N0Close.le_eq K O _ _ ?_)))
    · rw [show cN K (10 * 10 * 10 * 10 * 10) = K.mul (cN K 10) (cN K 10000) from SU2CharExp.cN_mul K 10 10000]
      generalize cN K 10 = a; generalize cN K 10000 = b; generalize pwR K x 5 = p; lib_ring
    · exact SU2CharExp.cN_mul K 2 10000

/-! ## the pairs -/

/-- **6f-A′-2a (even n = 2k, small x)**: 10x ≤ 7 ⇒ every σ-grouped pair is ≥ 0 -/
theorem pairE_small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (h7 : O.le (K.mul (cN K 10) x) (cN K 7)) (k m : Nat) : O.le K.zero (pairE K k m x) := by
  have f := small_facts K O h1 h10 x hx0 h7
  unfold pairE
  have hh : O.le K.zero (headE K k m x) := by
    unfold headE
    exact domT K O h1 h10 x hx0 f.1 _ _ _ _ 3 (4 * m) rfl f.2.1 (natE k m)
  have hf : ∀ p, O.le K.zero (funE K m x p) := fun p => by
    unfold funE
    exact domT K O h1 h10 x hx0 f.1 _ _ _ _ 3 (4 * m + 4 * (p.1 + 1)) rfl f.2.1
      (natFE (p.1 + 1 + p.2) (2 * (p.1 + 1) + p.2 + m) (p.2 + 1 + m))
  have := O.add_le_add _ _ _ _ hh (BridgeChain.zero_le_sum K O _ hf (pts k))
  rw [K.zero_add] at this
  exact this

/-- **6f-A′-2a (odd n = 2k + 1, small x)**: 10x ≤ 7 ⇒ every σ-grouped pair is ≥ 0 -/
theorem pairO_small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (h7 : O.le (K.mul (cN K 10) x) (cN K 7)) (k m : Nat) : O.le K.zero (pairO K k m x) := by
  have f := small_facts K O h1 h10 x hx0 h7
  unfold pairO
  have hh : O.le K.zero (headO K k m x) := by
    unfold headO
    exact domS15 K O h1 h10 x hx0 f.1 h7 f.2.2 _ _ _ _ _ (natOS k m)
  have hf : ∀ p, O.le K.zero (funO K m x p) := fun p => by
    unfold funO
    exact domT K O h1 h10 x hx0 f.1 _ _ _ _ 3 (4 * m + 4 * (p.1 + 1) + 2) rfl f.2.1
      (natFO (p.1 + 1 + p.2) (2 * (p.1 + 1) + p.2 + m + 1) (p.2 + 1 + m))
  have := O.add_le_add _ _ _ _ hh (BridgeChain.zero_le_sum K O _ hf (pts k))
  rw [K.zero_add] at this
  exact this

/-- **6f-A′-2a′ (even n = 2k, tail)**: 5x^{4m+1} ≤ 2 ⇒ the m-th pair is ≥ 0 -/
theorem pairE_tail (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (k m : Nat) (hy : O.le (K.mul (cN K 5) (pwR K x (4 * m + 1))) (cN K 2)) :
    O.le K.zero (pairE K k m x) := by
  unfold pairE
  have hh : O.le K.zero (headE K k m x) := by
    unfold headE
    exact domT K O h1 h10 x hx0 hx1 _ _ _ _ (4 * m + 1) 2 (by lib_nat) hy (natE k m)
  have hf : ∀ p, O.le K.zero (funE K m x p) := fun p => by
    unfold funE
    exact domT K O h1 h10 x hx0 hx1 _ _ _ _ (4 * m + 1) (4 * (p.1 + 1) + 2) (by lib_nat) hy
      (natFE (p.1 + 1 + p.2) (2 * (p.1 + 1) + p.2 + m) (p.2 + 1 + m))
  have := O.add_le_add _ _ _ _ hh (BridgeChain.zero_le_sum K O _ hf (pts k))
  rw [K.zero_add] at this
  exact this

/-- **6f-A′-2a′ (odd n = 2k + 1, tail)**: 5x^{4m+1} ≤ 2 ⇒ the m-th pair is ≥ 0 -/
theorem pairO_tail (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (hx0 : O.le K.zero x)
    (hx1 : O.le x K.one) (k m : Nat) (hy : O.le (K.mul (cN K 5) (pwR K x (4 * m + 1))) (cN K 2)) :
    O.le K.zero (pairO K k m x) := by
  unfold pairO
  have hh : O.le K.zero (headO K k m x) := by
    unfold headO
    exact domT15 K O h1 h10 x hx0 hx1 _ _ _ _ _ (4 * m + 1) 0 4 (by lib_nat) (by lib_nat) hy (natOT k m)
  have hf : ∀ p, O.le K.zero (funO K m x p) := fun p => by
    unfold funO
    exact domT K O h1 h10 x hx0 hx1 _ _ _ _ (4 * m + 1) (4 * (p.1 + 1) + 4) (by lib_nat) hy
      (natFO (p.1 + 1 + p.2) (2 * (p.1 + 1) + p.2 + m + 1) (p.2 + 1 + m))
  have := O.add_le_add _ _ _ _ hh (BridgeChain.zero_le_sum K O _ hf (pts k))
  rw [K.zero_add] at this
  exact this

end PairN

#print axioms PairN.natE
#print axioms PairN.natFE
#print axioms PairN.natFO
#print axioms PairN.natOT
#print axioms PairN.natOS
#print axioms PairN.pw3_cN
#print axioms PairN.pw5_cN
#print axioms PairN.domT
#print axioms PairN.domT15
#print axioms PairN.domS15
#print axioms PairN.small_facts
#print axioms PairN.pairE_small
#print axioms PairN.pairO_small
#print axioms PairN.pairE_tail
#print axioms PairN.pairO_tail
