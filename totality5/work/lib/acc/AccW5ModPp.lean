/-
  lib/acc/AccW5ModPp.lean — T46 shared library, P vs NP cell 5' (round 1605, route F12 for prime powers):
  **NeedW5 ((k+1)^J)** for every odd prime k + 1 and J ≥ 1 (need_w5_pp): for every K, C, d0 there is m ≥ 1 such that
  no layered circuit of ACC gates of modulus (k+1)^J with at most d0 layers and C · m^K wires computes the reachability
  bits of m-layer width-5 graphs. Route: AccW5ParQ.w5_parFq gives a parity formula of depth ≤ H = 1 + 3 d0 and node
  count ≤ 3 (18 q³ (C m^K + 1))^d0; Smolensky's bound for prime powers (AccTPpSize.smol_lowerPpw) with m = 2 m′,
  m′ = 16 ((T k)^E + 1)², E = ((k+1)^J + 3) H, gives 3^T ≤ (k+1)^T ≤ A (T+1)^b (n_le_pp, size_pp), and
  AccW5Mod3.poly_lt picks T with A (T+1)^b < 3^T. This extends need_w5_3 (k = 2, J = 1) to all prime powers p^J,
  p odd; the cell's target remains the composite moduli M = M′!.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5ParQ
import lib.acc.AccTPpSize
import lib.acc.AccW5Mod3

namespace LibAccW5ModPp
open Found.Pnp815 LibAccW5ParF LibAccW5ParQ
open LibAccW5SplitG (CompG AccG w5_monoG)
open LibAccEwParam (pow_mul' mul_pow' pow_add' pow_le_exp one_le_pow)
open LibAccT9Size (wz wz_pos)
open LibAccTPpSize (GJp gjp_pos smol_lowerPpw)

/-- half the number of layers used for a given T. -/
def mhp (k E T : Nat) : Nat := 16 * (((T * k) ^ E + 1) * ((T * k) ^ E + 1))

theorem one_le_mhp (k E T : Nat) : 1 ≤ mhp k E T :=
  Nat.le_trans (by decide : 1 ≤ 16 * (1 * 1))
    (Nat.mul_le_mul_left 16 (Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)))

/-- **the number of layers is polynomial in T.** -/
theorem n_le_pp (k E T : Nat) (hk : 1 ≤ k) : mhp k E T + mhp k E T ≤ 128 * (k ^ E * k ^ E) * (T + 1) ^ (E + E) := by
  have h1 : (T * k) ^ E ≤ k ^ E * (T + 1) ^ E := by
    rw [mul_pow', Nat.mul_comm (T ^ E)]
    exact Nat.mul_le_mul_left _ (LibAccSig3Poly.powL (Nat.le_succ T) E)
  have h2 : 1 ≤ k ^ E * (T + 1) ^ E := Nat.mul_le_mul (one_le_pow k hk E) (one_le_pow (T + 1) (Nat.le_add_left 1 T) E)
  have hb : (T * k) ^ E + 1 ≤ 2 * (k ^ E * (T + 1) ^ E) := by
    have e : 2 * (k ^ E * (T + 1) ^ E) = k ^ E * (T + 1) ^ E + k ^ E * (T + 1) ^ E := by
      generalize k ^ E * (T + 1) ^ E = u; lib_nat
    rw [e]; exact Nat.add_le_add h1 h2
  have hsq := Nat.mul_le_mul hb hb
  have e1 : mhp k E T + mhp k E T = 32 * (((T * k) ^ E + 1) * ((T * k) ^ E + 1)) := by
    show 16 * _ + 16 * _ = _
    generalize ((T * k) ^ E + 1) * ((T * k) ^ E + 1) = u; lib_nat
  rw [e1, pow_add' (T + 1)]
  generalize (T * k) ^ E + 1 = a at hsq ⊢
  generalize k ^ E = p at hsq ⊢
  generalize (T + 1) ^ E = r at hsq ⊢
  have e2 : 2 * (p * r) * (2 * (p * r)) = 4 * ((p * p) * (r * r)) := by lib_nat
  rw [e2] at hsq
  exact Nat.le_trans (Nat.mul_le_mul_left 32 hsq) (Nat.le_of_eq (by lib_nat))

/-- **the size bound is polynomial in T.** -/
theorem size_pp (G C K d0 P n c Z : Nat) (hn1 : 1 ≤ n) (hn : n ≤ c * Z) :
    4 * (9 * (G * (C * n ^ K + 1)) ^ d0) ^ P ≤ 4 * (9 * (G * (C + 1) * c ^ K) ^ d0) ^ P * ((Z ^ K) ^ d0) ^ P := by
  have hnK : n ^ K ≤ c ^ K * Z ^ K := by rw [← mul_pow']; exact LibAccSig3Poly.powL hn K
  have hc1 : 1 ≤ c ^ K * Z ^ K := Nat.le_trans (one_le_pow _ hn1 K) hnK
  have hW : G * (C * n ^ K + 1) ≤ G * (C + 1) * c ^ K * Z ^ K := by
    have h1 : C * n ^ K + 1 ≤ C * (c ^ K * Z ^ K) + c ^ K * Z ^ K := Nat.add_le_add (Nat.mul_le_mul_left C hnK) hc1
    have e : G * (C * (c ^ K * Z ^ K) + c ^ K * Z ^ K) = G * (C + 1) * c ^ K * Z ^ K := by
      generalize c ^ K = u; generalize Z ^ K = v; lib_nat
    exact Nat.le_trans (Nat.mul_le_mul_left G h1) (Nat.le_of_eq e)
  have hd := LibAccSig3Poly.powL hW d0
  rw [mul_pow' (G * (C + 1) * c ^ K) (Z ^ K) d0] at hd
  have h9 := Nat.mul_le_mul_left 9 hd
  have e9 : 9 * ((G * (C + 1) * c ^ K) ^ d0 * (Z ^ K) ^ d0) = 9 * (G * (C + 1) * c ^ K) ^ d0 * (Z ^ K) ^ d0 := by
    generalize (G * (C + 1) * c ^ K) ^ d0 = u; generalize (Z ^ K) ^ d0 = v; lib_nat
  rw [e9] at h9
  have hP := LibAccSig3Poly.powL h9 P
  rw [mul_pow' (9 * (G * (C + 1) * c ^ K) ^ d0) ((Z ^ K) ^ d0) P] at hP
  have e4 : 4 * ((9 * (G * (C + 1) * c ^ K) ^ d0) ^ P * ((Z ^ K) ^ d0) ^ P) =
      4 * (9 * (G * (C + 1) * c ^ K) ^ d0) ^ P * ((Z ^ K) ^ d0) ^ P := by
    generalize (9 * (G * (C + 1) * c ^ K) ^ d0) ^ P = u; generalize ((Z ^ K) ^ d0) ^ P = v; lib_nat
  exact Nat.le_trans (Nat.mul_le_mul_left 4 hP) (Nat.le_of_eq e4)

/-- **Smolensky for prime powers applied to a W5 circuit.** -/
theorem smol_w5_pp (k J : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (hJ : 2 ≤ (k + 1) ^ J) (K C d0 T : Nat) (hT : 1 ≤ T)
    (hC : CompG (AccG ((k + 1) ^ J)) (mhp k (((k + 1) ^ J + 3) * (1 + 3 * d0)) T + mhp k (((k + 1) ^ J + 3) * (1 + 3 * d0)) T) d0
      (C * (mhp k (((k + 1) ^ J + 3) * (1 + 3 * d0)) T + mhp k (((k + 1) ^ J + 3) * (1 + 3 * d0)) T) ^ K)) :
    (k + 1) ^ T ≤ 4 * (9 * (18 * (k + 1) ^ J * (k + 1) ^ J * (k + 1) ^ J *
      (C * (mhp k (((k + 1) ^ J + 3) * (1 + 3 * d0)) T + mhp k (((k + 1) ^ J + 3) * (1 + 3 * d0)) T) ^ K + 1)) ^ d0) ^
      (GJp k J ^ (1 + 3 * d0)) := by
  generalize hE : ((k + 1) ^ J + 3) * (1 + 3 * d0) = E at hC ⊢
  generalize hm : mhp k E T = m' at hC ⊢
  obtain ⟨u, hu⟩ := Nat.le.dest (show 1 ≤ m' by rw [← hm]; exact one_le_mhp k E T)
  have en : m' + m' = (u + u) + 2 := by rw [← hu]; lib_nat
  have hC' : CompG (AccG ((k + 1) ^ J)) ((u + u) + 2) d0 (C * (m' + m') ^ K) := by rw [← en]; exact hC
  obtain ⟨K', F, hmF, hKF, hJK, hK2, hd, hs, hev⟩ := w5_parFq k J (u + u) d0 _ hJ hC'
  have hf : ∀ y : List Bool, y.length = m' + m' → evA (LibAccEwAF2.asgB y) F = LibAccF3Par.parX y := by
    intro y hy
    rw [hev, ← en, ← hy]
    exact par_asg y
  have hTk : 1 ≤ T * k := Nat.mul_le_mul hT hk
  have hD : 16 * (((T * k) ^ (((k + 1) ^ J + 3) * dpA F) + 1) * ((T * k) ^ (((k + 1) ^ J + 3) * dpA F) + 1)) ≤ 3 * m' + 1 := by
    have hp' : (T * k) ^ (((k + 1) ^ J + 3) * dpA F) ≤ (T * k) ^ E := by
      rw [← hE]; exact pow_le_exp hTk (Nat.mul_le_mul_left _ hd)
    rw [← hm]
    exact Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul (Nat.succ_le_succ hp') (Nat.succ_le_succ hp')))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) (Nat.le_succ _))
  have hS := smol_lowerPpw k hk hp hO hh m' K' T J hJK hK2 hT F hmF hKF hf hD
  have hw1 : 1 ≤ 3 * wz F := Nat.le_trans (wz_pos F) (Nat.le_mul_of_pos_left _ (by decide))
  have hX : (3 * wz F) ^ (GJp k J ^ dpA F) ≤ (3 * wz F) ^ (GJp k J ^ (1 + 3 * d0)) :=
    pow_le_exp hw1 (pow_le_exp (gjp_pos k J) hd)
  have h9 : 3 * wz F ≤ 9 * (18 * (k + 1) ^ J * (k + 1) ^ J * (k + 1) ^ J * (C * (m' + m') ^ K + 1)) ^ d0 := by
    have := Nat.mul_le_mul_left 3 hs
    exact Nat.le_trans this (Nat.le_of_eq (by
      generalize (18 * (k + 1) ^ J * (k + 1) ^ J * (k + 1) ^ J * (C * (m' + m') ^ K + 1)) ^ d0 = v; lib_nat))
  exact Nat.le_trans hS (Nat.mul_le_mul_left 4 (Nat.le_trans hX (LibAccSig3Poly.powL h9 _)))

/-- **NeedW5 for every odd prime power: no small W5 circuits of ACC gates of modulus p^J.** -/
theorem need_w5_pp (k J : Nat) (hk : 2 ≤ k) (hp : LibZp.Prime1 k) (hO : Int)
    (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1) (hJ : 1 ≤ J) : LibAccW5Need.NeedW5 ((k + 1) ^ J) := by
  intro K C d0
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have hq : 2 ≤ (k + 1) ^ J := Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 3) (Nat.succ_le_succ hk))
    (Nat.le_trans (Nat.le_of_eq (show k + 1 = (k + 1) ^ 1 by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]))
      (pow_le_exp (Nat.le_add_left 1 k) hJ))
  generalize hE : ((k + 1) ^ J + 3) * (1 + 3 * d0) = E
  generalize hG : 18 * (k + 1) ^ J * (k + 1) ^ J * (k + 1) ^ J = G
  generalize hP : GJp k J ^ (1 + 3 * d0) = P
  obtain ⟨T, hT, hlt⟩ := LibAccW5Mod3.poly_lt (4 * (9 * (G * (C + 1) * (128 * (k ^ E * k ^ E)) ^ K) ^ d0) ^ P)
    ((E + E) * K * d0 * P)
  refine ⟨0, mhp k E T + mhp k E T, Nat.le_trans (one_le_mhp k E T) (Nat.le_add_right _ _), fun hC => ?_⟩
  have e1 : (mhp k E T + mhp k E T) ^ (0 + 1) = mhp k E T + mhp k E T := by
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [e1] at hC
  have hC' : CompG (AccG ((k + 1) ^ J)) (mhp k E T + mhp k E T) d0 (C * (mhp k E T + mhp k E T) ^ K) :=
    w5_monoG (AccG ((k + 1) ^ J)) _ _ _ _ _ hC (Nat.le_of_eq (Nat.one_mul d0))
      (Nat.le_of_eq (show 1 * (C * (mhp k E T + mhp k E T) ^ K) = _ from Nat.one_mul _))
  rw [← hE] at hC'
  have hS := smol_w5_pp k J hk1 hp hO hh hq K C d0 T hT hC'
  rw [hE, hG, hP] at hS
  have hsz := size_pp G C K d0 P (mhp k E T + mhp k E T) (128 * (k ^ E * k ^ E)) ((T + 1) ^ (E + E))
    (Nat.le_trans (one_le_mhp k E T) (Nat.le_add_right _ _)) (n_le_pp k E T hk1)
  have eZ : ((((T + 1) ^ (E + E)) ^ K) ^ d0) ^ P = (T + 1) ^ ((E + E) * K * d0 * P) := by
    rw [pow_mul', pow_mul', pow_mul']
    have e : (E + E) * (K * (d0 * P)) = (E + E) * K * d0 * P := by lib_nat
    rw [e]
  rw [eZ] at hsz
  have h3 : 3 ^ T ≤ (k + 1) ^ T := LibAccSig3Poly.powL (Nat.succ_le_succ hk) T
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h3 (Nat.le_trans hS hsz)) hlt)

end LibAccW5ModPp

#print axioms LibAccW5ModPp.one_le_mhp
#print axioms LibAccW5ModPp.n_le_pp
#print axioms LibAccW5ModPp.size_pp
#print axioms LibAccW5ModPp.smol_w5_pp
#print axioms LibAccW5ModPp.need_w5_pp
