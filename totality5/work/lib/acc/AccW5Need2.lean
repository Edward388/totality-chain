/-
  lib/acc/AccW5Need2.lean — T46 shared library, P vs NP cell 5' (round 1635, route F12 for moduli 2^J):
  **NeedW5 (2^J)** for every J >= 1 (need_w5_2pow): for every K, C, d0 there is m >= 1 such that no layered circuit of
  ACC gates of modulus 2^J with at most d0 layers and C * m^K wires computes the reachability bits of m-layer width-5
  graphs. Route: AccW5Mod3F.w5_mod3Fq turns such a circuit into three formulas for the residues of |y| modulo 3 with
  MOD gates of modulus 2^J, depth <= H = 1 + 3 d0 and size <= 3 (18 (2^J)^3 (C m^K + 1))^d0; Smolensky over F_4 for
  moduli 2^j (AccMod3Pow2.mod3_lower2pw) with m = 2 m', m' = 16 ((2T)^E + 2)^2, E = (2^J + 3) H, gives
  3^T <= 2^(2T) <= A (T+1)^b (n_le2, smol_w5_2), and AccW5Mod3.poly_lt picks T with A (T+1)^b < 3^T. Together with
  need_w5_pp (odd prime powers) every prime power modulus is covered; the cell's target remains the composite moduli.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Mod3F
import lib.acc.AccMod3Pow2
import lib.acc.AccW5ModPp

namespace LibAccW5Need2
open Found.Pnp815 LibAccW5Mod3F
open LibAccW5SplitG (CompG AccG w5_monoG)
open LibAccEwParam (pow_mul' mul_pow' pow_add' pow_le_exp one_le_pow)
open LibAccT9Size (wz wz_pos)
open LibAccTPpSize (GJp gjp_pos)

/-- half the number of layers used for a given T. -/
def mh2 (E T : Nat) : Nat := 16 * (((T + T) ^ E + 1 + 1) * ((T + T) ^ E + 1 + 1))

theorem one_le_mh2 (E T : Nat) : 1 ≤ mh2 E T :=
  Nat.le_trans (by decide : 1 ≤ 16 * (1 * 1))
    (Nat.mul_le_mul_left 16 (Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)))

/-- **the number of layers is polynomial in T.** -/
theorem n_le2 (E T : Nat) : mh2 E T + mh2 E T ≤ 288 * (2 ^ E * 2 ^ E) * (T + 1) ^ (E + E) := by
  have h1 : (T + T) ^ E ≤ 2 ^ E * (T + 1) ^ E := by
    rw [← mul_pow']
    exact LibAccSig3Poly.powL (Nat.le_trans (Nat.le_of_eq (by lib_nat : T + T = 2 * T)) (Nat.mul_le_mul_left 2 (Nat.le_succ T))) E
  have h2 : 1 ≤ 2 ^ E * (T + 1) ^ E := Nat.mul_le_mul (one_le_pow 2 (by decide) E) (one_le_pow (T + 1) (Nat.le_add_left 1 T) E)
  have hb : (T + T) ^ E + 1 + 1 ≤ 3 * (2 ^ E * (T + 1) ^ E) := by
    have e : 3 * (2 ^ E * (T + 1) ^ E) = 2 ^ E * (T + 1) ^ E + 2 ^ E * (T + 1) ^ E + 2 ^ E * (T + 1) ^ E := by
      generalize 2 ^ E * (T + 1) ^ E = u; lib_nat
    rw [e]; exact Nat.add_le_add (Nat.add_le_add h1 h2) h2
  have hsq := Nat.mul_le_mul hb hb
  have e1 : mh2 E T + mh2 E T = 32 * (((T + T) ^ E + 1 + 1) * ((T + T) ^ E + 1 + 1)) := by
    show 16 * _ + 16 * _ = _
    generalize ((T + T) ^ E + 1 + 1) * ((T + T) ^ E + 1 + 1) = u; lib_nat
  rw [e1, pow_add' (T + 1)]
  generalize (T + T) ^ E + 1 + 1 = a at hsq ⊢
  generalize 2 ^ E = p at hsq ⊢
  generalize (T + 1) ^ E = r at hsq ⊢
  have e2 : 3 * (p * r) * (3 * (p * r)) = 9 * ((p * p) * (r * r)) := by lib_nat
  rw [e2] at hsq
  exact Nat.le_trans (Nat.mul_le_mul_left 32 hsq) (Nat.le_of_eq (by lib_nat))

/-- **Smolensky over F_4 for moduli 2^j applied to a W5 circuit.** -/
theorem smol_w5_2 (J : Nat) (hJ1 : 1 ≤ J) (K C d0 T : Nat) (hT : 1 ≤ T)
    (hC : CompG (AccG (2 ^ J)) (mh2 ((2 ^ J + 3) * (1 + 3 * d0)) T + mh2 ((2 ^ J + 3) * (1 + 3 * d0)) T) d0
      (C * (mh2 ((2 ^ J + 3) * (1 + 3 * d0)) T + mh2 ((2 ^ J + 3) * (1 + 3 * d0)) T) ^ K)) :
    2 ^ (T + T) ≤ 4 * (3 * (3 * (3 * (18 * 2 ^ J * 2 ^ J * 2 ^ J *
      (C * (mh2 ((2 ^ J + 3) * (1 + 3 * d0)) T + mh2 ((2 ^ J + 3) * (1 + 3 * d0)) T) ^ K + 1)) ^ d0)) ^
      (GJp 1 J ^ (1 + 3 * d0))) := by
  generalize hE : (2 ^ J + 3) * (1 + 3 * d0) = E at hC ⊢
  generalize hm : mh2 E T = m' at hC ⊢
  generalize hW : C * (m' + m') ^ K = W at hC ⊢
  obtain ⟨u, hu⟩ := Nat.le.dest (show 1 ≤ m' by rw [← hm]; exact one_le_mh2 E T)
  have en : m' + m' = (u + u) + 2 := by rw [← hu]; lib_nat
  have hq : 2 ≤ (1 + 1) ^ J := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_exp (by decide) hJ1)
  have hC' : CompG (AccG ((1 + 1) ^ J)) ((u + u) + 2) d0 W := by rw [← en]; exact hC
  obtain ⟨K', F, hJK, hK2, hF⟩ := w5_mod3Fq 1 J (u + u) d0 W hq hC'
  have hs : ∀ r, r < 3 → szA (LibAccTPp.tPp 1 J (F r)) ≤
      (3 * (3 * (18 * 2 ^ J * 2 ^ J * 2 ^ J * (W + 1)) ^ d0)) ^ (GJp 1 J ^ (1 + 3 * d0)) := by
    intro r hr
    obtain ⟨_, _, hd, hw, _⟩ := hF r hr
    have hw1 : 1 ≤ 3 * wz (F r) := Nat.le_trans (wz_pos (F r)) (Nat.le_mul_of_pos_left _ (by decide))
    refine Nat.le_trans (LibAccT9Size.sz_le_wz _) (Nat.le_trans (LibAccTPpSize.wz_tPp 1 J (F r)) ?_)
    refine Nat.le_trans (pow_le_exp hw1 (pow_le_exp (gjp_pos 1 J) hd)) ?_
    exact LibAccSig3Poly.powL (Nat.mul_le_mul_left 3 hw) _
  have hT2 : 1 ≤ T + T := Nat.le_trans hT (Nat.le_add_right T T)
  have hD : 16 * (((T + T) ^ ((2 ^ J + 3) * (1 + 3 * d0)) + 1 + 1) * ((T + T) ^ ((2 ^ J + 3) * (1 + 3 * d0)) + 1 + 1)) ≤
      3 * m' + 1 := by
    rw [hE, ← hm]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) (Nat.le_succ _)
  exact LibAccMod3Pow2.mod3_lower2pw m' K' (T + T) J (1 + 3 * d0) _ hJK hK2 hT2 F
    (fun r hr => (hF r hr).1) (fun r hr => (hF r hr).2.1) (fun r hr => (hF r hr).2.2.1) hs
    (fun r hr y hy => (hF r hr).2.2.2.2 y (hy.trans en)) hD

/-- **NeedW5 for moduli 2^J: no small W5 circuits of ACC gates of modulus 2^J.** -/
theorem need_w5_2pow (J : Nat) (hJ : 1 ≤ J) : LibAccW5Need.NeedW5 (2 ^ J) := by
  intro K C d0
  generalize hE : (2 ^ J + 3) * (1 + 3 * d0) = E
  generalize hG : 18 * 2 ^ J * 2 ^ J * 2 ^ J = G
  generalize hP : GJp 1 J ^ (1 + 3 * d0) = P
  obtain ⟨T, hT, hlt⟩ := LibAccW5Mod3.poly_lt (3 * (4 * (9 * (G * (C + 1) * (288 * (2 ^ E * 2 ^ E)) ^ K) ^ d0) ^ P))
    ((E + E) * K * d0 * P)
  refine ⟨0, mh2 E T + mh2 E T, Nat.le_trans (one_le_mh2 E T) (Nat.le_add_right _ _), fun hC => ?_⟩
  have e1 : (mh2 E T + mh2 E T) ^ (0 + 1) = mh2 E T + mh2 E T := by
    rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [e1] at hC
  have hC' : CompG (AccG (2 ^ J)) (mh2 E T + mh2 E T) d0 (C * (mh2 E T + mh2 E T) ^ K) :=
    w5_monoG (AccG (2 ^ J)) _ _ _ _ _ hC (Nat.le_of_eq (Nat.one_mul d0))
      (Nat.le_of_eq (show 1 * (C * (mh2 E T + mh2 E T) ^ K) = _ from Nat.one_mul _))
  rw [← hE] at hC'
  have hS := smol_w5_2 J hJ K C d0 T hT hC'
  rw [hE, hG, hP] at hS
  have e9 : ∀ Y : Nat, 4 * (3 * (3 * (3 * Y ^ d0)) ^ P) = 3 * (4 * (9 * Y ^ d0) ^ P) := fun Y => by
    have : 3 * (3 * Y ^ d0) = 9 * Y ^ d0 := by generalize Y ^ d0 = v; lib_nat
    rw [this]; generalize (9 * Y ^ d0) ^ P = v; lib_nat
  rw [e9] at hS
  have hsz := LibAccW5ModPp.size_pp G C K d0 P (mh2 E T + mh2 E T) (288 * (2 ^ E * 2 ^ E)) ((T + 1) ^ (E + E))
    (Nat.le_trans (one_le_mh2 E T) (Nat.le_add_right _ _)) (n_le2 E T)
  have eZ : ((((T + 1) ^ (E + E)) ^ K) ^ d0) ^ P = (T + 1) ^ ((E + E) * K * d0 * P) := by
    rw [pow_mul', pow_mul', pow_mul']
    have e : (E + E) * (K * (d0 * P)) = (E + E) * K * d0 * P := by lib_nat
    rw [e]
  rw [eZ] at hsz
  have h3 : 3 ^ T ≤ 2 ^ (T + T) := by
    have e : 2 ^ (T + T) = 4 ^ T := by
      rw [show T + T = 2 * T by lib_nat]; exact (pow_mul' 2 2 T).symm
    rw [e]; exact LibAccSig3Poly.powL (by decide : 3 ≤ 4) T
  have hfin : 3 * (4 * (9 * (G * (C * (mh2 E T + mh2 E T) ^ K + 1)) ^ d0) ^ P) ≤
      3 * (4 * (9 * (G * (C + 1) * (288 * (2 ^ E * 2 ^ E)) ^ K) ^ d0) ^ P) * (T + 1) ^ ((E + E) * K * d0 * P) := by
    refine Nat.le_trans (Nat.mul_le_mul_left 3 hsz) (Nat.le_of_eq ?_)
    generalize 4 * (9 * (G * (C + 1) * (288 * (2 ^ E * 2 ^ E)) ^ K) ^ d0) ^ P = a
    generalize (T + 1) ^ ((E + E) * K * d0 * P) = b
    lib_nat
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h3 (Nat.le_trans hS hfin)) hlt)

end LibAccW5Need2

#print axioms LibAccW5Need2.one_le_mh2
#print axioms LibAccW5Need2.n_le2
#print axioms LibAccW5Need2.smol_w5_2
#print axioms LibAccW5Need2.need_w5_2pow
