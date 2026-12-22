/-
  lib/acc/AccTPpSize.lean — T46 shared library, P vs NP cell 5' (round 267, route (ii) for prime powers p^j): the size
  of the MOD p^j removal, the p-analogue of AccTPSize. The j ≤ J replacement gates weigh ≤ j((3W+3)^(p^J+1)+1)
  (wzL_dlP); with G = 3(p^J+1)+J+1 (GJp),  wz (tPp J f) ≤ (3 · wz f)^(G^(dpA f))  (wz_tPp). With
  AccTPpLow.smol_lowerPp: for an odd prime p, a depth-h formula whose moduli are p^j (j ≤ J ≤ K), fan-in ≤ K (K ≥ 2),
  computing parity on 2m bits has p^t ≤ 4·(3·wz f)^(G^h) whenever 16(((p−1)t)^((p^J+3)h)+1)² ≤ 3m+1 (smol_lowerPpw).
    wzL_dlP, GJp, gjp_pos, mstepP, wz_tPp, wzL_tPp, smol_lowerPpw
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTPpLow
import lib.acc.AccTPSize

namespace LibAccTPpSize
open Found.Pnp815 LibAccMod9 LibAccT9Size LibAccSubsK LibAccTPp LibAccTPpLow LibAccTPSize LibAccF3Ap LibAccF3Par LibAccEwAF2
  LibAccEwAF3 LibAccEwAF4 LibAccF3RS LibAccFpAp

theorem wzL_dlP (k J : Nat) : ∀ j L, j ≤ J → wzL (dlP k j L) ≤ j * ((3 * wzL L + 3) ^ ((k + 1) ^ J + 1) + 1)
  | 0, _, _ => Nat.zero_le _
  | j + 1, L, hj => by
    show (wzL (subsK L ((k + 1) ^ j)) + 1) + wzL (dlP k j L) ≤ (j + 1) * ((3 * wzL L + 3) ^ ((k + 1) ^ J + 1) + 1)
    have ih := wzL_dlP k J j L (Nat.le_of_succ_le hj)
    have h1 : wzL (subsK L ((k + 1) ^ j)) ≤ (3 * wzL L + 3) ^ ((k + 1) ^ J + 1) :=
      Nat.le_trans (wzL_subsK L ((k + 1) ^ j)) (LibAccEwParam.pow_le_exp (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _))
        (Nat.succ_le_succ (LibAccEwParam.pow_le_exp (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_of_succ_le hj))))
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right h1 1) ih) (Nat.le_of_eq ?_)
    generalize (3 * wzL L + 3) ^ ((k + 1) ^ J + 1) = Z; lib_nat

def GJp (k J : Nat) : Nat := 3 * ((k + 1) ^ J + 1) + J + 1

theorem gjp_pos (k J : Nat) : 1 ≤ GJp k J := Nat.succ_le_succ (Nat.zero_le _)

/-- the arithmetic of one MOD p^j gate. -/
theorem mstepP (k Q W E J D : Nat) (hE : 1 ≤ E) (hQ : Q ≤ (3 * W + 1) ^ E)
    (hD : D ≤ J * ((3 * Q + 3) ^ ((k + 1) ^ J + 1) + 1)) : D + 1 ≤ (3 * (W + 1)) ^ (E * GJp k J) := by
  have e3 : 3 * (W + 1) = 3 * W + 3 := by lib_nat
  rw [e3]
  have hX3 : 3 ≤ 3 * W + 3 := Nat.le_add_left 3 _
  have hX1 : 1 ≤ 3 * W + 3 := Nat.le_trans (by decide) hX3
  have hQX : Q ≤ (3 * W + 3) ^ E := Nat.le_trans hQ (LibAccConvClosed.pow_le_base' (Nat.add_le_add_left (by decide : 1 ≤ 3) _) E)
  have hXE : 1 ≤ (3 * W + 3) ^ E := LibAccEwParam.one_le_pow _ hX1 E
  have hZ1 : 1 ≤ (3 * Q + 3) ^ ((k + 1) ^ J + 1) := LibAccEwParam.one_le_pow _ (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _)) _
  have hJ : J + 1 ≤ (3 * W + 3) ^ J := Nat.le_trans (succ_le_pow3 J) (LibAccConvClosed.pow_le_base' hX3 J)
  generalize hNd : (k + 1) ^ J + 1 = N at hD hZ1
  have hGJ : GJp k J = 3 * N + J + 1 := by rw [← hNd]; rfl
  rw [hGJ]
  generalize 3 * W + 3 = X at hX3 hX1 hQX hXE hJ ⊢
  have h3Q : 3 * Q + 3 ≤ X ^ E * X * X := by
    have a : 3 * Q + 3 ≤ 3 * X ^ E + 3 * X ^ E := Nat.add_le_add (Nat.mul_le_mul_left 3 hQX) (Nat.mul_le_mul_left 3 hXE)
    have b : 3 * X ^ E + 3 * X ^ E ≤ X ^ E * 3 * 3 :=
      Nat.le_trans (Nat.le_add_right _ (3 * X ^ E)) (Nat.le_of_eq (by generalize X ^ E = A; lib_nat))
    exact Nat.le_trans (Nat.le_trans a b) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hX3) hX3)
  have hZ : (3 * Q + 3) ^ N ≤ X ^ ((E + 2) * N) := by
    rw [← pow_mul']; exact LibAccConvClosed.pow_le_base' h3Q N
  generalize (3 * Q + 3) ^ N = Z at hD hZ1 hZ
  have s1 : D + 1 ≤ (J + 1) * (Z + Z) := by
    refine Nat.le_trans (Nat.add_le_add_right hD 1) ?_
    have a : J * (Z + 1) + 1 ≤ (J + 1) * (Z + 1) := Nat.le_trans (Nat.le_add_right _ Z) (Nat.le_of_eq (by lib_nat))
    exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.add_le_add_left hZ1 Z))
  have s2 : (J + 1) * (Z + Z) ≤ X ^ J * X * X ^ ((E + 2) * N) := by
    have e2 : (J + 1) * (Z + Z) = (J + 1) * 2 * Z := by lib_nat
    rw [e2]
    exact Nat.mul_le_mul (Nat.mul_le_mul hJ (Nat.le_trans (by decide : 2 ≤ 3) hX3)) hZ
  refine Nat.le_trans s1 (Nat.le_trans s2 ?_)
  show X ^ (J + 1) * X ^ ((E + 2) * N) ≤ X ^ (E * (3 * N + J + 1))
  rw [← LibAccRSRounds.pow_add']
  refine LibAccEwParam.pow_le_exp hX1 ?_
  obtain ⟨e', he⟩ := Nat.le.dest hE
  rw [← he]
  exact Nat.le_trans (Nat.le_add_right _ (2 * e' * N + e' * (J + 1))) (Nat.le_of_eq (by lib_nat))

mutual
/-- **The size of the MOD p^j removal.** -/
theorem wz_tPp (k J : Nat) : ∀ f : AF, wz (tPp k J f) ≤ (3 * wz f) ^ (GJp k J ^ dpA f)
  | .var _ => (by decide : 1 ≤ (3 * 1) ^ 1)
  | .neg f => neg_step (wz f) (wz (tPp k J f)) _ (LibAccEwParam.one_le_pow _ (gjp_pos k J) _) (wz_tPp k J f)
  | .andG l => gateG _ _ _ _ (gjp_pos k J) (wzL_tPp k J l)
  | .orG l => gateG _ _ _ _ (gjp_pos k J) (wzL_tPp k J l)
  | .modG m l => by
    show wzL (dlP k (eP k J m) (tPLp k J l)) + 1 ≤ (3 * (wzL l + 1)) ^ (GJp k J ^ dpL l * GJp k J)
    exact mstepP k _ _ _ J _ (LibAccEwParam.one_le_pow _ (gjp_pos k J) _) (wzL_tPp k J l)
      (Nat.le_trans (wzL_dlP k J _ _ (eP_le k J m)) (Nat.mul_le_mul_right _ (eP_le k J m)))
theorem wzL_tPp (k J : Nat) : ∀ l : AFL, wzL (tPLp k J l) ≤ (3 * wzL l + 1) ^ (GJp k J ^ dpL l)
  | .nil => Nat.zero_le _
  | .cons f l => cons_stepG _ (gjp_pos k J) _ _ _ _ _ _ (wz_tPp k J f) (wzL_tPp k J l) (wz_pos f)
end

/-- **Smolensky's lower bound for prime-power moduli, in the size of f.** -/
theorem smol_lowerPpw (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (m K t J : Nat) (hJ : J ≤ K) (hK2 : 2 ≤ K) (ht : 1 ≤ t) (f : AF) (hm : LibAccTPp.ModPpw k J f) (hK : FanK K f)
    (hf : ∀ y : List Bool, y.length = m + m → evA (asgB y) f = parX y)
    (hD : 16 * (((t * k) ^ (((k + 1) ^ J + 3) * dpA f) + 1) * ((t * k) ^ (((k + 1) ^ J + 3) * dpA f) + 1)) ≤ 3 * m + 1) :
    (k + 1) ^ t ≤ 4 * (3 * wz f) ^ (GJp k J ^ dpA f) :=
  Nat.le_trans (smol_lowerPp k hk hq hO hh m K t J hJ hK2 ht f hm hK hf hD)
    (Nat.mul_le_mul_left 4 (Nat.le_trans (sz_le_wz (tPp k J f)) (wz_tPp k J f)))

end LibAccTPpSize

#print axioms LibAccTPpSize.wzL_dlP
#print axioms LibAccTPpSize.gjp_pos
#print axioms LibAccTPpSize.mstepP
#print axioms LibAccTPpSize.wz_tPp
#print axioms LibAccTPpSize.wzL_tPp
#print axioms LibAccTPpSize.smol_lowerPpw
