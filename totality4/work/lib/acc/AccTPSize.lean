/-
  lib/acc/AccTPSize.lean — T46 shared library, P vs NP cell 5' (round 249, route (ii) for moduli 3^j): the size of the
  MOD 3^j removal. With the node count wz (AccT9Size): AND-k-subsets of a list of weight W weigh ≤ (3W+3)^(k+1)
  (wzL_subsK); the j ≤ J replacement gates weigh ≤ j((3W+3)^(3^J+1)+1) (wzL_dl); and with G = 3(3^J+1)+J+1,
      wz (tP J f) ≤ (3 · wz f)^(G^(dpA f))                                  (wz_tP)
  — polynomial for constant depth and J. With AccTPLow.smol_lowerP: a depth-h formula whose moduli are 3^j (j ≤ J ≤ K),
  fan-in ≤ K (K ≥ 2), computing parity on 2m bits has 3^t ≤ 4·(3·wz f)^(G^h) whenever
  16((2t)^((3^J+3)h)+1)² ≤ 3m+1 (smol_lowerPw).
    wzL_subsK, wzL_dl, succ_le_pow3, GJ, gj_pos, mstep, gateG, cons_stepG, wz_tP, wzL_tP, smol_lowerPw
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTPLow
import lib.acc.AccT9Size

namespace LibAccTPSize
open Found.Pnp815 LibAccMod9 LibAccT9Size LibAccSubsK LibAccTP LibAccTPLow LibAccF3Ap LibAccF3Par LibAccEwAF2 LibAccEwAF3 LibAccEwAF4 LibAccF3RS

/-- **AND-k-subsets of a list of weight W weigh ≤ (3W+3)^(k+1).** -/
theorem wzL_subsK : ∀ (L : AFL) (k : Nat), wzL (subsK L k) ≤ (3 * wzL L + 3) ^ (k + 1)
  | .nil, 0 => by decide
  | .nil, _ + 1 => Nat.zero_le _
  | .cons f l, 0 =>
    LibAccEwParam.one_le_pow _ (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _)) _
  | .cons f l, k + 1 => by
    show wzL (appL (mapA f (subsK l k)) (subsK l (k + 1))) ≤ (3 * (wz f + wzL l) + 3) ^ (k + 1 + 1)
    rw [wzL_app, wzL_mapA]
    have hS := wzL_subsK l k
    have hS' := wzL_subsK l (k + 1)
    have hn := len_le_wz (subsK l k)
    obtain ⟨a', ea⟩ := Nat.le.dest (wz_pos f)
    rw [← ea]
    have e : 3 * (1 + a' + wzL l) + 3 = (3 * wzL l + 3) + 3 * (1 + a') := by lib_nat
    rw [e]
    generalize lenL (subsK l k) = n at hn ⊢
    generalize wzL (subsK l (k + 1)) = S' at hS' ⊢
    generalize wzL (subsK l k) = S at hS hn ⊢
    generalize 3 * wzL l + 3 = Y at hS hS' ⊢
    have hS'' : S' ≤ Y ^ (k + 1) * Y := hS'
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right (Y + 3 * (1 + a'))
      (LibAccConvClosed.pow_le_base' (Nat.le_add_right Y (3 * (1 + a'))) (k + 1)))
    generalize Y ^ (k + 1) = P at hS hS'' ⊢
    have h1 : n * (1 + a' + 1) + S + S' ≤ P * (1 + a' + 1) + P + P * Y :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_trans hn hS)) hS) hS''
    exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ (P * (2 * a'))) (Nat.le_of_eq (by lib_nat)))

theorem wzL_dl (J : Nat) : ∀ j L, j ≤ J → wzL (dl j L) ≤ j * ((3 * wzL L + 3) ^ (3 ^ J + 1) + 1)
  | 0, _, _ => Nat.zero_le _
  | j + 1, L, hj => by
    show (wzL (subsK L (3 ^ j)) + 1) + wzL (dl j L) ≤ (j + 1) * ((3 * wzL L + 3) ^ (3 ^ J + 1) + 1)
    have ih := wzL_dl J j L (Nat.le_of_succ_le hj)
    have h1 : wzL (subsK L (3 ^ j)) ≤ (3 * wzL L + 3) ^ (3 ^ J + 1) :=
      Nat.le_trans (wzL_subsK L (3 ^ j)) (LibAccEwParam.pow_le_exp (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _))
        (Nat.succ_le_succ (LibAccEwParam.pow_le_exp (by decide) (Nat.le_of_succ_le hj))))
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right h1 1) ih) (Nat.le_of_eq ?_)
    generalize (3 * wzL L + 3) ^ (3 ^ J + 1) = Z; lib_nat

theorem succ_le_pow3 : ∀ J, J + 1 ≤ 3 ^ J
  | 0 => Nat.le_refl 1
  | J + 1 => by
    have ih := succ_le_pow3 J
    show J + 1 + 1 ≤ 3 ^ J * 3
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (J + J + 1)) (Nat.le_of_eq (by lib_nat))) (Nat.mul_le_mul_right 3 ih)

def GJ (J : Nat) : Nat := 3 * (3 ^ J + 1) + J + 1

theorem gj_pos (J : Nat) : 1 ≤ GJ J := Nat.succ_le_succ (Nat.zero_le _)

/-- the arithmetic of one MOD 3^j gate. -/
theorem mstep (Q W E J D : Nat) (hE : 1 ≤ E) (hQ : Q ≤ (3 * W + 1) ^ E)
    (hD : D ≤ J * ((3 * Q + 3) ^ (3 ^ J + 1) + 1)) : D + 1 ≤ (3 * (W + 1)) ^ (E * GJ J) := by
  have e3 : 3 * (W + 1) = 3 * W + 3 := by lib_nat
  rw [e3]
  have hX3 : 3 ≤ 3 * W + 3 := Nat.le_add_left 3 _
  have hX1 : 1 ≤ 3 * W + 3 := Nat.le_trans (by decide) hX3
  have hQX : Q ≤ (3 * W + 3) ^ E := Nat.le_trans hQ (LibAccConvClosed.pow_le_base' (Nat.add_le_add_left (by decide : 1 ≤ 3) _) E)
  have hXE : 1 ≤ (3 * W + 3) ^ E := LibAccEwParam.one_le_pow _ hX1 E
  have hZ1 : 1 ≤ (3 * Q + 3) ^ (3 ^ J + 1) := LibAccEwParam.one_le_pow _ (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _)) _
  have hJ : J + 1 ≤ (3 * W + 3) ^ J := Nat.le_trans (succ_le_pow3 J) (LibAccConvClosed.pow_le_base' hX3 J)
  generalize hNd : 3 ^ J + 1 = N at hD hZ1
  have hGJ : GJ J = 3 * N + J + 1 := by rw [← hNd]; rfl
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

theorem gateG (G Q W d : Nat) (hG : 1 ≤ G) (ih : Q ≤ (3 * W + 1) ^ (G ^ d)) :
    Q + 1 ≤ (3 * (W + 1)) ^ (G ^ (d + 1)) := by
  have hE1 := LibAccEwParam.one_le_pow G hG d
  refine Nat.le_trans (Nat.add_le_add_right ih 1) ?_
  have h1 := pow_super (3 * W + 1) 1 _ hE1
  rw [Nat.one_pow] at h1
  refine Nat.le_trans h1 (Nat.le_trans (LibAccConvClosed.pow_le_base' (Nat.le_add_right (3 * W + 1 + 1) 1) _) ?_)
  have e3 : 3 * W + 1 + 1 + 1 = 3 * (W + 1) := by lib_nat
  rw [e3]
  exact LibAccEwParam.pow_le_exp (Nat.le_trans (by decide : 1 ≤ 3 * 1) (Nat.mul_le_mul_left 3 (Nat.le_add_left 1 _)))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hG))

theorem cons_stepG (G : Nat) (hG : 1 ≤ G) (a b c B d e : Nat) (h1 : a ≤ (3 * b) ^ (G ^ d)) (h2 : c ≤ (3 * B + 1) ^ (G ^ e))
    (hb : 1 ≤ b) : a + c ≤ (3 * (b + B) + 1) ^ (G ^ Nat.max d e) := by
  have hb1 : 1 ≤ 3 * b := Nat.le_trans hb (Nat.le_trans (Nat.le_of_eq (Nat.one_mul b).symm) (Nat.mul_le_mul_right b (by decide : 1 ≤ 3)))
  have e1 : (3 * b) ^ (G ^ d) ≤ (3 * b) ^ (G ^ Nat.max d e) :=
    LibAccEwParam.pow_le_exp hb1 (LibAccEwParam.pow_le_exp hG (max_l _ _))
  have e2 : (3 * B + 1) ^ (G ^ e) ≤ (3 * B + 1) ^ (G ^ Nat.max d e) :=
    LibAccEwParam.pow_le_exp (Nat.le_add_left 1 _) (LibAccEwParam.pow_le_exp hG (max_r _ _))
  refine Nat.le_trans (Nat.add_le_add (Nat.le_trans h1 e1) (Nat.le_trans h2 e2)) ?_
  refine Nat.le_trans (pow_super _ _ _ (LibAccEwParam.one_le_pow G hG _)) (Nat.le_of_eq ?_)
  have e : 3 * b + (3 * B + 1) = 3 * (b + B) + 1 := by lib_nat
  rw [e]

mutual
/-- **The size of the MOD 3^j removal.** -/
theorem wz_tP (J : Nat) : ∀ f : AF, wz (tP J f) ≤ (3 * wz f) ^ (GJ J ^ dpA f)
  | .var _ => (by decide : 1 ≤ (3 * 1) ^ 1)
  | .neg f => neg_step (wz f) (wz (tP J f)) _ (LibAccEwParam.one_le_pow _ (gj_pos J) _) (wz_tP J f)
  | .andG l => gateG _ _ _ _ (gj_pos J) (wzL_tP J l)
  | .orG l => gateG _ _ _ _ (gj_pos J) (wzL_tP J l)
  | .modG m l => by
    show wzL (dl (e3 J m) (tPL J l)) + 1 ≤ (3 * (wzL l + 1)) ^ (GJ J ^ dpL l * GJ J)
    exact mstep _ _ _ J _ (LibAccEwParam.one_le_pow _ (gj_pos J) _) (wzL_tP J l)
      (Nat.le_trans (wzL_dl J _ _ (e3_le J m)) (Nat.mul_le_mul_right _ (e3_le J m)))
theorem wzL_tP (J : Nat) : ∀ l : AFL, wzL (tPL J l) ≤ (3 * wzL l + 1) ^ (GJ J ^ dpL l)
  | .nil => Nat.zero_le _
  | .cons f l => cons_stepG _ (gj_pos J) _ _ _ _ _ _ (wz_tP J f) (wzL_tP J l) (wz_pos f)
end

/-- **Smolensky's lower bound for moduli powers of 3, in the size of f.** -/
theorem smol_lowerPw (m K t J : Nat) (hJ : J ≤ K) (hK2 : 2 ≤ K) (ht : 1 ≤ t) (f : AF) (hm : ModPw J f) (hK : FanK K f)
    (hf : ∀ y : List Bool, y.length = m + m → evA (asgB y) f = parX y)
    (hD : 16 * (((t + t) ^ ((3 ^ J + 3) * dpA f) + 1) * ((t + t) ^ ((3 ^ J + 3) * dpA f) + 1)) ≤ 3 * m + 1) :
    3 ^ t ≤ 4 * (3 * wz f) ^ (GJ J ^ dpA f) :=
  Nat.le_trans (smol_lowerP m K t J hJ hK2 ht f hm hK hf hD)
    (Nat.mul_le_mul_left 4 (Nat.le_trans (sz_le_wz (tP J f)) (wz_tP J f)))

end LibAccTPSize

#print axioms LibAccTPSize.wzL_subsK
#print axioms LibAccTPSize.wzL_dl
#print axioms LibAccTPSize.succ_le_pow3
#print axioms LibAccTPSize.gj_pos
#print axioms LibAccTPSize.mstep
#print axioms LibAccTPSize.gateG
#print axioms LibAccTPSize.cons_stepG
#print axioms LibAccTPSize.wz_tP
#print axioms LibAccTPSize.wzL_tP
#print axioms LibAccTPSize.smol_lowerPw
