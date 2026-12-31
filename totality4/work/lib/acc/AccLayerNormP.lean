/-
  lib/acc/AccLayerNormP.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S2 (a) of window 5, answer of
  2026-12-19): the norm half of BdOK in the form B_l = (c · F · p)^(c' · E_l) with c = 8, c' = 1. Layer prime
  p = k + 1 (k ≥ 1), fan-in at most F (F ≥ 1), seed tuples of length t with entries ≤ k, modK exponents ≤ E,
  E_l = Eb k t E = max (t k, dE k E, 1). Then every gate polynomial in the wire variables has norm ≤ (4 F p)^E_l
  (OR: 1 + Π(1 + sA^k) ≤ 1 + (2Fk)^(kt); AND: Π(1 + (2 sA)^k) ≤ (4Fk)^(kt); MOD (k+1)^e: 1 + Π_i (1 + C(F, p^i)^k)
  ≤ 1 + (2F)^(dE k e), using C(n, j) ≤ n^j; pass 1), and over the layer below ≤ (8 F p)^E_l.
    mul_pow', pow_mul', two_le_pow, one_add_le, cE_le_pow, pR_le2, pN_le2, pE_le2
    gateW_normP, gate_normP, gQ_normP, layer_bdP
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLayerNorm

namespace LibAccLayerNormP
open LibAccRSCount LibAccGoodSeed LibAccLucasB LibAccLayerC LibAccWirePol LibAccGatePolL LibAccGateI LibAccSubstI
  LibAccNormI LibAccDegI LibAccGateDeg LibAccGateNorm LibAccPrimeList LibAccDepthSeed LibAccDepthBd LibAccOrRS
  LibAccAndRS LibAccToLCGL LibAccLayerDeg LibAccGateRare LibAccEvalI LibAccSeedPrefix LibAccLayerNorm

theorem mul_pow' (a b : Nat) : ∀ n, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    show (a * b) ^ n * (a * b) = a ^ n * a * (b ^ n * b)
    rw [mul_pow' a b n]
    generalize a ^ n = A; generalize b ^ n = B; lib_nat

theorem pow_mul' (x k : Nat) : ∀ t, x ^ (k * t) = (x ^ k) ^ t
  | 0 => rfl
  | t + 1 => by
    show x ^ (k * t + k) = (x ^ k) ^ t * x ^ k
    rw [pow_add', pow_mul' x k t]

theorem two_le_pow : ∀ a, 1 ≤ a → 2 ≤ 2 ^ a
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | a + 1, _ => by
    show 2 ≤ 2 ^ a * 2
    have h := Nat.mul_le_mul_right 2 (one_le_pow (Nat.le_succ 1) a)
    rw [Nat.one_mul] at h
    exact h

/-- 2 · y^a ≤ (2y)^a for a ≥ 1. -/
theorem twice_le (y a : Nat) (ha : 1 ≤ a) : 2 * y ^ a ≤ (2 * y) ^ a := by
  rw [mul_pow']; exact Nat.mul_le_mul_right _ (two_le_pow a ha)

/-- 1 + y ≤ 2 y for y ≥ 1. -/
theorem one_add_le {y : Nat} (hy : 1 ≤ y) : 1 + y ≤ 2 * y := by
  have e : 2 * y = y + y := by lib_nat
  rw [e, Nat.add_comm]; exact Nat.add_le_add_left hy y

/-- 1 + y^k ≤ (2y)^k for y ≥ 1, k ≥ 1. -/
theorem one_add_pow {y k : Nat} (hy : 1 ≤ y) (hk : 1 ≤ k) : 1 + y ^ k ≤ (2 * y) ^ k :=
  Nat.le_trans (one_add_le (one_le_pow hy k)) (twice_le y k hk)

theorem cE_le_pow : ∀ (ys : List Nat) (j : Nat), cE ys j ≤ ys.length ^ j
  | [], 0 => Nat.le_refl 1
  | [], _ + 1 => Nat.zero_le _
  | _ :: ys, 0 => Nat.le_refl 1
  | _ :: ys, j + 1 => by
    show cE ys (j + 1) + cE ys j ≤ (ys.length + 1) ^ (j + 1)
    have h1 : ys.length ^ (j + 1) ≤ (ys.length + 1) ^ j * ys.length :=
      Nat.mul_le_mul_right _ (pow_le_base (Nat.le_succ _) j)
    have h2 : ys.length ^ j ≤ (ys.length + 1) ^ j := pow_le_base (Nat.le_succ _) j
    have e : (ys.length + 1) ^ (j + 1) = (ys.length + 1) ^ j * ys.length + (ys.length + 1) ^ j := by
      show (ys.length + 1) ^ j * (ys.length + 1) = _
      generalize (ys.length + 1) ^ j = Q; generalize ys.length = m; lib_nat
    rw [e]
    exact Nat.add_le_add (Nat.le_trans (cE_le_pow ys (j + 1)) h1) (Nat.le_trans (cE_le_pow ys j) h2)

section
variable {F k : Nat} (hF : 1 ≤ F) (hk : 1 ≤ k)

include hF hk in
theorem one_le_Fk : 1 ≤ F * k := Nat.mul_le_mul hF hk

include hF hk in
theorem pR_le2 (ys : List Nat) (hy : ys.length ≤ F) : ∀ s : List (List Nat), EntT k s →
    pR k ys s ≤ (2 * (F * k)) ^ (k * s.length)
  | [], _ => Nat.le_refl 1
  | a :: s, ⟨h1, h2⟩ => by
    show (1 + sA ys a ^ k) * pR k ys s ≤ (2 * (F * k)) ^ (k * s.length + k)
    rw [pow_add', Nat.mul_comm ((2 * (F * k)) ^ (k * s.length))]
    have hs : sA ys a ≤ F * k := Nat.le_trans (sA_le k ys a h1) (Nat.mul_le_mul_right k hy)
    exact Nat.mul_le_mul
      (Nat.le_trans (Nat.add_le_add_left (pow_le_base hs k) 1) (one_add_pow (one_le_Fk hF hk) hk))
      (pR_le2 ys hy s h2)

include hF hk in
theorem pN_le2 (ys : List Nat) (hy : ys.length ≤ F) : ∀ s : List (List Nat), EntT k s →
    pN k ys s ≤ (2 * (2 * (F * k))) ^ (k * s.length)
  | [], _ => Nat.le_refl 1
  | a :: s, ⟨h1, h2⟩ => by
    show (1 + (2 * sA ys a) ^ k) * pN k ys s ≤ (2 * (2 * (F * k))) ^ (k * s.length + k)
    rw [pow_add', Nat.mul_comm ((2 * (2 * (F * k))) ^ (k * s.length))]
    have hs : 2 * sA ys a ≤ 2 * (F * k) :=
      Nat.mul_le_mul_left 2 (Nat.le_trans (sA_le k ys a h1) (Nat.mul_le_mul_right k hy))
    have h1' : 1 ≤ 2 * (F * k) := Nat.le_trans (one_le_Fk hF hk) (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))
    exact Nat.mul_le_mul
      (Nat.le_trans (Nat.add_le_add_left (pow_le_base hs k) 1) (one_add_pow h1' hk))
      (pN_le2 ys hy s h2)

theorem pp_pos' (k : Nat) : ∀ i, 1 ≤ pp (k + 1) i
  | 0 => Nat.le_refl 1
  | i + 1 => Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k)) (pp_pos' k i)

include hF hk in
theorem pE_le2 (ys : List Nat) (hy : ys.length ≤ F) : ∀ e, pE k ys e ≤ (2 * F) ^ dE k e
  | 0 => Nat.le_refl 1
  | e + 1 => by
    show pE k ys e * (1 + cE ys (pp (k + 1) e) ^ k) ≤ (2 * F) ^ (dE k e + k * pp (k + 1) e)
    rw [pow_add']
    have hq := pp_pos' k e
    have hc : cE ys (pp (k + 1) e) ≤ F ^ pp (k + 1) e :=
      Nat.le_trans (cE_le_pow ys _) (pow_le_base hy _)
    have hF1 : 1 ≤ F ^ pp (k + 1) e := one_le_pow hF _
    have h2 : 2 * F ^ pp (k + 1) e ≤ (2 * F) ^ pp (k + 1) e := twice_le F _ hq
    have h3 : 1 + cE ys (pp (k + 1) e) ^ k ≤ (2 * F) ^ (k * pp (k + 1) e) := by
      rw [Nat.mul_comm k, pow_mul']
      exact Nat.le_trans (Nat.add_le_add_left (pow_le_base hc k) 1)
        (Nat.le_trans (one_add_pow hF1 hk) (pow_le_base h2 k))
    exact Nat.mul_le_mul (pE_le2 ys hy e) h3

end

/-- the layer norm bound of window 5: (8 F p)^E_l, p = k + 1. -/
def BP (F k t E : Nat) : Nat := (8 * F * (k + 1)) ^ Eb k t E

theorem le_pow_mono {x y a b : Nat} (hx : 1 ≤ x) (hxy : x ≤ y) (hab : a ≤ b) : x ^ a ≤ y ^ b :=
  Nat.le_trans (pow_le_exp' hx hab) (pow_le_base hxy b)

/-- **Norm of a gate polynomial in the wire variables: at most (4 F p)^E_l.** -/
theorem gateW_normP (F k t E : Nat) (hF : 1 ≤ F) (hk : 1 ≤ k) (g : LG) (s : List (List Nat)) (hs : s.length = t)
    (hE : EntT k s) (hg : g.2.length ≤ F) (he : ∀ p e, g.1 = GK.modK p e → e ≤ E) :
    norm (gatePolW k g s) ≤ (4 * F * (k + 1)) ^ Eb k t E := by
  have hl : (rangeFrom 0 g.2.length).length ≤ F := by rw [len_rangeFrom]; exact hg
  have hEb : 1 ≤ Eb k t E := le_Eb3 k t E
  have hY1 : 1 ≤ 2 * F * (k + 1) := Nat.mul_le_mul (Nat.le_trans hF (Nat.le_mul_of_pos_left F (Nat.succ_pos 1)))
    (Nat.succ_le_succ (Nat.zero_le k))
  have hfin : ∀ z, z ≤ (2 * F * (k + 1)) ^ Eb k t E → 1 + z ≤ (4 * F * (k + 1)) ^ Eb k t E := fun z hz => by
    have e4 : 4 * F * (k + 1) = 2 * (2 * F * (k + 1)) := by lib_nat
    rw [e4]
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left hz 1) (one_add_le (one_le_pow hY1 _)))
      (twice_le _ _ hEb)
  have hkt : k * t ≤ Eb k t E := by rw [Nat.mul_comm]; exact le_Eb1 k t E
  match g with
  | (.andK, ws) =>
    show norm (andRS k (rangeFrom 0 ws.length) s) ≤ _
    rw [norm_andRS]
    have h := pN_le2 hF hk (rangeFrom 0 ws.length) hl s hE
    rw [hs] at h
    have hb : 2 * (2 * (F * k)) ≤ 4 * F * (k + 1) := by
      have e : 2 * (2 * (F * k)) = 4 * F * k := by lib_nat
      rw [e]; exact Nat.mul_le_mul_left _ (Nat.le_succ k)
    have h1 : 1 ≤ 2 * (2 * (F * k)) := Nat.le_trans (Nat.mul_le_mul hF hk)
      (by have e : 2 * (2 * (F * k)) = F * k + (F * k + (F * k + F * k)) := by lib_nat
          rw [e]; exact Nat.le_add_right _ _)
    exact Nat.le_trans h (le_pow_mono h1 hb hkt)
  | (.orK, ws) =>
    show norm (orRS k (rangeFrom 0 ws.length) s) ≤ _
    rw [norm_orRS]
    have h := pR_le2 hF hk (rangeFrom 0 ws.length) hl s hE
    rw [hs] at h
    have hb : 2 * (F * k) ≤ 2 * F * (k + 1) := by
      have e : 2 * (F * k) = 2 * F * k := by lib_nat
      rw [e]; exact Nat.mul_le_mul_left _ (Nat.le_succ k)
    have h1 : 1 ≤ 2 * (F * k) := Nat.le_trans (Nat.mul_le_mul hF hk) (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))
    exact hfin _ (Nat.le_trans h (le_pow_mono h1 hb hkt))
  | (.passK, ws) =>
    match ws with
    | [] => exact Nat.zero_le _
    | _ :: _ =>
      have hY4 : 1 ≤ 4 * F * (k + 1) := Nat.mul_le_mul (Nat.le_trans hF (Nat.le_mul_of_pos_left F (by decide)))
        (Nat.succ_le_succ (Nat.zero_le k))
      exact one_le_pow hY4 _
  | (.modK p e, ws) =>
    show norm (modPeI k e (rangeFrom 0 ws.length)) ≤ _
    rw [norm_modPeI]
    have h := pE_le2 hF hk (rangeFrom 0 ws.length) hl e
    have hb : 2 * F ≤ 2 * F * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    have hde : dE k e ≤ Eb k t E := Nat.le_trans (dE_mono k (he p e rfl)) (le_Eb2 k t E)
    have h1 : 1 ≤ 2 * F := Nat.le_trans hF (Nat.le_mul_of_pos_left F (Nat.succ_pos 1))
    exact hfin _ (Nat.le_trans h (le_pow_mono h1 hb hde))

/-- **Norm of a gate polynomial over the layer below: at most (8 F p)^E_l.** -/
theorem gate_normP (F k t E : Nat) (hF : 1 ≤ F) (hk : 1 ≤ k) (g : LG) (s : List (List Nat)) (hs : s.length = t)
    (hE : EntT k s) (hg : g.2.length ≤ F) (he : ∀ p e, g.1 = GK.modK p e → e ≤ E) :
    norm (gatePol k g s) ≤ BP F k t E := by
  have h := Nat.le_trans (norm_wireQ g.2 _ (gateW_deg k t E g s hs he))
    (Nat.mul_le_mul_right (2 ^ Eb k t E) (gateW_normP F k t E hF hk g s hs hE hg he))
  have e : (4 * F * (k + 1)) ^ Eb k t E * 2 ^ Eb k t E = BP F k t E := by
    unfold BP
    rw [← mul_pow']
    have e8 : 4 * F * (k + 1) * 2 = 8 * F * (k + 1) := by lib_nat
    rw [e8]
  rw [e] at h
  exact h

theorem gQ_normP (F k t E : Nat) (hF : 1 ≤ F) (hk : 1 ≤ k) (gs : List LG) (s : List (List Nat)) (hs : s.length = t)
    (hE : EntT k s) (hg : ∀ i g, nthL gs i = some g → g.2.length ≤ F ∧ ∀ p e, g.1 = GK.modK p e → e ≤ E) (i : Nat) :
    norm (gQ k gs s i) ≤ BP F k t E := by
  unfold gQ
  cases h : nthL gs i with
  | some g => exact gate_normP F k t E hF hk g s hs hE (hg i g h).1 (hg i g h).2
  | none => exact Nat.zero_le _

theorem one_le_BP (F k t E : Nat) (hF : 1 ≤ F) : 1 ≤ BP F k t E :=
  one_le_pow (Nat.mul_le_mul (Nat.le_trans hF (Nat.le_mul_of_pos_left F (by decide))) (Nat.succ_le_succ (Nat.zero_le k))) _

/-- **BdOK for one layer with window 5's bounds (E_l, (8 F p)^E_l).** -/
theorem layer_bdP (F k t E : Nat) (hF : 1 ≤ F) (hk : 1 ≤ k) (gs : List LG) (s : List (List Nat)) (hs : s.length = t)
    (hE : EntT k s) (hg : ∀ i g, nthL gs i = some g → g.2.length ≤ F ∧ ∀ p e, g.1 = GK.modK p e → e ≤ E) :
    1 ≤ BP F k t E ∧ ∀ i, degLe (Eb k t E) (gQ k gs s i) ∧ norm (gQ k gs s i) ≤ BP F k t E :=
  ⟨one_le_BP F k t E hF, fun i => ⟨gQ_deg k t E gs s hs (fun i g h => (hg i g h).2) i, gQ_normP F k t E hF hk gs s hs hE hg i⟩⟩

end LibAccLayerNormP

#print axioms LibAccLayerNormP.mul_pow'
#print axioms LibAccLayerNormP.pow_mul'
#print axioms LibAccLayerNormP.two_le_pow
#print axioms LibAccLayerNormP.twice_le
#print axioms LibAccLayerNormP.one_add_pow
#print axioms LibAccLayerNormP.cE_le_pow
#print axioms LibAccLayerNormP.pR_le2
#print axioms LibAccLayerNormP.pN_le2
#print axioms LibAccLayerNormP.pE_le2
#print axioms LibAccLayerNormP.gateW_normP
#print axioms LibAccLayerNormP.gate_normP
#print axioms LibAccLayerNormP.gQ_normP
#print axioms LibAccLayerNormP.layer_bdP

#print axioms LibAccLayerNormP.one_add_le
#print axioms LibAccLayerNormP.one_le_Fk
#print axioms LibAccLayerNormP.pp_pos'
#print axioms LibAccLayerNormP.le_pow_mono
#print axioms LibAccLayerNormP.one_le_BP
