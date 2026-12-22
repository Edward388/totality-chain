/-
  lib/acc/AccSeedSize.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): size
  bounds for the self-tuning fold (AccFoldAuto.foldAu), in the style of AccFold2.foldB2_bound. Given per-layer degree
  and norm bounds Bd on the gate polynomials, the folded polynomial has degree ≤ (DNg …).1 and norm ≤ (DNg …).2, and
  every modulus is ≤ modB …; the natural-coefficient form below a modulus M has at most M · norm terms.
    BdG, DNg, modB                 layer bounds and the bound recursions (depth j = depth2 N at the norm bound N)
    aN_le_succ, sqNat_le_succ      monotonicity in the amplification depth
    foldAu_bound, foldAu_mods      degree, norm and moduli of the fold
    norm_renI, degLe_renI          renaming keeps norm and degree
    bdG_toG, bdG_parL2             per-seed bounds pass to the side-by-side layers
    emd_le_abs, sumA_natP_norm     sumA (natP M r) ≤ M · norm r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedBd

namespace LibAccSeedSize
open LibMod LibAccEvalI LibAccBMod LibAccSubstI LibAccDegI LibAccNormI LibAccFoldI LibAccDepthSeed LibAccDepthBd
  LibAccDepth2 LibAccFoldGen LibAccFoldAuto LibAccSeedPar LibAccSeedPar2 LibAccSeedLay LibAccNatCoef LibAccConvExpand
  LibAccPrimeList LibAccGateI

def BdG : List LayG → List (Nat × Nat) → Prop
  | [], _ => True
  | (_, _, Q, _) :: Ls, Bd => (1 ≤ (hdB Bd).2 ∧ ∀ i, degLe (hdB Bd).1 (Q i) ∧ norm (Q i) ≤ (hdB Bd).2) ∧ BdG Ls (tlB Bd)

def DNg : List LayG → List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], _, D, N => (D, N)
  | _ :: Ls, Bd, D, N => DNg Ls (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D)

def modB : List LayG → List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _, _ => 1
  | (m, _, _, _) :: Ls, Bd, D, N =>
    maxN (sqNat m (depth2 N)) (modB Ls (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1)) (N * aN (depth2 N) (hdB Bd).2 ^ D))

theorem le_mul_self' : ∀ n : Nat, n ≤ n * n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_mul_of_pos_right (n + 1) (Nat.zero_lt_succ n)

theorem aN_le_succ (n j : Nat) : aN j n ≤ aN (j + 1) n := by
  show aN j n ≤ 3 * (aN j n * aN j n) + 2 * (aN j n * aN j n * aN j n)
  exact Nat.le_trans (Nat.le_trans (le_mul_self' _) (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 2))) (Nat.le_add_right _ _)

theorem aN_mono_j (n : Nat) {j : Nat} : ∀ {J : Nat}, j ≤ J → aN j n ≤ aN J n
  | 0, h => by rw [Nat.eq_zero_of_le_zero h]; exact Nat.le_refl _
  | J + 1, h => match Nat.le.dest h with
    | ⟨0, e⟩ => by rw [← e]; exact Nat.le_refl _
    | ⟨d + 1, e⟩ => Nat.le_trans (aN_mono_j n (J := J) (Nat.le.intro (Nat.succ.inj e))) (aN_le_succ n J)

theorem sqNat_le_succ (m j : Nat) : sqNat m j ≤ sqNat m (j + 1) := le_mul_self' _

theorem sqNat_mono_j (m : Nat) {j : Nat} : ∀ {J : Nat}, j ≤ J → sqNat m j ≤ sqNat m J
  | 0, h => by rw [Nat.eq_zero_of_le_zero h]; exact Nat.le_refl _
  | J + 1, h => match Nat.le.dest h with
    | ⟨0, e⟩ => by rw [← e]; exact Nat.le_refl _
    | ⟨d + 1, e⟩ => Nat.le_trans (sqNat_mono_j m (J := J) (Nat.le.intro (Nat.succ.inj e))) (sqNat_le_succ m J)

theorem depth2_mono {N N' : Nat} (h : N ≤ N') : depth2 N ≤ depth2 N' :=
  LibAccFold2.depth_mono (LibAccFold2.depth_mono (Nat.mul_le_mul_left 2 h))

theorem pow3_mono {j J : Nat} (h : j ≤ J) : 3 ^ j ≤ 3 ^ J := LibAccLayerNorm.pow_le_exp' (Nat.le_succ_of_le (Nat.le_succ 1)) h

/-- **Degree and norm of the self-tuning fold.** -/
theorem foldAu_bound : ∀ (Ls : List LayG) (Bd : List (Nat × Nat)) (D N : Nat) (r : PolI), BdG Ls Bd →
    degLe D r → norm r ≤ N → degLe (DNg Ls Bd D N).1 (foldAu Ls r).1 ∧ norm (foldAu Ls r).1 ≤ (DNg Ls Bd D N).2
  | [], _, _, _, _, _, hd, hn => ⟨hd, hn⟩
  | (m, j0, Q, p) :: Ls, Bd, D, N, r, ⟨⟨hB, hQ⟩, hT⟩, hd, hn => by
    have hj : depth2 (norm r) ≤ depth2 N := depth2_mono hn
    have hd' : degLe (D * (3 ^ depth2 N * (hdB Bd).1)) (substI (fun i => ampI (depth2 (norm r)) (Q i)) r) :=
      degLe_mono (Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ (pow3_mono hj)))
        _ (degLe_foldI (depth2 (norm r)) Q (fun i => (hQ i).1) r hd)
    have hn' : norm (substI (fun i => ampI (depth2 (norm r)) (Q i)) r) ≤ N * aN (depth2 N) (hdB Bd).2 ^ D :=
      Nat.le_trans (norm_foldI (depth2 (norm r)) Q hB (fun i => (hQ i).2) r hd)
        (Nat.mul_le_mul hn (Nat.pow_le_pow_left (aN_mono_j _ hj) D))
    exact foldAu_bound Ls (tlB Bd) _ _ _ hT hd' hn'

def AllLe (K : Nat) : List Nat → Prop
  | [] => True
  | M :: Ms => M ≤ K ∧ AllLe K Ms

theorem allLe_mono {K K' : Nat} (h : K ≤ K') : ∀ Ms : List Nat, AllLe K Ms → AllLe K' Ms
  | [], _ => trivial
  | _ :: Ms, hm => ⟨Nat.le_trans hm.1 h, allLe_mono h Ms hm.2⟩

/-- **Every modulus of the fold is at most modB.** -/
theorem foldAu_mods : ∀ (Ls : List LayG) (Bd : List (Nat × Nat)) (D N : Nat) (r : PolI), BdG Ls Bd →
    degLe D r → norm r ≤ N → AllLe (modB Ls Bd D N) (foldAu Ls r).2
  | [], _, _, _, _, _, _, _ => trivial
  | (m, j0, Q, p) :: Ls, Bd, D, N, r, ⟨⟨hB, hQ⟩, hT⟩, hd, hn => by
    have hj : depth2 (norm r) ≤ depth2 N := depth2_mono hn
    have hd' : degLe (D * (3 ^ depth2 N * (hdB Bd).1)) (substI (fun i => ampI (depth2 (norm r)) (Q i)) r) :=
      degLe_mono (Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ (pow3_mono hj)))
        _ (degLe_foldI (depth2 (norm r)) Q (fun i => (hQ i).1) r hd)
    have hn' : norm (substI (fun i => ampI (depth2 (norm r)) (Q i)) r) ≤ N * aN (depth2 N) (hdB Bd).2 ^ D :=
      Nat.le_trans (norm_foldI (depth2 (norm r)) Q hB (fun i => (hQ i).2) r hd)
        (Nat.mul_le_mul hn (Nat.pow_le_pow_left (aN_mono_j _ hj) D))
    exact ⟨Nat.le_trans (sqNat_mono_j m hj) (le_maxL _ _),
      allLe_mono (le_maxR _ _) _ (foldAu_mods Ls (tlB Bd) _ _ _ hT hd' hn')⟩

theorem norm_renI (f : Nat → Nat) : ∀ q : PolI, norm (renI f q) = norm q
  | [] => rfl
  | (c, _) :: r => by show c.natAbs + norm (renI f r) = c.natAbs + norm r; rw [norm_renI f r]

theorem len_mapN (f : Nat → Nat) : ∀ ms : List Nat, (mapN f ms).length = ms.length
  | [] => rfl
  | _ :: ms => by show (mapN f ms).length + 1 = ms.length + 1; rw [len_mapN f ms]

theorem degLe_renI (f : Nat → Nat) {D : Nat} : ∀ q : PolI, degLe D q → degLe D (renI f q)
  | [], _ => trivial
  | (_, ms) :: r, h => ⟨by rw [len_mapN]; exact h.1, degLe_renI f r h.2⟩

theorem bdG_toG (v : List Bool) : ∀ (T : List Lay) (Bd : List (Nat × Nat)), BdOK T Bd → BdG (toG v T) Bd
  | [], _, _ => trivial
  | (_, _, _) :: T, Bd, ⟨h, hT⟩ => ⟨h, bdG_toG v T (tlB Bd) hT⟩

theorem bdG_parL2 : ∀ (sh : List (Nat × Nat)) (f : Nat → List LayG) (Bd : List (Nat × Nat)),
    (∀ σ, Shape2 sh (f σ)) → (∀ σ, BdG (f σ) Bd) → BdG (parL2 sh f) Bd
  | [], _, _, _, _ => trivial
  | (m, j) :: sh, f, Bd, hS, hB => by
    have key : ∀ σ, ∃ Q p T, f σ = (m, j, Q, p) :: T ∧ Shape2 sh T := hS
    have hb0 : 1 ≤ (hdB Bd).2 := match key 0, hB 0 with
      | ⟨Q, p, T, e, _⟩, hb => by rw [e] at hb; exact hb.1.1
    refine ⟨⟨hb0, fun i => ?_⟩, bdG_parL2 sh _ (tlB Bd) (fun σ => match key σ with
      | ⟨Q, p, T, e, hT⟩ => by rw [e]; exact hT) (fun σ => match key σ, hB σ with
      | ⟨Q, p, T, e, _⟩, hb => by rw [e] at hb; rw [e]; exact hb.2)⟩
    match key (dec i).1, hB (dec i).1 with
    | ⟨Q, p, T, e, _⟩, hb =>
      rw [e] at hb
      show degLe _ (renI _ ((hdG (f (dec i).1)).2.2.1 (dec i).2)) ∧ norm (renI _ ((hdG (f (dec i).1)).2.2.1 (dec i).2)) ≤ _
      rw [e, norm_renI]
      exact ⟨degLe_renI _ _ (hb.1.2 (dec i).2).1, (hb.1.2 (dec i).2).2⟩

theorem emd_le_abs {M : Nat} (hM : 0 < M) : ∀ c : Int, emd M c ≤ M * c.natAbs
  | Int.ofNat 0 => by show md M 0 ≤ M * 0; rw [md_of_lt hM hM]; exact Nat.zero_le _
  | Int.ofNat (n + 1) => Nat.le_trans (Nat.le_of_lt (md_lt hM (n + 1))) (Nat.le_mul_of_pos_right M (Nat.zero_lt_succ n))
  | Int.negSucc n => by
    show M - 1 - md M n ≤ M * (n + 1)
    exact Nat.le_trans (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.le_mul_of_pos_right M (Nat.zero_lt_succ n))

/-- **Natural coefficients below M: at most M · norm terms.** -/
theorem sumA_natP_norm (M : Nat) (hM : 0 < M) : ∀ r : PolI, sumA (natP M r) ≤ M * norm r
  | [] => Nat.zero_le _
  | (c, _) :: r => by
    show sumA (natP M r) + emd M c ≤ M * (c.natAbs + norm r)
    have e : M * (c.natAbs + norm r) = M * norm r + M * c.natAbs := by
      generalize c.natAbs = a; generalize norm r = b; lib_nat
    rw [e]
    exact Nat.add_le_add (sumA_natP_norm M hM r) (emd_le_abs hM c)

theorem maxT_natP {D : Nat} (M : Nat) : ∀ r : PolI, degLe D r → maxT D (natP M r)
  | [], _ => trivial
  | (_, _) :: r, h => ⟨h.1, maxT_natP M r h.2⟩

end LibAccSeedSize

#print axioms LibAccSeedSize.le_mul_self'
#print axioms LibAccSeedSize.aN_le_succ
#print axioms LibAccSeedSize.aN_mono_j
#print axioms LibAccSeedSize.sqNat_le_succ
#print axioms LibAccSeedSize.sqNat_mono_j
#print axioms LibAccSeedSize.depth2_mono
#print axioms LibAccSeedSize.pow3_mono
#print axioms LibAccSeedSize.foldAu_bound
#print axioms LibAccSeedSize.allLe_mono
#print axioms LibAccSeedSize.foldAu_mods
#print axioms LibAccSeedSize.norm_renI
#print axioms LibAccSeedSize.len_mapN
#print axioms LibAccSeedSize.degLe_renI
#print axioms LibAccSeedSize.bdG_toG
#print axioms LibAccSeedSize.bdG_parL2
#print axioms LibAccSeedSize.emd_le_abs
#print axioms LibAccSeedSize.sumA_natP_norm
#print axioms LibAccSeedSize.maxT_natP
