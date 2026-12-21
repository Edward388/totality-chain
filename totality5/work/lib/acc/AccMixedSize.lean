/-
  lib/acc/AccMixedSize.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m): the size of the
  mixed-prime SYM gate. With (Dn, Nn) = DNfun2 (layT Gl []) Bd 1 #ss (the fold bounds started at norm #ss, the same for
  every seed, dn_layT) and P ≥ every layer prime + 1, every AND gate of symS has fan-in ≤ Dn and
      |symS| ≤ sqNat P (depth2 Nn) · (#ss · Nn)                                          (mixed_size),
  because the innermost modulus is at most sqNat P (depth2 Nn) (lastD_le: the norm parameters of the moduli only grow
  along the layers, nN_mono). The fold bounds from a start at norm N satisfy Dn, depth Nn ≤ (4X(2 depth N + 4))^(3^G)
  (dn_cubeN).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixedSem

namespace LibAccMixedSize
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI
  LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort
  LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne
  LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField
  LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer
  LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound

theorem one_le_aN : ∀ (j n : Nat), 1 ≤ n → 1 ≤ aN j n
  | 0, _, h => h
  | j + 1, n, h => by
    have a := one_le_aN j n h
    have b : 1 ≤ aN j n * aN j n := Nat.mul_le_mul a a
    show 1 ≤ 3 * (aN j n * aN j n) + 2 * (aN j n * aN j n * aN j n)
    exact Nat.le_trans (Nat.le_trans b (le_mul_l _ 3 (by decide))) (Nat.le_add_right _ _)

/-- the norm parameter only grows. -/
theorem nN_mono : ∀ (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat), B1 Bd → 1 ≤ N → N ≤ (DNfun2 T Bd D N).2
  | [], _, _, _, _, _ => Nat.le_refl _
  | _ :: T, Bd, D, N, hB, hN => by
    have h1 : 1 ≤ aN (depth2 N) (hdB Bd).2 ^ D := LibAccClosedArith.one_le_pow (one_le_aN _ _ (hdB_two Bd hB)) D
    have h2 : N ≤ N * aN (depth2 N) (hdB Bd).2 ^ D := le_mul_r N _ h1
    exact Nat.le_trans h2 (nN_mono T (tlB Bd) _ _ (tlB_B1 Bd hB) (Nat.le_trans hN h2))

theorem sq_mono2 {m m' j j' : Nat} (hm : 1 ≤ m) (h1 : m ≤ m') (h2 : j ≤ j') : sqNat m j ≤ sqNat m' j' := by
  rw [sqNat_pow, sqNat_pow]
  exact Nat.le_trans (LibAccFqLayer.pow_le h1 _) (pw_le_r (Nat.le_trans hm h1) (pw_le_r (Nat.le_succ 1) h2))

theorem depth2_mono {N N' : Nat} (h : N ≤ N') : depth2 N ≤ depth2 N' :=
  LibAccClosedBound.depth_mono (LibAccClosedBound.depth_mono (Nat.mul_le_mul_left 2 h))

theorem maxN_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : maxN a b ≤ c := by
  unfold maxN
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

/-- every layer prime is below P. -/
def AllKle (P : Nat) : GL → Prop
  | [] => True
  | (_, k, _, _) :: Gl => k + 1 ≤ P ∧ AllKle P Gl

/-- **The innermost modulus.** -/
theorem lastD_le (P : Nat) : ∀ (Gl : GL) (M : Nat) (Bd : List (Nat × Nat)) (D N : Nat) (σ : List (List (List Nat))),
    B1 Bd → AllKle P Gl → 1 ≤ N →
    lastD M (msOf Gl Bd D N) ≤ maxN M (sqNat P (depth2 (DNfun2 (layT Gl σ) Bd D N).2))
  | [], M, _, _, _, _, _, _, _ => le_maxL _ _
  | (_, k, _, _) :: Gl, M, Bd, D, N, σ, hB, ⟨hk, hK⟩, hN => by
    have h1 : 1 ≤ aN (depth2 N) (hdB Bd).2 ^ D := LibAccClosedArith.one_le_pow (one_le_aN _ _ (hdB_two Bd hB)) D
    have hN' : 1 ≤ N * aN (depth2 N) (hdB Bd).2 ^ D := Nat.le_trans hN (le_mul_r N _ h1)
    have ih := lastD_le P Gl (sqNat (k + 1) (depth2 N)) (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1))
      (N * aN (depth2 N) (hdB Bd).2 ^ D) (tlS σ) (tlB_B1 Bd hB) hK hN'
    have hmono := nN_mono (layT Gl (tlS σ)) (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1))
      (N * aN (depth2 N) (hdB Bd).2 ^ D) (tlB_B1 Bd hB) hN'
    have hsq : sqNat (k + 1) (depth2 N) ≤
        sqNat P (depth2 (DNfun2 (layT Gl (tlS σ)) (tlB Bd) (D * (3 ^ depth2 N * (hdB Bd).1))
          (N * aN (depth2 N) (hdB Bd).2 ^ D)).2) :=
      sq_mono2 (Nat.le_add_left 1 k) hk (depth2_mono (Nat.le_trans (le_mul_r N _ h1) hmono))
    show lastD (sqNat (k + 1) (depth2 N)) (msOf Gl (tlB Bd) _ _) ≤ _
    exact Nat.le_trans ih (Nat.le_trans (maxN_le hsq (Nat.le_refl _)) (le_maxR _ _))

theorem allP_dn {α : Type} (D N : Nat) (P : α → PolI) :
    ∀ l : List α, AllP (fun σ => degLe D (P σ) ∧ norm (P σ) ≤ N) l →
      DegAll D (mapL P l) ∧ NormLe N (mapL P l) ∧ lenP (mapL P l) = lenS l
  | [], _ => ⟨trivial, trivial, rfl⟩
  | σ :: l, ⟨⟨hd, hn⟩, h⟩ => by
    have ih := allP_dn D N P l h
    exact ⟨⟨hd, ih.1⟩, ⟨hn, ih.2.1⟩, by show lenP (mapL P l) + 1 = lenS l + 1; rw [ih.2.2]⟩

/-- **Fan-in and number of AND gates of the mixed-prime SYM gate.** -/
theorem mixed_size (gs : List LG) (k nn t : Nat) (Gl : GL) (Bd : List (Nat × Nat)) (w : Nat)
    (ss : List (List (List (List Nat)))) (P : Nat) (hB1 : B1 Bd) (hK : AllKle P ((gs, k, nn, t) :: Gl))
    (hB : AllP (fun σ => BdOK (layT ((gs, k, nn, t) :: Gl) σ) Bd) ss) (hs : 1 ≤ lenS ss) :
    FanL (DNfun2 (layT ((gs, k, nn, t) :: Gl) []) Bd 1 (lenS ss)).1 (symS gs k nn t Gl Bd w ss) ∧
    lenL (symS gs k nn t Gl Bd w ss) ≤
      sqNat P (depth2 (DNfun2 (layT ((gs, k, nn, t) :: Gl) []) Bd 1 (lenS ss)).2) *
        (lenS ss * (DNfun2 (layT ((gs, k, nn, t) :: Gl) []) Bd 1 (lenS ss)).2) := by
  have hall : AllP (fun σ => degLe (DNfun2 (layT ((gs, k, nn, t) :: Gl) []) Bd 1 (lenS ss)).1
      (foldB2 (layT ((gs, k, nn, t) :: Gl) σ) Bd 1 (lenS ss) (varI w)).1 ∧
      norm (foldB2 (layT ((gs, k, nn, t) :: Gl) σ) Bd 1 (lenS ss) (varI w)).1 ≤
        (DNfun2 (layT ((gs, k, nn, t) :: Gl) []) Bd 1 (lenS ss)).2) ss :=
    allP_restrict _ ss hB _ (fun σ h => by
      have hb := foldB2_bound (layT ((gs, k, nn, t) :: Gl) σ) Bd 1 (lenS ss) (varI w) h (degLe_varI w)
        (Nat.le_trans (norm_varI1 w) hs)
      rw [dn_layT ((gs, k, nn, t) :: Gl) σ [] Bd 1 (lenS ss)] at hb
      exact hb)
  have ha := allP_dn _ _ (fun σ => (foldB2 (layT ((gs, k, nn, t) :: Gl) σ) Bd 1 (lenS ss) (varI w)).1) ss hall
  refine ⟨fan_sym _ (degLe_sumP _ _ ha.1) _, ?_⟩
  have hl := len_symS gs k nn t Gl Bd w ss
  have hn := norm_sumP_le _ _ ha.2.1
  rw [ha.2.2] at hn
  have hP : 1 ≤ P := Nat.le_trans (Nat.le_add_left 1 k) hK.1
  have hd := lastD_le P ((gs, k, nn, t) :: Gl) 1 Bd 1 (lenS ss) [] hB1 hK hs
  have hX : 1 ≤ sqNat P (depth2 (DNfun2 (layT ((gs, k, nn, t) :: Gl) []) Bd 1 (lenS ss)).2) := by
    rw [sqNat_pow]; exact LibAccClosedArith.one_le_pow hP _
  have hd' := Nat.le_trans hd (maxN_le hX (Nat.le_refl _))
  refine Nat.le_trans hl (Nat.mul_le_mul hd' hn)

/-- **The fold bounds from a start at norm N in closed form.** -/
theorem dn_cubeN (X : Nat) (hX : 1 ≤ X) (T : List Lay) (Bd : List (Nat × Nat)) (N : Nat) (hB : B1 Bd) (hT : BX X T Bd) :
    (DNfun2 T Bd 1 N).1 ≤ (4 * X * (2 * depth N + 4)) ^ (3 ^ T.length) ∧
    depth (DNfun2 T Bd 1 N).2 ≤ (4 * X * (2 * depth N + 4)) ^ (3 ^ T.length) := by
  have h1 := dnfun2_le T Bd 1 N 1 N hB (Nat.le_refl 1) (Nat.le_refl N)
  have h2 := dlu_le T Bd 1 N 1 (depth N) (Nat.le_refl 1) (Nat.le_refl _)
  have h3 := dlu_cube X hX T Bd 1 (depth N) hT
  have e : 2 * depth N + 3 + 1 = 2 * depth N + 4 := rfl
  rw [e] at h3
  generalize (DLu T Bd 1 (depth N)).1 = a at h2 h3
  generalize (DLu T Bd 1 (depth N)).2 = b at h2 h3
  have hX4 : 1 ≤ 4 * X := Nat.le_trans hX (Nat.le_trans (Nat.le_add_left X (3 * X)) (Nat.le_of_eq (by lib_nat)))
  have ha : a ≤ 4 * X * (2 * b + 3 + a) :=
    Nat.le_trans (Nat.le_add_left a (2 * b + 3)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hX4))
  have hb : b ≤ 4 * X * (2 * b + 3 + a) := by
    refine Nat.le_trans (Nat.le_add_right b (b + 3 + a)) (Nat.le_trans (Nat.le_of_eq (by lib_nat : b + (b + 3 + a) = 1 * (2 * b + 3 + a)))
      (Nat.mul_le_mul_right _ hX4))
  exact ⟨Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans ha h3)),
    Nat.le_trans (LibAccClosedBound.depth_mono h1.2) (Nat.le_trans h2.2 (Nat.le_trans hb h3))⟩

end LibAccMixedSize

#print axioms LibAccMixedSize.one_le_aN
#print axioms LibAccMixedSize.nN_mono
#print axioms LibAccMixedSize.sq_mono2
#print axioms LibAccMixedSize.depth2_mono
#print axioms LibAccMixedSize.maxN_le
#print axioms LibAccMixedSize.lastD_le
#print axioms LibAccMixedSize.allP_dn
#print axioms LibAccMixedSize.mixed_size
#print axioms LibAccMixedSize.dn_cubeN
