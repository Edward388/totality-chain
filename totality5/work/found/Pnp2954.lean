/-
  T330 piece 2954. found/Pnp2954 -- cell 3, step C3-7 (c2): the register width from window 4's depth bounds.
  Window 4's model_depth (LibAccSatConsts) bounds depth (Bsat * (sS * nS)) by A = (cC M M ((M*M+1)(d+1)) * depth B)^kKm(..)
  for the formula orRest k f with B = satB n' k M f, under the model conditions (moduli at most M, depth at most d, fan-in,
  size and n' + 1 at most B, M*M <= B). Since Bsat, sS and nS are at least 1 (sqNat_pos, sat_s_pos, dn2_pos), window 4's
  depth_parts gives depth Bsat <= A and depth sS <= A (sat_depth), so Bsat < 2^A and sS < 2^A (sat_lt). With a width
  W >= A + A + 2 the three width hypotheses hBB, h2 and hS of ParOK (Pnp2940) hold (sat_width, from the arithmetic
  lemma ar_w).
    * ma, le_ex, le_of_add, pw_add, pw_mono, pw_le, ar_w, AOf, sat_depth, sat_lt, sat_width.
  CIC dependence: none.
-/
import found.Pnp2944
import lib.acc.AccSatDepth
namespace Found.Pnp2954
set_option autoImplicit false
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne LibAccB3Cube LibAccSymSizeP LibAccSumFold LibAccSumMaj LibAccSumSym LibAccProdBad LibAccMixedMaj LibAccMixedField LibAccClosedArith LibAccClosedField LibAccMixedOut LibAccMixedSeeds LibAccFqLayer LibAccB3Base LibAccSymSeed LibAccMajSum LibAccClosedBound LibAccMixedSize LibAccMixedBX LibAccMixedClosedB LibAccSymClosedP LibAccMixedSem LibAccSymClosedM LibAccSeedD LibAccFactor LibAccModelTr LibAccSymModel LibAccRestrict LibAccSatTable LibAccFactorD LibAccSymClosedMD LibAccSatParam LibAccSatD LibAccSatConsts
open Found.Pnp2944 (gS bS sS nS Bsat sat_s_pos)

theorem ma (a b c : Nat) : a * b * c = a * (b * c) := by lib_nat

theorem le_ex (a b : Nat) (h : a <= b) : Exists fun d => a + d = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    have ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

theorem le_of_add (a b d : Nat) (h : a + d = b) : a <= b := h ▸ Nat.le_add_right a d

theorem pw_add (a : Nat) : forall b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show 2 ^ (a + b) * 2 = 2 ^ a * (2 ^ b * 2)
    rw [pw_add a b]
    exact ma _ _ _

theorem pw_mono (a : Nat) : forall d : Nat, 2 ^ a <= 2 ^ (a + d)
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (pw_mono a d) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le 1))))

theorem pw_le (a b : Nat) (h : a <= b) : 2 ^ a <= 2 ^ b := by
  have ⟨d, hd⟩ := le_ex a b h
  rw [<- hd]
  exact pw_mono a d

theorem e_sq (x : Nat) : (x + 1) * (x + 1) = x * x + (x + x + 1) := by lib_nat
theorem e_four (P : Nat) : P * P * 4 = P * P + P * P * 3 := by lib_nat
theorem e_three (s x : Nat) : s + 2 * x + 1 + 2 = (s + 1) + 2 * (x + 1) := by lib_nat
theorem e_tp (P : Nat) : P + 2 * P = 3 * P := by lib_nat
theorem e_tpp (P : Nat) : P * P * 4 = 3 * (P * P) + P * P := by lib_nat
theorem e_xx (x : Nat) : x * x + (x + x + 1) = (x + x) + (x * x + 1) := by lib_nat

/-- **The width arithmetic.** -/
theorem ar_w (x s A W : Nat) (hx : x < 2 ^ A) (hs : s < 2 ^ A) (hW : A + A + 2 <= W) :
    x * x < 2 ^ W /\ x + x <= 2 ^ W /\ s + 2 * x + 1 < 2 ^ W := by
  have hQ : 2 ^ A * 2 ^ A * 4 <= 2 ^ W := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (pw_le _ _ hW)
    rw [pw_add, pw_add]
  have hP1 : 1 <= 2 ^ A := Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le x) hx)) (Nat.le_refl _)
  have hx1 : x + 1 <= 2 ^ A := Nat.succ_le_of_lt hx
  have hs1 : s + 1 <= 2 ^ A := Nat.succ_le_of_lt hs
  have hsq : (x + 1) * (x + 1) <= 2 ^ A * 2 ^ A := Nat.mul_le_mul hx1 hx1
  have hPP : 2 ^ A * 2 ^ A <= 2 ^ W :=
    Nat.le_trans (le_of_add _ _ _ (e_four _).symm) hQ
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.lt_of_lt_of_le ?_ (Nat.le_trans hsq hPP)
    rw [e_sq]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)
  · refine Nat.le_trans ?_ (Nat.le_trans hsq hPP)
    rw [e_sq, e_xx]
    exact Nat.le_add_right _ _
  · have h3 : (s + 1) + 2 * (x + 1) <= 3 * 2 ^ A :=
      Nat.le_trans (Nat.add_le_add hs1 (Nat.mul_le_mul_left 2 hx1)) (Nat.le_of_eq (e_tp _))
    have hPsq : 2 ^ A <= 2 ^ A * 2 ^ A :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hP1)
    have h4 : 3 * 2 ^ A <= 2 ^ W :=
      Nat.le_trans (Nat.mul_le_mul_left 3 hPsq) (Nat.le_trans (le_of_add _ _ _ (e_tpp _).symm) hQ)
    refine Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) ?_
    rw [<- e_three s x] at h3
    exact Nat.le_trans h3 h4

/-- window 4's depth bound for the decider's constants. -/
def AOf (n' k M d : Nat) (f : AF) : Nat :=
  (cC M M ((M * M + 1) * (d + 1)) * depth (satB n' k M f)) ^ kKm ((M * M + 1) * (d + 1))

/-- **The modulus bound and the seed count have depth at most A.** -/
theorem sat_depth (n' k M d : Nat) (f : AF) (hM : 2 <= M) (hmod : LibAccModelTr.ModLe M (orRest k f))
    (hd : dpA (orRest k f) <= d) (hB : fanA (orRest k f) <= satB n' k M f) (hn : n' + 1 <= satB n' k M f)
    (hMB : M * M <= satB n' k M f) (hsz : (M * M + 1) * (szA (orRest k f) + 1) <= 2 * satB n' k M f) :
    depth (Bsat n' k M f) <= AOf n' k M d f /\ depth (sS n' k M f) <= AOf n' k M d f := by
  have hmd : depth (Bsat n' k M f * (sS n' k M f * nS n' k M f)) <= AOf n' k M d f :=
    model_depth n' M d (satB n' k M f) (orRest k f) hM hmod hd hB hn hMB hsz
  have hS1 := sat_s_pos n' k M f hM
  have hN1 : 1 <= nS n' k M f := LibAccSatDepth.dn2_pos _ _ 1 _ (sat_consts n' k M f hM).1 hS1
  have hB1 : 1 <= Bsat n' k M f := LibAccSatDepth.sqNat_pos (M + 1) (Nat.succ_le_succ (Nat.zero_le M)) _
  exact LibAccSatDepth.depth_parts _ _ _ _ hB1 hS1 hN1 hmd

theorem sat_lt (n' k M d : Nat) (f : AF) (hM : 2 <= M) (hmod : LibAccModelTr.ModLe M (orRest k f))
    (hd : dpA (orRest k f) <= d) (hB : fanA (orRest k f) <= satB n' k M f) (hn : n' + 1 <= satB n' k M f)
    (hMB : M * M <= satB n' k M f) (hsz : (M * M + 1) * (szA (orRest k f) + 1) <= 2 * satB n' k M f) :
    Bsat n' k M f < 2 ^ AOf n' k M d f /\ sS n' k M f < 2 ^ AOf n' k M d f := by
  have ⟨h1, h2⟩ := sat_depth n' k M d f hM hmod hd hB hn hMB hsz
  exact ⟨Nat.lt_of_lt_of_le (depth_spec _) (pw_le _ _ h1), Nat.lt_of_lt_of_le (depth_spec _) (pw_le _ _ h2)⟩

/-- **The width hypotheses of ParOK.** -/
theorem sat_width (n' k M d W : Nat) (f : AF) (hM : 2 <= M) (hmod : LibAccModelTr.ModLe M (orRest k f))
    (hd : dpA (orRest k f) <= d) (hB : fanA (orRest k f) <= satB n' k M f) (hn : n' + 1 <= satB n' k M f)
    (hMB : M * M <= satB n' k M f) (hsz : (M * M + 1) * (szA (orRest k f) + 1) <= 2 * satB n' k M f)
    (hW : AOf n' k M d f + AOf n' k M d f + 2 <= W) :
    Bsat n' k M f * Bsat n' k M f < 2 ^ W /\ Bsat n' k M f + Bsat n' k M f <= 2 ^ W /\
      sS n' k M f + 2 * Bsat n' k M f + 1 < 2 ^ W := by
  have ⟨h1, h2⟩ := sat_lt n' k M d f hM hmod hd hB hn hMB hsz
  exact ar_w _ _ _ W h1 h2 hW

end Found.Pnp2954

#print axioms Found.Pnp2954.ma
#print axioms Found.Pnp2954.le_ex
#print axioms Found.Pnp2954.le_of_add
#print axioms Found.Pnp2954.pw_add
#print axioms Found.Pnp2954.pw_mono
#print axioms Found.Pnp2954.pw_le
#print axioms Found.Pnp2954.e_sq
#print axioms Found.Pnp2954.e_four
#print axioms Found.Pnp2954.e_three
#print axioms Found.Pnp2954.e_tp
#print axioms Found.Pnp2954.e_tpp
#print axioms Found.Pnp2954.e_xx
#print axioms Found.Pnp2954.ar_w
#print axioms Found.Pnp2954.sat_depth
#print axioms Found.Pnp2954.sat_lt
#print axioms Found.Pnp2954.sat_width
