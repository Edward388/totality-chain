/-
  lib/acc/AccShortBits.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, B3 for the ACC0[p^e] case with short
  seeds): the size of the short-seed SYM gate in bits. With V = (4 X (2 depth 1 + 4))^(3^G) for G layers whose bounds
  bdOf Eg Gl satisfy BX X (AccB3Cube.dn_cube), every AND gate of topS has fan-in at most 3^j · V · k and
      |topS| < 2^(2^j · depth (k + 1) + depth #Seeds + 3^j · (depth 5 + k · V))      (short_bits).
    depth_sq, fan_mono, len_layT    depth of p^(2^j); monotone fan-in bound; layT keeps the number of layers
    short_bits                      fan-in and number of AND gates in closed form
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB3Cube

namespace LibAccShortBits
open DetChain LibRing LibPoly LibDist LibInt LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccGoodMajor LibAccTopMajC
  LibAccTopMaj LibAccMultilin LibAccEvalI LibAccGateI LibAccBMod LibAccDepthSeed LibAccDepthBd LibAccFold2
  LibAccTopOne LibAccLayerC LibAccMajSum LibAccTopSum LibAccTopSym LibAccPolAnd LibAccSymSeed LibAccFoldStep
  LibAccMajShort LibAccTopMajS LibAccUnionL LibAccFqGate LibAccFqOr LibAccFqVec LibAccGoodSeed LibAccMajFinal
  LibAccSymShort LibAccFqShape LibAccSubstI LibAccDegI LibAccNormI LibAccFoldI LibAccSeedBit LibAccGateDeg
  LibAccShortSize LibAccB3Cube LibAccB3Base LibAccDNBound LibAccDepthLog LibAccAmpDepth LibAccLayerNorm

theorem depth_sq (m : Nat) : ∀ j, depth (sqNat m j) ≤ 2 ^ j * depth m
  | 0 => by show depth m ≤ 1 * depth m; rw [Nat.one_mul]; exact Nat.le_refl _
  | j + 1 => by
    show depth (sqNat m j * sqNat m j) ≤ 2 ^ j * 2 * depth m
    refine Nat.le_trans (depth_mul _ _) (Nat.le_trans (Nat.add_le_add (depth_sq m j) (depth_sq m j)) (Nat.le_of_eq ?_))
    generalize 2 ^ j = A; lib_nat

theorem fan_mono {D D' : Nat} (h : D ≤ D') : ∀ l : List (List Nat), FanL D l → FanL D' l
  | [], _ => trivial
  | _ :: l, ⟨h1, h2⟩ => ⟨Nat.le_trans h1 h, fan_mono h l h2⟩

theorem len_layT : ∀ (Gl : GL) (σ : List (List (List Nat))), (layT Gl σ).length = Gl.length
  | [], _ => rfl
  | (_, _, _, _) :: Gl, σ => by show (layT Gl (tlS σ)).length + 1 = Gl.length + 1; rw [len_layT Gl (tlS σ)]

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

/-- **The short-seed SYM gate in bits.** -/
theorem short_bits (hk1 : 1 ≤ k) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K)
    (h10 : K.one ≠ K.zero) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a) (Gl : GL) (Eg : Nat)
    (hG : GLStat Eg Gl) (hAK : AllK k Gl) (els : List R) (t : Nat) (hT : AllT t Gl) (w j X : Nat) (hX : 1 ≤ X)
    (hB1 : B1 (bdOf Eg Gl)) (hBX : BX X (layT Gl []) (bdOf Eg Gl)) :
    FanL (3 ^ j * ((4 * X * (2 * depth 1 + 4)) ^ (3 ^ Gl.length) * k)) (topS K k (e + 1) Gl (bdOf Eg Gl) w j els t) ∧
    lenL (topS K k (e + 1) Gl (bdOf Eg Gl) w j els t) <
      2 ^ (2 ^ j * depth (k + 1) + (depth (lenS (tupL (tupL (prodL els els) t) Gl.length)) +
        3 ^ j * (depth 5 + k * (4 * X * (2 * depth 1 + 4)) ^ (3 ^ Gl.length)))) := by
  have hdn := dn_cube X hX (layT Gl []) (bdOf Eg Gl) hB1 hBX
  rw [len_layT] at hdn
  have hs := short_size K k hp hc hK h10 e hF Gl Eg hG hAK els t hT w j
  generalize (4 * X * (2 * depth 1 + 4)) ^ (3 ^ Gl.length) = V at hdn ⊢
  refine ⟨fan_mono (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right k hdn.1)) _ hs.1, ?_⟩
  have hl := hs.2
  generalize (DNfun2 (layT Gl []) (bdOf Eg Gl) 1 1).2 = Nn at hdn hl
  generalize lenS (tupL (tupL (prodL els els) t) Gl.length) = S at hl ⊢
  generalize lenL (topS K k (e + 1) Gl (bdOf Eg Gl) w j els t) = Ln at hl ⊢
  have hA := aN_le' (Nn ^ k) j
  have h1 : Ln ≤ sqNat (k + 1) j * (S * (5 * Nn ^ k) ^ (3 ^ j)) :=
    Nat.le_trans hl (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA))
  have hd1 : depth (5 * Nn ^ k) ≤ depth 5 + k * V :=
    Nat.le_trans (depth_mul 5 _) (Nat.add_le_add_left (Nat.le_trans (depth_pow' Nn k hk1) (Nat.mul_le_mul_left k hdn.2)) _)
  have hd2 : depth ((5 * Nn ^ k) ^ (3 ^ j)) ≤ 3 ^ j * (depth 5 + k * V) :=
    Nat.le_trans (depth_pow' _ _ (LibAccUnionL.pow_pos' (Nat.zero_lt_succ 2) j)) (Nat.mul_le_mul_left _ hd1)
  have hd3 : depth (sqNat (k + 1) j * (S * (5 * Nn ^ k) ^ (3 ^ j))) ≤
      2 ^ j * depth (k + 1) + (depth S + 3 ^ j * (depth 5 + k * V)) :=
    Nat.le_trans (depth_mul _ _) (Nat.add_le_add (depth_sq (k + 1) j)
      (Nat.le_trans (depth_mul _ _) (Nat.add_le_add_left hd2 _)))
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h1 (depth_spec _)) (pow_le_exp' (Nat.le_succ 1) hd3)

end LibAccShortBits

#print axioms LibAccShortBits.depth_sq
#print axioms LibAccShortBits.fan_mono
#print axioms LibAccShortBits.len_layT
#print axioms LibAccShortBits.short_bits
