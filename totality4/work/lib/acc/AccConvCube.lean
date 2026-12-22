/-
  lib/acc/AccConvCube.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the
  size bounds of AccConvSize in closed form. With X bounding every layer's degree part and depth (5 · norm part)
  (AccB3Cube.BX), every k + 1 ≤ Mx, S0 the number of seeds and L the number of layers, put
      Y = (4 X (2 · depth S0 + 4))^(3^L).
  Then every AND term has length ≤ Y and there are at most Mx^(2Y+3) · 2^Y terms (the Beigel–Tarui shape:
  logarithms raised to 3^depth).
    dng_eq, dn_cubeN       DNg is DNfun2 on a list of the same length; the cube bound from (1, S0)
    dng_ge, modB_le        the norm bound only grows; every modulus is ≤ sqNat Mx (depth2 (final norm bound))
    size_cube              term length ≤ Y and modB · norm ≤ Mx^(2Y+3) · 2^Y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConvSize
import lib.acc.AccB3Cube
import lib.acc.AccClosedArith

namespace LibAccConvCube
open LibAccEvalI LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound LibAccFoldI LibAccAmpDepth LibAccFold2
  LibAccB3Base LibAccB3Cube LibAccFoldGen LibAccSeedPar2 LibAccSeedConv LibAccSeedSize LibAccConvSize LibAccTopMajC
  LibAccMajFinal LibAccLayerNormP LibAccPrimeList

theorem len_parL2 : ∀ (sh : List (Nat × Nat)) (f : Nat → List LayG), (parL2 sh f).length = sh.length
  | [], _ => rfl
  | _ :: sh, f => by show (parL2 sh _).length + 1 = sh.length + 1; rw [len_parL2 sh]

theorem len_shG : ∀ Gl : GL, (shG Gl).length = Gl.length
  | [] => rfl
  | _ :: Gl => by show (shG Gl).length + 1 = Gl.length + 1; rw [len_shG Gl]

theorem len_layT : ∀ (Gl : GL) (σ : List (List (List Nat))), (layT Gl σ).length = Gl.length
  | [], _ => rfl
  | _ :: Gl, σ => by show (layT Gl _).length + 1 = Gl.length + 1; rw [len_layT Gl]

theorem dng_eq : ∀ (Ls : List LayG) (T : List Lay) (Bd : List (Nat × Nat)) (D N : Nat), Ls.length = T.length →
    DNg Ls Bd D N = DNfun2 T Bd D N
  | [], T, _, _, _, h => match T, h with
    | [], _ => rfl
    | _ :: _, h => Nat.noConfusion h
  | _ :: Ls, T, Bd, _, _, h => match T, h with
    | [], h => Nat.noConfusion h
    | _ :: T, h => dng_eq Ls T (tlB Bd) _ _ (Nat.succ.inj h)

/-- **Cube bound from (1, N0).** -/
theorem dn_cubeN (X : Nat) (hX : 1 ≤ X) (T : List Lay) (Bd : List (Nat × Nat)) (N0 : Nat) (hB : B1 Bd) (hT : BX X T Bd) :
    (DNfun2 T Bd 1 N0).1 ≤ (4 * X * (2 * depth N0 + 4)) ^ (3 ^ T.length) ∧
    depth (DNfun2 T Bd 1 N0).2 ≤ (4 * X * (2 * depth N0 + 4)) ^ (3 ^ T.length) := by
  have h1 := dnfun2_le T Bd 1 N0 1 N0 hB (Nat.le_refl 1) (Nat.le_refl N0)
  have h2 := dlu_le T Bd 1 N0 1 (depth N0) (Nat.le_refl 1) (Nat.le_refl _)
  have h3 := dlu_cube X hX T Bd 1 (depth N0) hT
  have e : 2 * depth N0 + 3 + 1 = 2 * depth N0 + 4 := rfl
  rw [e] at h3
  generalize (DLu T Bd 1 (depth N0)).1 = a at h2 h3
  generalize (DLu T Bd 1 (depth N0)).2 = b at h2 h3
  have hX4 : 1 ≤ 4 * X := Nat.le_trans hX (Nat.le_trans (Nat.le_add_left X (3 * X)) (Nat.le_of_eq (by lib_nat)))
  have ha : a ≤ 4 * X * (2 * b + 3 + a) :=
    Nat.le_trans (Nat.le_add_left a (2 * b + 3)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ hX4))
  have hb : b ≤ 4 * X * (2 * b + 3 + a) := by
    refine Nat.le_trans (Nat.le_add_right b (b + 3 + a)) (Nat.le_trans (Nat.le_of_eq (by lib_nat : b + (b + 3 + a) = 1 * (2 * b + 3 + a)))
      (Nat.mul_le_mul_right _ hX4))
  exact ⟨Nat.le_trans h1.1 (Nat.le_trans h2.1 (Nat.le_trans ha h3)),
    Nat.le_trans (depth_mono h1.2) (Nat.le_trans h2.2 (Nat.le_trans hb h3))⟩

theorem dng_ge : ∀ (Ls : List LayG) (Bd : List (Nat × Nat)) (D N : Nat), B1 Bd → N ≤ (DNg Ls Bd D N).2
  | [], _, _, _, _ => Nat.le_refl _
  | _ :: Ls, Bd, D, N, hB => by
    have h1 : 1 ≤ aN (depth2 N) (hdB Bd).2 ^ D :=
      LibAccClosedArith.one_le_pow (Nat.le_trans (hdB_two Bd hB) (le_aN _ _)) D
    exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one N).symm) (Nat.mul_le_mul_left N h1))
      (dng_ge Ls (tlB Bd) _ _ (tlB_B1 Bd hB))

theorem sqNat_mono_m {m m' : Nat} (h : m ≤ m') : ∀ j, sqNat m j ≤ sqNat m' j
  | 0 => h
  | j + 1 => Nat.mul_le_mul (sqNat_mono_m h j) (sqNat_mono_m h j)

def MaxM (Mx : Nat) : List LayG → Prop
  | [] => True
  | (m, _, _, _) :: Ls => m ≤ Mx ∧ MaxM Mx Ls

theorem maxN_le2 {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : maxN a b ≤ c := by
  unfold maxN
  cases Nat.ble a b with
  | true => exact hb
  | false => exact ha

/-- **Every modulus is at most sqNat Mx (depth2 (final norm bound)).** -/
theorem modB_le (Mx : Nat) (hMx : 1 ≤ Mx) : ∀ (Ls : List LayG) (Bd : List (Nat × Nat)) (D N : Nat), B1 Bd → MaxM Mx Ls →
    modB Ls Bd D N ≤ sqNat Mx (depth2 (DNg Ls Bd D N).2)
  | [], _, _, _, _, _ => Nat.le_trans hMx (LibAccSeedSize.sqNat_mono_j Mx (Nat.zero_le _))
  | (m, _, _, _) :: Ls, Bd, D, N, hB, ⟨hm, hM⟩ =>
    maxN_le2 (Nat.le_trans (sqNat_mono_m hm _) (LibAccSeedSize.sqNat_mono_j Mx
        (LibAccSeedSize.depth2_mono (dng_ge ((m, _, _, _) :: Ls) Bd D N hB))))
      (modB_le Mx hMx Ls (tlB Bd) _ _ (tlB_B1 Bd hB) hM)

theorem depth_two_mul (N : Nat) : depth (2 * N) ≤ depth N + 1 :=
  LibAccFold2.depth_min _ _ (by
    have h := depth_spec N
    rw [Nat.pow_succ]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (Nat.zero_lt_succ 1)) (Nat.le_of_eq (Nat.mul_comm _ _)))

theorem two_pow_depth2 (N Y : Nat) (h : depth N ≤ Y) : 2 ^ depth2 N ≤ 2 * Y + 3 := by
  have h1 := depth_le (depth (2 * N))
  have h2 : depth (2 * N) ≤ Y + 1 := Nat.le_trans (depth_two_mul N) (Nat.succ_le_succ h)
  exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) 1) (Nat.le_of_eq (by lib_nat)))

theorem lt_two_pow_of_depth (N Y : Nat) (h : depth N ≤ Y) : N ≤ 2 ^ Y :=
  Nat.le_of_lt (Nat.lt_of_lt_of_le (depth_spec N) (LibAccLayerNorm.pow_le_exp' (Nat.le_succ 1) h))

def MaxK (Mx : Nat) : GL → Prop
  | [] => True
  | (_, k, _, _) :: Gl => k + 1 ≤ Mx ∧ MaxK Mx Gl

theorem maxM_parL2 (Mx : Nat) : ∀ (Gl : GL) (f : Nat → List LayG), MaxK Mx Gl → MaxM Mx (parL2 (shG Gl) f)
  | [], _, _ => trivial
  | (_, _, _, _) :: Gl, _, ⟨h, hG⟩ => ⟨h, maxM_parL2 Mx Gl _ hG⟩

theorem b1_bdOf (E : Nat) : ∀ Gl : GL, GLStat E Gl → B1 (bdOf E Gl)
  | [], _ => trivial
  | (_, k, n, t) :: Gl, ⟨⟨_, hn, _⟩, hS⟩ => ⟨one_le_BP n k t E hn, b1_bdOf E Gl hS⟩

/-- **Closed-form size of the conversion.** -/
theorem size_cube (Gl : GL) (E X Mx : Nat) (hX : 1 ≤ X) (hMx : 1 ≤ Mx) (hG : GLStat E Gl) (hK : MaxK Mx Gl)
    (hBX : BX X (layT Gl []) (bdOf E Gl)) :
    (DNg (L0 Gl) (bdOf E Gl) 1 (nS [] Gl)).1 ≤ (4 * X * (2 * depth (nS [] Gl) + 4)) ^ (3 ^ Gl.length) ∧
    modB (L0 Gl) (bdOf E Gl) 1 (nS [] Gl) * (DNg (L0 Gl) (bdOf E Gl) 1 (nS [] Gl)).2 ≤
      Mx ^ (2 * (4 * X * (2 * depth (nS [] Gl) + 4)) ^ (3 ^ Gl.length) + 3) *
        2 ^ ((4 * X * (2 * depth (nS [] Gl) + 4)) ^ (3 ^ Gl.length)) := by
  have hl : (L0 Gl).length = (layT Gl []).length := by
    unfold L0; rw [len_parL2, len_shG, len_layT]
  have hB := b1_bdOf E Gl hG
  have he := dng_eq (L0 Gl) (layT Gl []) (bdOf E Gl) 1 (nS [] Gl) hl
  have hc := dn_cubeN X hX (layT Gl []) (bdOf E Gl) (nS [] Gl) hB hBX
  rw [len_layT] at hc
  rw [he]
  generalize (4 * X * (2 * depth (nS [] Gl) + 4)) ^ (3 ^ Gl.length) = Y at hc ⊢
  refine ⟨hc.1, Nat.mul_le_mul ?_ (lt_two_pow_of_depth _ Y hc.2)⟩
  have hm := modB_le Mx hMx (L0 Gl) (bdOf E Gl) 1 (nS [] Gl) hB (maxM_parL2 Mx Gl _ hK)
  rw [he] at hm
  refine Nat.le_trans hm ?_
  rw [LibAccClosedArith.sqNat_pow]
  exact LibAccLayerNorm.pow_le_exp' hMx (two_pow_depth2 _ Y hc.2)

end LibAccConvCube

#print axioms LibAccConvCube.len_parL2
#print axioms LibAccConvCube.len_shG
#print axioms LibAccConvCube.len_layT
#print axioms LibAccConvCube.dng_eq
#print axioms LibAccConvCube.dn_cubeN
#print axioms LibAccConvCube.dng_ge
#print axioms LibAccConvCube.sqNat_mono_m
#print axioms LibAccConvCube.maxN_le2
#print axioms LibAccConvCube.modB_le
#print axioms LibAccConvCube.depth_two_mul
#print axioms LibAccConvCube.two_pow_depth2
#print axioms LibAccConvCube.lt_two_pow_of_depth
#print axioms LibAccConvCube.maxM_parL2
#print axioms LibAccConvCube.b1_bdOf
#print axioms LibAccConvCube.size_cube
