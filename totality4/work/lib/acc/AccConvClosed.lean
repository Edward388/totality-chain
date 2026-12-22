/-
  lib/acc/AccConvClosed.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the
  Beigel–Tarui conversion for the chain's ACC0 formulas with every size bound explicit in the chain parameters. If kd
  and the listed primes are ≤ K, the formula f is one SYM gate over AND terms with
      term length ≤ Y   and   at most (K + 1)^(2Y+3) · 2^Y terms,
      Y = (4 X (2 (d B t L + 1) + 4))^(3^L),  X = Eb K t E · (depth 5 + depth (8 B (K + 1)) + 1),
      d = depth (K + 1),  L = (R + 1) · dpA f,  E = maxEF fac f.
    len_consL, len_tupL, seeds_le      the number of seeds is at most (((K+1)^B)^t)^L
    depth_seeds                        depth S0 ≤ d · B · t · L + 1
    conv_closed                        the conversion with these bounds
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConvCube
import lib.acc.AccMixedBX

namespace LibAccConvClosed
open LibMod LibInt LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI
  LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol LibAccGatePolL LibAccDegI LibAccGateDeg
  LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccListed LibAccSeedConv LibAccConvSize LibAccConvCube
  LibAccSeedSize LibAccB3Cube

theorem len_app2 {X : Type} : ∀ a b : List X, (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app2 a b]; generalize a.length = x; generalize b.length = y; lib_nat

theorem len_map2 {X : Type} (a : X) : ∀ l : List (List X), (l.map (fun as => a :: as)).length = l.length
  | [] => rfl
  | _ :: l => by show (l.map (fun as => a :: as)).length + 1 = l.length + 1; rw [len_map2 a l]

theorem len_consL {X : Type} (l2 : List (List X)) : ∀ l1 : List X, (consL l1 l2).length = l1.length * l2.length
  | [] => (Nat.zero_mul _).symm
  | a :: l => by
    show ((l2.map (fun as => a :: as)) ++ consL l l2).length = (l.length + 1) * l2.length
    rw [len_app2, len_map2, len_consL l2 l]
    generalize l.length = x; generalize l2.length = y; lib_nat

theorem len_rangeL : ∀ p, (rangeL p).length = p
  | 0 => rfl
  | p + 1 => by
    show (rangeL p ++ [p]).length = p + 1
    rw [len_app2, len_rangeL p]; rfl

theorem len_vecL (p : Nat) : ∀ n, (vecL p n).length = p ^ n
  | 0 => rfl
  | n + 1 => by
    show (consL (rangeL p) (vecL p n)).length = p ^ n * p
    rw [len_consL, len_rangeL, len_vecL p n, Nat.mul_comm]

theorem len_tupL (p n : Nat) : ∀ t, (tupL p n t).length = (p ^ n) ^ t
  | 0 => rfl
  | t + 1 => by
    show (consL (vecL p n) (tupL p n t)).length = (p ^ n) ^ t * p ^ n
    rw [len_consL, len_vecL, len_tupL p n t, Nat.mul_comm]

theorem pow_le_base' {a b : Nat} (h : a ≤ b) : ∀ K : Nat, a ^ K ≤ b ^ K
  | 0 => Nat.le_refl 1
  | K + 1 => Nat.mul_le_mul (pow_le_base' h K) h

section
variable (S : List Slot) (R : Nat) (ps : List Nat) (kd K B t : Nat) (hkd : kd ≤ K)
  (hps : ∀ i, i < R → nthD ps i ≤ K)
include hkd hps

/-- **Number of seeds.** -/
theorem seeds_le (v : List Bool) : ∀ L, (seedL (lbs v (glOf S R ps kd B t L))).length ≤ (((K + 1) ^ B) ^ t) ^ L
  | 0 => Nat.le_refl 1
  | L + 1 => by
    show (consL (tupL (kAt R ps kd (L + 1) + 1) B t) (seedL (lbs v (glOf S R ps kd B t L)))).length ≤ _
    rw [len_consL, len_tupL, Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul (pow_le_base' (pow_le_base'
      (Nat.succ_le_succ (LibAccMixedBX.kAt_le R ps kd K hkd hps (L + 1))) B) t) (seeds_le v L))
      (Nat.le_of_eq (Nat.mul_comm _ _))

end

theorem pow_mul2' (a : Nat) : ∀ b c : Nat, (a ^ b) ^ c = a ^ (b * c)
  | _, 0 => rfl
  | b, c + 1 => by
    show (a ^ b) ^ c * a ^ b = a ^ (b * c + b)
    rw [pow_mul2' a b c, LibAccB3Cube.pow_add']

theorem lt_pow_succ (m : Nat) : 2 ^ m < 2 ^ (m + 1) := by
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.lt_add_of_pos_right (LibAccClosedArith.one_le_pow (Nat.le_succ 1) m)

/-- **Depth of the seed count.** -/
theorem depth_seeds {N K B t L : Nat} (hN : N ≤ (((K + 1) ^ B) ^ t) ^ L) : depth N ≤ depth (K + 1) * B * t * L + 1 := by
  have h1 : K + 1 ≤ 2 ^ depth (K + 1) := Nat.le_of_lt (depth_spec (K + 1))
  have h2 : (((K + 1) ^ B) ^ t) ^ L ≤ 2 ^ (depth (K + 1) * B * t * L) := by
    rw [← pow_mul2', ← pow_mul2', ← pow_mul2']
    exact pow_le_base' (pow_le_base' (pow_le_base' h1 B) t) L
  exact LibAccFold2.depth_min _ _ (Nat.lt_of_le_of_lt (Nat.le_trans hN h2) (lt_pow_succ _))

theorem allLen_mono {K K' : Nat} (h : K ≤ K') : ∀ Ts : List (List Nat), LibAccMagNof.AllLen K Ts → LibAccMagNof.AllLen K' Ts
  | [], _ => trivial
  | _ :: Ts, hT => ⟨Nat.le_trans hT.1 h, allLen_mono h Ts hT.2⟩

theorem maxK_of (Mx : Nat) : ∀ Gl : GL, LibAccMixedSize.AllKle Mx Gl → MaxK Mx Gl
  | [], _ => trivial
  | (_, _, _, _) :: Gl, ⟨h, hG⟩ => ⟨h, maxK_of Mx Gl hG⟩

/-- the explicit length bound. -/
def Yc (X d B t L : Nat) : Nat := (4 * X * (2 * (d * B * t * L + 1) + 4)) ^ (3 ^ L)

/-- **Beigel–Tarui conversion, explicit in the chain parameters.** -/
theorem conv_closed (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B t K : Nat)
    (hR : ps.length ≤ R) (hv : VarsOK n f) (hc : ModsOK (CertP ps fac) f)
    (hkd : 1 ≤ kd ∧ Prime1 kd) (hps : ∀ i, i < R → 1 ≤ nthD ps i ∧ Prime1 (nthD ps i))
    (hB : fanA f ≤ B) (hRB : R ≤ B) (hB1 : 1 ≤ B)
    (hs : 2 * ((R + 1) * dpA f) * (toSlots n R ps fac f).length < 2 ^ t)
    (hK : kd ≤ K) (hpK : ∀ i, i < R → nthD ps i ≤ K) :
    ∃ (h : Nat → Bool) (Ts : List (List Nat)),
      LibAccMagNof.AllLen (Yc (Eb K t (maxEF fac f) * (depth 5 + depth (8 * B * (K + 1)) + 1)) (depth (K + 1)) B t
        ((R + 1) * dpA f)) Ts ∧
      Ts.length ≤ (K + 1) ^ (2 * Yc (Eb K t (maxEF fac f) * (depth 5 + depth (8 * B * (K + 1)) + 1)) (depth (K + 1)) B t
        ((R + 1) * dpA f) + 3) * 2 ^ Yc (Eb K t (maxEF fac f) * (depth 5 + depth (8 * B * (K + 1)) + 1)) (depth (K + 1)) B t
        ((R + 1) * dpA f) ∧
      ∀ x : Nat → Bool, evA x f = h (LibAccMagNof.cntT x Ts) := by
  match conv_acc_size n R ps fac f kd B t hR hv hc hkd hps hB hRB hB1 hs with
  | ⟨h, Ts, hL, hN, hval⟩ =>
  have hcOK : ModsOK (CertOK ps fac) f := mods_mono _ _ (fun _ h => h.1) f hc
  have hW : AllSl (fun s => s.2.2.length ≤ B) (toSlots n R ps fac f) :=
    allSl_app _ _ _ (allSl_varSlots B n)
      (fanin_F R ps fac f n B hB hRB (mods_mono _ _ (certP_pieces ps fac R hR) f hc))
  have hE : ∀ l j p e, j < (toSlots n R ps fac f).length →
      (gateAt l j (nthS (toSlots n R ps fac f) j)).1 = GK.modK p e → e ≤ maxEF fac f := fun l j p e hj hg =>
    match layer_prime n R ps fac f hR hcOK l j p e hj hg with
    | ⟨_, _, _, _, _, h⟩ => h
  have hGS := glStat_glOf (toSlots n R ps fac f) R ps kd B t (maxEF fac f) hkd hps hB1 hW hE ((R + 1) * dpA f)
  have hX : 1 ≤ Eb K t (maxEF fac f) * (depth 5 + depth (8 * B * (K + 1)) + 1) :=
    Nat.mul_le_mul (le_Eb3 K t _) (Nat.le_add_left 1 _)
  have hKl := LibAccMixedBX.allKle_glOf (toSlots n R ps fac f) R ps kd K B t hK hpK ((R + 1) * dpA f)
  have hBX := LibAccMixedBX.bx_glOf_m (toSlots n R ps fac f) R ps kd K B t (maxEF fac f) hK hpK ((R + 1) * dpA f) []
  have hc3 := size_cube (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f)) (maxEF fac f)
    (Eb K t (maxEF fac f) * (depth 5 + depth (8 * B * (K + 1)) + 1)) (K + 1) hX (Nat.le_add_left 1 K) hGS (maxK_of _ _ hKl) hBX
  have hd := depth_seeds (seeds_le (toSlots n R ps fac f) R ps kd K B t hK hpK [] ((R + 1) * dpA f))
  rw [len_glOf] at hc3
  have hY : (4 * (Eb K t (maxEF fac f) * (depth 5 + depth (8 * B * (K + 1)) + 1)) *
      (2 * depth (nS [] (glOf (toSlots n R ps fac f) R ps kd B t ((R + 1) * dpA f))) + 4)) ^ (3 ^ ((R + 1) * dpA f)) ≤
      Yc (Eb K t (maxEF fac f) * (depth 5 + depth (8 * B * (K + 1)) + 1)) (depth (K + 1)) B t ((R + 1) * dpA f) := by
    unfold Yc
    exact pow_le_base' (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd) 4)) _
  refine ⟨h, Ts, allLen_mono (Nat.le_trans hc3.1 hY) Ts hL, Nat.le_trans hN (Nat.le_trans hc3.2 ?_), hval⟩
  exact Nat.mul_le_mul (LibAccLayerNorm.pow_le_exp' (Nat.le_add_left 1 K)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hY) 3))
    (LibAccLayerNorm.pow_le_exp' (Nat.le_succ 1) hY)

end LibAccConvClosed

#print axioms LibAccConvClosed.len_app2
#print axioms LibAccConvClosed.len_map2
#print axioms LibAccConvClosed.len_consL
#print axioms LibAccConvClosed.len_rangeL
#print axioms LibAccConvClosed.len_vecL
#print axioms LibAccConvClosed.len_tupL
#print axioms LibAccConvClosed.pow_le_base'
#print axioms LibAccConvClosed.seeds_le
#print axioms LibAccConvClosed.pow_mul2'
#print axioms LibAccConvClosed.lt_pow_succ
#print axioms LibAccConvClosed.depth_seeds
#print axioms LibAccConvClosed.allLen_mono
#print axioms LibAccConvClosed.maxK_of
#print axioms LibAccConvClosed.conv_closed
