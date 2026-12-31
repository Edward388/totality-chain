/-
  T330 piece 3520. found/Pnp3520 -- chain 3, step c5d-13l: the numeric conditions of every msOf step from final bounds.
  Under the positivity of Pnp3518 (D, N >= 1, head bounds >= 1 for j < J), every number met at step j < J of the msOf
  loop is at most M as soon as the final D_J <= M, 16 N_J + 4 <= M and the j-th modulus sqNat (k_j + 1) (depth2 N_j)
  is at most M: the products D (3^d h) and N (aN d h')^D are the next D and N, all their factors are smaller, and the
  depth terms are at most 16 N + 4 (numX_all). So the hypotheses hnum of vb_msOfN (Pnp3516) reduce to three bounds.
    * aN_mono_j, le_pow_self, dnS_le, dep_le, ar123, numX_all.
  CIC dependence: none.
-/
import found.Pnp3518
import found.Pnp3202
import found.Pnp3339
import lib.acc.AccSeedSize
import lib.acc.AccAmpDepth
import lib.Semi
namespace Found.Pnp3520
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3306 (glTy)
open Found.Pnp3514 (tlN dnS)
open Found.Pnp3516 (hdL NumX)
open Found.Pnp3518 (HdOk dnS_pos dnS_succ le_mul_r one_le_mul')

theorem aN_mono_j (n i : Nat) : forall d, Nat.le i d -> LibAccFoldI.aN i n <= LibAccFoldI.aN d n
  | _, .refl => Nat.le_refl _
  | d + 1, .step h => Nat.le_trans (aN_mono_j n i d h) (LibAccFoldI.le_amp (LibAccFoldI.aN d n))

theorem le_pow_self (x D : Nat) (hx : 1 <= x) (hD : 1 <= D) : x <= Nat.pow x D :=
  Nat.le_trans (Nat.le_of_eq (Nat.one_mul x).symm) (Found.Pnp3202.pow_mono x 1 hx D hD)

section
variable (B : List (Nat × Nat)) (D N J : Nat)

theorem dnS_le (hH : HdOk B D N J) (j : Nat) : forall m, Nat.le j m -> m <= J ->
    (dnS B D N j).2.1 <= (dnS B D N m).2.1 /\ (dnS B D N j).2.2 <= (dnS B D N m).2.2
  | _, .refl, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | m + 1, .step h, hm => by
    obtain ⟨a, b⟩ := dnS_le hH j m h (Nat.le_of_succ_le hm)
    obtain ⟨c, e⟩ := dnS_succ B D N J hH m hm
    exact ⟨Nat.le_trans a c, Nat.le_trans b e⟩
end

theorem dep_le (N : Nat) : LibAccAmpDepth.depth (Nat.mul 2 N) <= 4 * N := by
  have h1 := LibAccAmpDepth.depth_le (Nat.mul 2 N)
  have h2 := LibAccAmpDepth.lt_pow2 (LibAccAmpDepth.depth (Nat.mul 2 N))
  have e : 2 * Nat.mul 2 N + 1 = 4 * N + 1 := by
    show 2 * (2 * N) + 1 = 4 * N + 1
    lib_nat
  exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 (Nat.le_of_eq e)))

theorem e16 (N : Nat) : (4 * N + 4 * N + 2) + (4 * N + 4 * N + 2) = 16 * N + 4 := by lib_nat
theorem e8 (N : Nat) : (Nat.mul 2 N + Nat.mul 2 N + 2) + (Nat.mul 2 N + Nat.mul 2 N + 2) = 8 * N + 4 := by
  show (2 * N + 2 * N + 2) + (2 * N + 2 * N + 2) = 8 * N + 4
  lib_nat

theorem ar123 (N NJ M : Nat) (hN : N <= NJ) (hM : 16 * NJ + 4 <= M) :
    Nat.le (Nat.mul 2 N) M /\
    (Nat.mul 2 N + Nat.mul 2 N + 2) + (Nat.mul 2 N + Nat.mul 2 N + 2) <= M /\
    (LibAccAmpDepth.depth (Nat.mul 2 N) + LibAccAmpDepth.depth (Nat.mul 2 N) + 2) +
      (LibAccAmpDepth.depth (Nat.mul 2 N) + LibAccAmpDepth.depth (Nat.mul 2 N) + 2) <= M := by
  have hN16 : 16 * N + 4 <= M := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hN) 4) hM
  have h8 : 8 * N + 4 <= 16 * N + 4 := Nat.add_le_add_right (Nat.mul_le_mul_right N (Nat.le_of_ble_eq_true rfl)) 4
  have h2 : Nat.mul 2 N <= 8 * N + 4 :=
    Nat.le_trans (Nat.mul_le_mul_right N (Nat.le_of_ble_eq_true rfl)) (Nat.le_add_right _ 4)
  have d := dep_le N
  refine ⟨Nat.le_trans h2 (Nat.le_trans h8 hN16), Nat.le_trans (Nat.le_of_eq (e8 N)) (Nat.le_trans h8 hN16), ?_⟩
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add d d) 2) (Nat.add_le_add_right (Nat.add_le_add d d) 2))
    (Nat.le_trans (Nat.le_of_eq (e16 N)) hN16)

/-- **the numeric conditions of every msOf step from three bounds.** -/
theorem numX_all (M : Nat) (Gl : List (Ty.D glTy)) (B : List (Nat × Nat)) (D N J : Nat)
    (hD : 1 <= D) (hN : 1 <= N) (hH : HdOk B D N J)
    (hDJ : (dnS B D N J).2.1 <= M) (hNJ : 16 * (dnS B D N J).2.2 + 4 <= M)
    (hQ : forall j, j < J -> LibAccEvalI.sqNat (Nat.succ (hdL (tlN j Gl)).2.1) (LibAccDepth2.depth2 (dnS B D N j).2.2) <= M) :
    forall j, j < J -> NumX M (tlN j Gl) (dnS B D N j).1 (dnS B D N j).2.1 (dnS B D N j).2.2 := by
  intro j hj
  obtain ⟨pD, pN⟩ := dnS_pos B D N J hD hN hH j (Nat.le_of_lt hj)
  obtain ⟨h1, h2⟩ := hH j hj
  obtain ⟨fD, fN⟩ := dnS_le B D N J hH (j + 1) J hj (Nat.le_refl J)
  have hNJM : (dnS B D N J).2.2 <= M :=
    Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.le_of_ble_eq_true rfl)) (Nat.le_add_right _ 4)) hNJ
  have hNj : (dnS B D N j).2.2 <= (dnS B D N J).2.2 :=
    Nat.le_trans (le_mul_r _ _ (LibAccClosedArith.one_le_pow (LibAccMixedSize.one_le_aN _ _ h2) _)) fN
  obtain ⟨a1, a2, a3⟩ := ar123 (dnS B D N j).2.2 (dnS B D N J).2.2 M hNj hNJ
  have p3 : 1 <= Nat.pow 3 (LibAccDepth2.depth2 (dnS B D N j).2.2) :=
    LibAccClosedArith.one_le_pow (Nat.le_succ_of_le (Nat.le_succ 1)) _
  have c6 : Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 (dnS B D N j).2.2)) (LibAccDepthBd.hdB (dnS B D N j).1).1 <= M :=
    Nat.le_trans (Found.Pnp3339.le_mul_l _ _ pD) (Nat.le_trans fD hDJ)
  have c4 : forall i, Nat.le i (LibAccDepth2.depth2 (dnS B D N j).2.2) -> Nat.le (Nat.pow 3 i) M := fun i hi =>
    Nat.le_trans (Found.Pnp3202.pow_mono 3 i (Nat.le_succ_of_le (Nat.le_succ 1)) _ hi)
      (Nat.le_trans (le_mul_r _ _ h1) c6)
  have q1 : 1 <= LibAccFoldI.aN (LibAccDepth2.depth2 (dnS B D N j).2.2) (LibAccDepthBd.hdB (dnS B D N j).1).2 :=
    LibAccMixedSize.one_le_aN _ _ h2
  have c13 : Nat.mul (dnS B D N j).2.2 (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 (dnS B D N j).2.2)
      (LibAccDepthBd.hdB (dnS B D N j).1).2) (dnS B D N j).2.1) <= M := Nat.le_trans fN hNJM
  have c11 : forall i, Nat.le i (dnS B D N j).2.1 -> Nat.le (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 (dnS B D N j).2.2)
      (LibAccDepthBd.hdB (dnS B D N j).1).2) i) M := fun i hi =>
    Nat.le_trans (Found.Pnp3202.pow_mono _ i q1 _ hi) (Nat.le_trans (Found.Pnp3339.le_mul_l _ _ pN) c13)
  have c10 : forall i, Nat.le i (LibAccDepth2.depth2 (dnS B D N j).2.2) ->
      Nat.le (LibAccFoldI.aN i (LibAccDepthBd.hdB (dnS B D N j).1).2) M := fun i hi =>
    Nat.le_trans (aN_mono_j _ i _ hi) (Nat.le_trans (le_pow_self _ _ q1 pD) (c11 _ (Nat.le_refl _)))
  have hq := hQ j hj
  refine ⟨a1, a2, a3, c4, ?_, c6, ?_, ?_, ?_, c10, c11, ?_, c13, ?_, ?_⟩
  · exact Nat.le_trans (Found.Pnp3339.le_mul_l _ _ p3) c6
  · exact Nat.le_trans (Nat.le_trans (le_mul_r _ _ (one_le_mul' _ _ p3 h1)) fD) hDJ
  · exact Nat.le_trans fD hDJ
  · exact Nat.le_trans (LibAccFoldI.le_aN _ (LibAccDepth2.depth2 (dnS B D N j).2.2)) (c10 _ (Nat.le_refl _))
  · exact Nat.le_trans hNj hNJM
  · exact Nat.le_trans (LibAccSeedSize.sqNat_mono_j _ (Nat.zero_le _)) hq
  · exact fun i hi => Nat.le_trans (LibAccSeedSize.sqNat_mono_j _ hi) hq

end Found.Pnp3520

#print axioms Found.Pnp3520.aN_mono_j
#print axioms Found.Pnp3520.le_pow_self
#print axioms Found.Pnp3520.dnS_le
#print axioms Found.Pnp3520.dep_le
#print axioms Found.Pnp3520.e16
#print axioms Found.Pnp3520.e8
#print axioms Found.Pnp3520.ar123
#print axioms Found.Pnp3520.numX_all
