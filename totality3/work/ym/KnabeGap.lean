/-
  ym/KnabeGap — T45 / T45C, steps CL3 and CL5: a finite-size criterion for a spectral gap uniform in the volume.
  H = Σ_i P_i with projections P_i (for the heat-bath dynamics of a lattice gauge theory P_e = 1 − E_e, E_e the conditional
  expectation over the link e).  For a vector v put p i = <v, P_i v> = |P_i v|² and g i j = Re <P_i v, P_j v>; then
  <v, H v> = Σ p i and |H v|² = Σ_ij g i j.  Blocks B carry weights w B i in {0, 1}, H_B = Σ_i w B i P_i.
    knabe   if every block has <v, H_B² v> ≥ ε <v, H_B v>, every i lies in m blocks, every pair i ≠ j lies together in
            exactly a blocks, or in at most a blocks when g i j ≥ 0 (as for commuting projections), then
                 ε m <H>  ≤  a <H²> + (m − a) <H>,
            i.e. H² ≥ γ H with aγ = εm − (m − a), in every volume with the same constants.
  So a gap above the threshold (m − a)/m in ONE block size gives a gap in every volume.  The number of blocks and of
  indices is arbitrary.  Whether the threshold is passed at weak coupling is open.
  After S. Knabe's argument for spin chains, written for arbitrary block families.  Lean 4 core only, no axioms.
-/
import ym.UVRec
import ym.SecondRing

namespace KnabeGap

open YMChain QBinom UVRec

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sum_zero : ∀ n, sumN K (fun _ => K.zero) n = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (sumN K (fun _ => K.zero) n) K.zero = K.zero
    rw [sum_zero n]
    lib_ring

theorem comm (F : Nat → Nat → R) (n : Nat) : ∀ b,
    sumN K (fun B => sumN K (fun i => F B i) n) b = sumN K (fun i => sumN K (fun B => F B i) b) n
  | 0 => (sum_zero K n).symm
  | b + 1 => by
    show K.add (sumN K (fun B => sumN K (fun i => F B i) n) b) (sumN K (fun i => F b i) n) =
      sumN K (fun i => K.add (sumN K (fun B => F B i) b) (F b i)) n
    rw [comm F n b, sumN_add K (fun i => sumN K (fun B => F B i) b) (fun i => F b i) n]

theorem mulr (c : R) (f : Nat → R) (n : Nat) : sumN K (fun k => K.mul (f k) c) n = K.mul (sumN K f n) c := by
  rw [sumN_ext K (fun k => K.mul (f k) c) (fun k => K.mul c (f k)) (fun k => K.mul_comm _ _) n, sumN_mul K c f n, K.mul_comm]

/-- the diagonal indicator -/
def dl (K : DetChain.CRing R) : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | _ + 1, 0 => K.zero
  | i + 1, j + 1 => dl K i j

theorem dl_self : ∀ i, dl K i i = K.one
  | 0 => rfl
  | i + 1 => dl_self i

theorem dl_nn (h1 : O.le K.zero K.one) : ∀ i j, O.le K.zero (dl K i j)
  | 0, 0 => h1
  | 0, _ + 1 => O.le_refl _
  | _ + 1, 0 => O.le_refl _
  | i + 1, j + 1 => dl_nn h1 i j

theorem dl_ne : ∀ i j, i ≠ j → dl K i j = K.zero
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | i + 1, j + 1, h => dl_ne i j (fun e => h (congrArg Nat.succ e))

theorem dl_sum (x : R) : ∀ n i, i < n → sumN K (fun j => K.mul (dl K i j) x) n = x
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by
    rw [sumN_shift K (fun j => K.mul (dl K 0 j) x) n]
    show K.add (K.mul K.one x) (sumN K (fun k => K.mul K.zero x) n) = x
    rw [sumN_ext K (fun _ => K.mul K.zero x) (fun _ => K.zero) (fun _ => by lib_ring) n, sum_zero]
    lib_ring
  | n + 1, i + 1, h => by
    rw [sumN_shift K (fun j => K.mul (dl K (i + 1) j) x) n]
    show K.add (K.mul K.zero x) (sumN K (fun j => K.mul (dl K i j) x) n) = x
    rw [dl_sum x n i (Nat.lt_of_succ_lt_succ h)]
    lib_ring

/-- the number of blocks containing both i and j -/
def cnt (w : Nat → Nat → R) (b i j : Nat) : R := sumN K (fun B => K.mul (w B i) (w B j)) b

/-- Σ_B |H_B v|² = Σ_ij cnt i j · g i j -/
theorem blocks (w g : Nat → Nat → R) (b n : Nat) :
    sumN K (fun B => sumN K (fun i => sumN K (fun j => K.mul (K.mul (w B i) (w B j)) (g i j)) n) n) b =
      sumN K (fun i => sumN K (fun j => K.mul (cnt K w b i j) (g i j)) n) n := by
  rw [comm K (fun B i => sumN K (fun j => K.mul (K.mul (w B i) (w B j)) (g i j)) n) n b]
  refine sumN_ext K _ _ (fun i => ?_) n
  rw [comm K (fun B j => K.mul (K.mul (w B i) (w B j)) (g i j)) n b]
  exact sumN_ext K _ _ (fun j => mulr K (g i j) (fun B => K.mul (w B i) (w B j)) b) n

/-- **the finite-size criterion**: a gap ε in every block of a family gives H² ≥ γ H with a·γ = ε·m − (m − a) -/
theorem knabe (h1 : O.le K.zero K.one) (w g : Nat → Nat → R) (p : Nat → R) (b n : Nat) (ε m a : R)
    (hloc : ∀ B, B < b → O.le (K.mul ε (sumN K (fun i => K.mul (w B i) (p i)) n))
      (sumN K (fun i => sumN K (fun j => K.mul (K.mul (w B i) (w B j)) (g i j)) n) n))
    (hw : ∀ i, i < n → sumN K (fun B => w B i) b = m) (hd : ∀ i, i < n → cnt K w b i i = m)
    (hg : ∀ i, i < n → g i i = p i)
    (hc : ∀ i j, i < n → j < n → i ≠ j → cnt K w b i j = a ∨ (O.le (cnt K w b i j) a ∧ O.le K.zero (g i j))) :
    O.le (K.mul (K.mul ε m) (sumN K p n))
      (K.add (K.mul a (sumN K (fun i => sumN K (fun j => g i j) n) n)) (K.mul (K.add m (K.neg a)) (sumN K p n))) := by
  have s1 := sum_mono K O _ _ b hloc
  rw [blocks K w g b n, sumN_mul K ε (fun B => sumN K (fun i => K.mul (w B i) (p i)) n) b,
    comm K (fun B i => K.mul (w B i) (p i)) n b] at s1
  have e1 : sumN K (fun i => sumN K (fun B => K.mul (w B i) (p i)) b) n = K.mul m (sumN K p n) := by
    rw [← sumN_mul K m p n]
    refine SecondRing.sumN_ext_lt K _ _ n (fun i hi => ?_)
    rw [mulr K (p i) (fun B => w B i) b, hw i hi]
  rw [e1] at s1
  have s2 : O.le (sumN K (fun i => sumN K (fun j => K.mul (cnt K w b i j) (g i j)) n) n)
      (sumN K (fun i => K.add (K.mul a (sumN K (fun j => g i j) n)) (K.mul (K.add m (K.neg a)) (p i))) n) := by
    refine sum_mono K O _ _ n (fun i hi => ?_)
    have t := sum_mono K O (fun j => K.mul (cnt K w b i j) (g i j))
      (fun j => K.add (K.mul a (g i j)) (K.mul (dl K i j) (K.mul (K.add m (K.neg a)) (p i)))) n (fun j hj => by
        show O.le (K.mul (cnt K w b i j) (g i j)) (K.add (K.mul a (g i j)) (K.mul (dl K i j) (K.mul (K.add m (K.neg a)) (p i))))
        cases Nat.decEq i j with
        | isTrue e =>
          rw [← e, hd i hi, dl_self, hg i hi]
          exact of_cert K O _ _ K.zero (O.le_refl _) (by lib_ring)
        | isFalse ne =>
          rw [dl_ne K i j ne]
          cases hc i j hi hj ne with
          | inl h => rw [h]; exact of_cert K O _ _ K.zero (O.le_refl _) (by lib_ring)
          | inr h => exact of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ h.1) h.2) (by lib_ring))
    rw [sumN_add K (fun j => K.mul a (g i j)) (fun j => K.mul (dl K i j) (K.mul (K.add m (K.neg a)) (p i))) n,
      dl_sum K _ n i hi, sumN_mul K a (fun j => g i j) n] at t
    exact t
  rw [sumN_add K (fun i => K.mul a (sumN K (fun j => g i j) n)) (fun i => K.mul (K.add m (K.neg a)) (p i)) n,
    sumN_mul K a (fun i => sumN K (fun j => g i j) n) n, sumN_mul K (K.add m (K.neg a)) p n] at s2
  have s3 := O.le_trans _ _ _ s1 s2
  have e2 : K.mul (K.mul ε m) (sumN K p n) = K.mul ε (K.mul m (sumN K p n)) := by
    generalize sumN K p n = P
    lib_ring
  rw [e2]
  exact s3

end KnabeGap

#print axioms KnabeGap.comm
#print axioms KnabeGap.dl_sum
#print axioms KnabeGap.blocks
#print axioms KnabeGap.knabe
