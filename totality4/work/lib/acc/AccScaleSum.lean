import lib.acc.AccGeoCut
import lib.acc.AccDep2Sub
/-
  lib/acc/AccScaleSum.lean — T46 shared library, P vs NP cell 5' (round 374, wall W60: all scales failing).
  Layer gates i < r with input predicates N i on [0, n), fan-ins d_i = cX (N i) n, W = sum of d_i, M = n! + 1, scales
  K_j = K0 2^j ≤ M for j < J. A gate is bad for X if it has two X-inputs; Sc counts bad gates. If at every scale and
  every hash member X_{α,β} the set is small, |X| + 1 ≤ C (Sc + 2), then n K0 J ≤ 4 C K0 W + 4 C M (all_fail).
  Proof: average at each scale (AccHashAvg.sumX, sumP, bad_le), weight scales by 2^(J - j) (wsum), and bound every
  gate by the geometric cutoff with A = M^2, B = d_i^2 K0^2, D = d_i M K0 (AccGeoCut.geo).
    pX_le_sq, sB_le_one, sB_le_pairs, scale_avg, wsum_add, wsum_mul, wsum_gsum, wsum_pow, wsum_congr_lt, wsum_mono_lt,
    all_fail
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccScaleSum
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap gsum_add fact)
open LibAccHashCnt (ind gsum_const)
open LibAccHashAvg (gsum_le gsum_mul cX pX bad_le swap3 inX sumX sumP)
open LibAccGeoCut (wsum wsum_one geo pow2_add)

theorem pX_le_sq (Q : Nat → Bool) : ∀ n, pX Q n ≤ cX Q n * cX Q n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    show pX Q n + gsum (fun j' => ind (Q j' && Q n)) n ≤ (cX Q n + ind (Q n)) * (cX Q n + ind (Q n))
    have ih := pX_le_sq Q n
    cases Q n
    · have e : gsum (fun j' => ind (Q j' && false)) n = 0 :=
        Nat.le_antisymm (Nat.le_trans (gsum_le _ (fun _ => 0) n (fun j' _ => by cases Q j' <;> exact Nat.le_refl 0))
          (Nat.le_of_eq (LibAccHashAvg.gsum_zero n))) (Nat.zero_le _)
      rw [e]
      show pX Q n + 0 ≤ (cX Q n + 0) * (cX Q n + 0)
      rw [Nat.add_zero, Nat.add_zero]; exact ih
    · have e : gsum (fun j' => ind (Q j' && true)) n = cX Q n :=
        gsum_congr _ _ n (fun j' _ => by cases Q j' <;> rfl)
      rw [e]
      show pX Q n + cX Q n ≤ (cX Q n + 1) * (cX Q n + 1)
      refine Nat.le_trans (Nat.add_le_add_right ih _) ?_
      generalize cX Q n = c
      rw [show (c + 1) * (c + 1) = c * c + c + (c + 1) by lib_nat]
      exact Nat.le_add_right _ _

def bad (N X : Nat → Bool) (n : Nat) : Bool := Nat.ble 2 (cX (fun j => N j && X j) n)

/-- bad-count of one gate summed over the family at width K. -/
def sB (N : Nat → Bool) (n K : Nat) : Nat :=
  gsum (fun a => gsum (fun b => ind (bad N (inX (fact n) K a b) n)) (fact n + 1)) (fact n + 1)

theorem ind_le_one (b : Bool) : ind b ≤ 1 := by cases b <;> decide

theorem sB_le_one (N : Nat → Bool) (n K : Nat) : sB N n K ≤ (fact n + 1) * (fact n + 1) := by
  refine Nat.le_trans (gsum_le _ (fun _ => (fact n + 1) * 1) _ (fun a _ =>
    Nat.le_trans (gsum_le _ (fun _ => 1) _ (fun b _ => ind_le_one _)) (Nat.le_of_eq (gsum_const 1 _)))) ?_
  rw [gsum_const, Nat.mul_one]
  exact Nat.le_refl _

theorem sB_le_pairs (N : Nat → Bool) (n K : Nat) (hK : K ≤ fact n + 1) : sB N n K ≤ pX N n * (K * K) := by
  refine Nat.le_trans (gsum_le _ _ _ (fun a _ => gsum_le _ (fun b => pX (fun j => N j && inX (fact n) K a b j) n) _
    (fun b _ => bad_le _ n))) (Nat.le_of_eq (sumP n K hK N))

/-- bad gates of the whole layer at one member. -/
def Sc (Ns : Nat → Nat → Bool) (r n K a b : Nat) : Nat := gsum (fun i => ind (bad (Ns i) (inX (fact n) K a b) n)) r

/-- **One scale.** If every member is small, n M K + M^2 ≤ C (sum of sB) + 2 C M^2. -/
theorem scale_avg (Ns : Nat → Nat → Bool) (r n K C : Nat) (hK : K ≤ fact n + 1)
    (hF : ∀ a b, a < fact n + 1 → b < fact n + 1 → cX (inX (fact n) K a b) n + 1 ≤ C * (Sc Ns r n K a b + 2)) :
    n * ((fact n + 1) * K) + (fact n + 1) * (fact n + 1)
      ≤ C * gsum (fun i => sB (Ns i) n K) r + 2 * C * ((fact n + 1) * (fact n + 1)) := by
  have s1 := gsum_le _ _ (fact n + 1) (fun a ha => gsum_le _ _ (fact n + 1) (fun b hb => hF a b ha hb))
  rw [gsum_congr _ (fun a => gsum (fun b => cX (inX (fact n) K a b) n) (fact n + 1) + (fact n + 1) * 1) (fact n + 1)
      (fun a _ => by rw [gsum_add, gsum_const]), gsum_add, sumX (fact n) K n hK, gsum_const] at s1
  refine Nat.le_trans (Nat.le_of_eq (by rw [Nat.mul_one])) (Nat.le_trans s1 (Nat.le_of_eq ?_))
  rw [gsum_congr _ (fun a => C * gsum (fun b => Sc Ns r n K a b) (fact n + 1) + (fact n + 1) * (C * 2)) (fact n + 1)
      (fun a _ => by
        rw [gsum_congr _ (fun b => C * Sc Ns r n K a b + C * 2) (fact n + 1) (fun b _ => Nat.mul_add C _ 2),
          gsum_add, gsum_mul, gsum_const]),
    gsum_add, gsum_mul, gsum_const]
  have sw : gsum (fun a => gsum (fun b => Sc Ns r n K a b) (fact n + 1)) (fact n + 1) = gsum (fun i => sB (Ns i) n K) r :=
    swap3 (fun a b i => ind (bad (Ns i) (inX (fact n) K a b) n)) (fact n + 1) r
  rw [sw]
  generalize gsum (fun i => sB (Ns i) n K) r = G
  generalize fact n + 1 = M
  lib_nat

theorem wsum_add (s t : Nat → Nat) : ∀ J, wsum (fun j => s j + t j) J = wsum s J + wsum t J
  | 0 => rfl
  | J + 1 => by
    show 2 * wsum (fun j => s j + t j) J + 2 * (s J + t J) = 2 * wsum s J + 2 * s J + (2 * wsum t J + 2 * t J)
    rw [wsum_add s t J]
    generalize wsum s J = a
    generalize wsum t J = b
    lib_nat

theorem wsum_mul (c : Nat) (s : Nat → Nat) : ∀ J, wsum (fun j => c * s j) J = c * wsum s J
  | 0 => (Nat.mul_zero c).symm
  | J + 1 => by
    show 2 * wsum (fun j => c * s j) J + 2 * (c * s J) = c * (2 * wsum s J + 2 * s J)
    rw [wsum_mul c s J]
    generalize wsum s J = a
    lib_nat

theorem wsum_gsum (f : Nat → Nat → Nat) (r : Nat) : ∀ J, wsum (fun j => gsum (fun i => f i j) r) J = gsum (fun i => wsum (f i) J) r
  | 0 => by show 0 = gsum (fun _ => 0) r; rw [LibAccHashAvg.gsum_zero]
  | J + 1 => by
    show 2 * wsum (fun j => gsum (fun i => f i j) r) J + 2 * gsum (fun i => f i J) r
      = gsum (fun i => 2 * wsum (f i) J + 2 * f i J) r
    rw [wsum_gsum f r J, gsum_add, gsum_mul, gsum_mul]

theorem wsum_pow : ∀ J, wsum (fun j => 2 ^ j) J = J * 2 ^ J
  | 0 => rfl
  | J + 1 => by
    show 2 * wsum (fun j => 2 ^ j) J + 2 * 2 ^ J = (J + 1) * (2 ^ J * 2)
    rw [wsum_pow J]
    generalize 2 ^ J = p
    lib_nat

theorem wsum_mono_lt (s t : Nat → Nat) : ∀ J, (∀ j, j < J → s j ≤ t j) → wsum s J ≤ wsum t J
  | 0, _ => Nat.le_refl 0
  | J + 1, h => Nat.add_le_add (Nat.mul_le_mul_left 2 (wsum_mono_lt s t J (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self J)))))
      (Nat.mul_le_mul_left 2 (h J (Nat.lt_succ_self J)))

theorem wsum_congr_lt (s t : Nat → Nat) (J : Nat) (h : ∀ j, j < J → s j = t j) : wsum s J = wsum t J :=
  Nat.le_antisymm (wsum_mono_lt s t J (fun j hj => Nat.le_of_eq (h j hj)))
    (wsum_mono_lt t s J (fun j hj => Nat.le_of_eq (h j hj).symm))

theorem wsum_c (c : Nat) : ∀ J, wsum (fun _ => c) J = c * wsum (fun _ => 1) J
  | 0 => (Nat.mul_zero c).symm
  | J + 1 => by
    show 2 * wsum (fun _ => c) J + 2 * c = c * (2 * wsum (fun _ => 1) J + 2 * 1)
    rw [wsum_c c J]
    generalize wsum (fun _ => 1) J = a
    lib_nat

theorem pow2_pos : ∀ J, 0 < 2 ^ J
  | 0 => Nat.succ_pos 0
  | J + 1 => Nat.mul_pos (pow2_pos J) (by decide)

/-- **All scales failing.** -/
theorem all_fail (Ns : Nat → Nat → Bool) (r n K0 J C : Nat) (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1)
    (hF : ∀ j, j < J → ∀ a b, a < fact n + 1 → b < fact n + 1 →
      cX (inX (fact n) (K0 * 2 ^ j) a b) n + 1 ≤ C * (Sc Ns r n (K0 * 2 ^ j) a b + 2)) :
    n * K0 * J ≤ 4 * C * K0 * gsum (fun i => cX (Ns i) n) r + 4 * C * (fact n + 1) := by
  let M := fact n + 1
  let s : Nat → Nat → Nat := fun i j => cond (Nat.blt j J) (sB (Ns i) n (K0 * 2 ^ j)) 0
  have hsA : ∀ i j, s i j ≤ M * M := by
    intro i j
    show cond (Nat.blt j J) _ 0 ≤ _
    cases Nat.blt j J
    · exact Nat.zero_le _
    · exact sB_le_one _ n _
  have hsB : ∀ i j, s i j ≤ (cX (Ns i) n * cX (Ns i) n * (K0 * K0)) * (2 ^ j * 2 ^ j) := by
    intro i j
    show cond (Nat.blt j J) _ 0 ≤ _
    cases hb : Nat.blt j J
    · exact Nat.zero_le _
    · refine Nat.le_trans (sB_le_pairs _ n _ (hK j (Nat.le_of_ble_eq_true hb))) ?_
      refine Nat.le_trans (Nat.mul_le_mul_right _ (pX_le_sq (Ns i) n)) (Nat.le_of_eq ?_)
      generalize cX (Ns i) n = d
      generalize 2 ^ j = p
      lib_nat
  have hg : ∀ i, wsum (s i) J ≤ 4 * (cX (Ns i) n * M * K0) * 2 ^ J := by
    intro i
    apply geo (s i) (M * M) (cX (Ns i) n * cX (Ns i) n * (K0 * K0)) (cX (Ns i) n * M * K0) J (hsA i) (hsB i)
    apply Nat.le_of_eq
    generalize cX (Ns i) n = d
    lib_nat
  have per : ∀ j, j < J → n * (M * (K0 * 2 ^ j)) + M * M ≤ C * gsum (fun i => s i j) r + 2 * C * (M * M) := by
    intro j hj
    have e : gsum (fun i => s i j) r = gsum (fun i => sB (Ns i) n (K0 * 2 ^ j)) r := by
      apply gsum_congr
      intro i _
      show cond (Nat.blt j J) _ 0 = _
      rw [LibAccSignQ.blt_lt hj]; rfl
    rw [e]
    exact scale_avg Ns r n (K0 * 2 ^ j) C (hK j hj) (hF j hj)
  have tot := wsum_mono_lt _ _ J per
  rw [wsum_add (fun j => n * (M * (K0 * 2 ^ j))) (fun _ => M * M) J,
    wsum_add (fun j => C * gsum (fun i => s i j) r) (fun _ => 2 * C * (M * M)) J,
    wsum_mul C (fun j => gsum (fun i => s i j) r) J, wsum_gsum s r J, wsum_c (2 * C * (M * M)) J,
    wsum_congr_lt (fun j => n * (M * (K0 * 2 ^ j))) (fun j => (n * M * K0) * 2 ^ j) J (fun j _ => by lib_nat),
    wsum_mul (n * M * K0) (fun j => 2 ^ j) J, wsum_pow] at tot
  have g2 := gsum_le _ _ r (fun i _ => hg i)
  have w1 := wsum_one J
  have bound : n * M * K0 * (J * 2 ^ J) ≤ (4 * C * K0 * gsum (fun i => cX (Ns i) n) r + 4 * C * M) * (M * 2 ^ J) := by
    have t1 := Nat.le_trans (Nat.le_add_right _ _) tot
    refine Nat.le_trans t1 ?_
    have g3 : C * gsum (fun i => wsum (s i) J) r ≤ C * (4 * M * K0 * 2 ^ J * gsum (fun i => cX (Ns i) n) r) := by
      refine Nat.mul_le_mul_left C (Nat.le_trans g2 (Nat.le_of_eq ?_))
      rw [← gsum_mul]
      apply gsum_congr
      intro i _
      generalize cX (Ns i) n = d
      lib_nat
    have g4 : 2 * C * (M * M) * wsum (fun _ => 1) J ≤ 2 * C * (M * M) * (2 * 2 ^ J) :=
      Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right _ 2) w1)
    refine Nat.le_trans (Nat.add_le_add g3 g4) (Nat.le_of_eq ?_)
    generalize gsum (fun i => cX (Ns i) n) r = Wt
    generalize 2 ^ J = p
    lib_nat
  have pos : 0 < M * 2 ^ J := Nat.mul_pos (Nat.succ_pos _) (pow2_pos J)
  refine Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_of_eq ?_) bound) pos
  generalize 2 ^ J = p
  lib_nat

end LibAccScaleSum

#print axioms LibAccScaleSum.pX_le_sq
#print axioms LibAccScaleSum.ind_le_one
#print axioms LibAccScaleSum.sB_le_one
#print axioms LibAccScaleSum.sB_le_pairs
#print axioms LibAccScaleSum.scale_avg
#print axioms LibAccScaleSum.wsum_add
#print axioms LibAccScaleSum.wsum_mul
#print axioms LibAccScaleSum.wsum_gsum
#print axioms LibAccScaleSum.wsum_pow
#print axioms LibAccScaleSum.wsum_mono_lt
#print axioms LibAccScaleSum.wsum_congr_lt
#print axioms LibAccScaleSum.wsum_c
#print axioms LibAccScaleSum.pow2_pos
#print axioms LibAccScaleSum.all_fail
