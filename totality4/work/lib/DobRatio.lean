/-
  lib/DobRatio.lean — T46 shared library: one-site distances from ratio bounds, and a common normalisation of finitely
  bounded weights in the natural numbers (tools for lib/Dobrushin with product weights).
    mn, ex       common part and excess:  a = mn a b + ex a b,  b = mn a b + ex b a
    TV_ratio     equal totals W, r w ≤ (r + t) w' pointwise and t W ≤ (r + t) c  ->  distance at most c
    fac, cof     B! and a cofactor with  cof B z * z = B!  for 1 ≤ z ≤ B
    nrm          w(b) cof B (Σ w): the normalised weight, with total B!
    nrm_ratio    a w ≤ (a + e) w' and a w' ≤ (a + e) w  ->  a^2 nrm w ≤ (a + e)^2 nrm w'
    nrm_tv       hence, after scaling by (a + e)^2, distance at most e (2 a + e) B! against the total (a + e)^2 B!
    ratio_check  spot check
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobProd
import lib.IntRing

namespace LibDobRatio
open LibSum LibSemi LibKernelMix LibDobProd

/-! ## Common part and excess -/

def mn : Nat → Nat → Nat
  | 0 => fun _ => 0
  | a + 1 => fun b => match b with
    | 0 => 0
    | b + 1 => mn a b + 1

def ex : Nat → Nat → Nat
  | 0 => fun _ => 0
  | a + 1 => fun b => match b with
    | 0 => a + 1
    | b + 1 => ex a b

theorem mn_zero : ∀ a, mn a 0 = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem ex_zero : ∀ a, ex a 0 = a
  | 0 => rfl
  | _ + 1 => rfl

theorem mn_ex : ∀ a b, a = mn a b + ex a b
  | 0, _ => rfl
  | a + 1, 0 => (Nat.zero_add (a + 1)).symm
  | a + 1, b + 1 => by
    show a + 1 = mn a b + 1 + ex a b
    have h := mn_ex a b
    refine (congrArg (· + 1) h).trans ?_
    generalize mn a b = x; generalize ex a b = y; lib_nat

theorem mn_ex' : ∀ a b, b = mn a b + ex b a
  | 0, b => by show b = 0 + ex b 0; rw [ex_zero, Nat.zero_add]
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => by
    show b + 1 = mn a b + 1 + ex b a
    have h := mn_ex' a b
    refine (congrArg (· + 1) h).trans ?_
    generalize mn a b = x; generalize ex b a = y; lib_nat

theorem mn_or : ∀ a b, mn a b = a ∨ mn a b = b
  | 0, _ => Or.inl rfl
  | _ + 1, 0 => Or.inr rfl
  | a + 1, b + 1 => match mn_or a b with
    | Or.inl h => Or.inl (congrArg (· + 1) h)
    | Or.inr h => Or.inr (congrArg (· + 1) h)

theorem ex_add : ∀ z d, ex (z + d) z = d
  | 0, d => (ex_zero (0 + d)).trans (Nat.zero_add d)
  | z + 1, d => by rw [show z + 1 + d = z + d + 1 by lib_nat]; exact ex_add z d

theorem le_cancel {a b : Nat} : ∀ k, a + k ≤ b + k → a ≤ b
  | 0, h => h
  | k + 1, h => le_cancel k (Nat.le_of_succ_le_succ h)

variable {X : Type} (l : List X)

/-- **Distance from a ratio bound.** -/
theorem TV_ratio (w w' : X → Nat) (W r t c : Nat) (hr : 0 < r + t) (h1 : sum natS w l = W) (h2 : sum natS w' l = W)
    (h : ∀ b, r * w b ≤ (r + t) * w' b) (hc : t * W ≤ (r + t) * c) : TV l w w' c := by
  have e1 : W = sum natS (fun b => mn (w b) (w' b)) l + sum natS (fun b => ex (w b) (w' b)) l :=
    h1.symm.trans ((sum_ext natS _ _ (fun b => mn_ex (w b) (w' b)) l).trans (sum_add natS _ _ l))
  have e2 : W = sum natS (fun b => mn (w b) (w' b)) l + sum natS (fun b => ex (w' b) (w b)) l :=
    h2.symm.trans ((sum_ext natS _ _ (fun b => mn_ex' (w b) (w' b)) l).trans (sum_add natS _ _ l))
  have m : r * W ≤ (r + t) * sum natS (fun b => mn (w b) (w' b)) l := by
    rw [← h1]
    refine Nat.le_trans (Nat.le_of_eq (mul_sum natS r w l)) (Nat.le_trans (sum_le _ (fun b => (r + t) * mn (w b) (w' b)) (fun b => ?_) l)
      (Nat.le_of_eq (mul_sum natS (r + t) _ l).symm))
    cases mn_or (w b) (w' b) with
    | inl q => rw [q]; exact Nat.mul_le_mul (Nat.le_add_right r t) (Nat.le_refl _)
    | inr q => rw [q]; exact h b
  refine ⟨_, _, _, sum natS (fun b => ex (w b) (w' b)) l, fun b => mn_ex (w b) (w' b), fun b => mn_ex' (w b) (w' b), rfl, ?_, ?_⟩
  · refine LibInt.nadd_right_cancel (sum natS (fun b => mn (w b) (w' b)) l) ?_
    exact (Nat.add_comm _ _).trans (e2.symm.trans (e1.trans (Nat.add_comm _ _)))
  · refine Nat.le_of_mul_le_mul_left (Nat.le_trans ?_ hc) hr
    generalize sum natS (fun b => mn (w b) (w' b)) l = x at e1 m
    generalize sum natS (fun b => ex (w b) (w' b)) l = y at e1
    refine le_cancel (r * W) ?_
    refine Nat.le_trans (Nat.add_le_add (Nat.le_refl _) m) (Nat.le_of_eq ?_)
    rw [e1]; lib_nat

/-! ## A common normalisation -/

def fac : Nat → Nat
  | 0 => 1
  | n + 1 => fac n * (n + 1)

theorem fac_pos : ∀ n, 0 < fac n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (fac_pos n) (Nat.succ_le_succ (Nat.zero_le n))

/-- The cofactor of z in (z + d)!. -/
def cofd (z : Nat) : Nat → Nat
  | 0 => fac (z - 1)
  | d + 1 => cofd z d * (z + d + 1)

theorem cofd_mul (z : Nat) (hz : 0 < z) : ∀ d, cofd z d * z = fac (z + d)
  | 0 => match z, hz with
    | 0, h => absurd h (Nat.lt_irrefl 0)
    | _ + 1, _ => rfl
  | d + 1 => by
    show cofd z d * (z + d + 1) * z = fac (z + d) * (z + d + 1)
    rw [← cofd_mul z hz d]; generalize cofd z d = x; lib_nat

def cof (B z : Nat) : Nat := cofd z (ex B z)

theorem cof_mul (B z : Nat) (hz : 0 < z) (h : z ≤ B) : cof B z * z = fac B := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd]; show cofd z (ex (z + d) z) * z = fac (z + d)
  rw [ex_add z d]; exact cofd_mul z hz d

/-- The normalised weight. -/
def nrm (B : Nat) (w : X → Nat) (b : X) : Nat := w b * cof B (sum natS w l)

theorem nrm_total (B : Nat) (w : X → Nat) (h0 : 0 < sum natS w l) (hB : sum natS w l ≤ B) : sum natS (nrm l B w) l = fac B :=
  (sum_mul natS (cof B (sum natS w l)) w l).symm.trans ((show _ = cof B (sum natS w l) * sum natS w l from Nat.mul_comm _ _).trans (cof_mul B _ h0 hB))

/-- **Ratio bound after normalisation.** -/
theorem nrm_ratio (B a e : Nat) (w w' : X → Nat) (h0 : 0 < sum natS w l) (hB : sum natS w l ≤ B) (h0' : 0 < sum natS w' l) (hB' : sum natS w' l ≤ B)
    (h : ∀ b, a * w b ≤ (a + e) * w' b) (h' : ∀ b, a * w' b ≤ (a + e) * w b) (b : X) :
    a * a * nrm l B w b ≤ (a + e) * (a + e) * nrm l B w' b := by
  have z : a * sum natS w' l ≤ (a + e) * sum natS w l :=
    Nat.le_trans (Nat.le_of_eq (mul_sum natS a w' l)) (Nat.le_trans (sum_le _ _ h' l) (Nat.le_of_eq (mul_sum natS (a + e) w l).symm))
  have c : a * cof B (sum natS w l) ≤ (a + e) * cof B (sum natS w' l) := by
    refine Nat.le_of_mul_le_mul_right ?_ h0'
    have q := Nat.mul_le_mul (Nat.le_refl (cof B (sum natS w l))) z
    have k : cof B (sum natS w l) * sum natS w l = cof B (sum natS w' l) * sum natS w' l := (cof_mul B _ h0 hB).trans (cof_mul B _ h0' hB').symm
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans q (Nat.le_of_eq ?_))
    · generalize cof B (sum natS w l) = x; generalize sum natS w' l = y; lib_nat
    · refine Eq.trans ?_ ((congrArg ((a + e) * ·) k).trans ?_)
      · show _ = (a + e) * (cof B (sum natS w l) * sum natS w l)
        generalize cof B (sum natS w l) = x; generalize sum natS w l = y; lib_nat
      · show (a + e) * (cof B (sum natS w' l) * sum natS w' l) = _
        generalize cof B (sum natS w' l) = x; generalize sum natS w' l = y; lib_nat
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul (h b) c) (Nat.le_of_eq ?_))
  · show a * a * (w b * cof B (sum natS w l)) = _
    generalize cof B (sum natS w l) = x; generalize w b = y; lib_nat
  · show _ = (a + e) * (a + e) * (w' b * cof B (sum natS w' l))
    generalize cof B (sum natS w' l) = x; generalize w' b = y; lib_nat

/-- **Distance of two normalised weights, scaled by (a + e)^2.** -/
theorem nrm_tv (B a e : Nat) (ha : 0 < a) (w w' : X → Nat) (h0 : 0 < sum natS w l) (hB : sum natS w l ≤ B) (h0' : 0 < sum natS w' l)
    (hB' : sum natS w' l ≤ B) (h : ∀ b, a * w b ≤ (a + e) * w' b) (h' : ∀ b, a * w' b ≤ (a + e) * w b) :
    TV l (fun b => (a + e) * (a + e) * nrm l B w b) (fun b => (a + e) * (a + e) * nrm l B w' b) (e * (2 * a + e) * fac B) := by
  have s : a * a + e * (2 * a + e) = (a + e) * (a + e) := by lib_nat
  have tot : ∀ v : X → Nat, 0 < sum natS v l → sum natS v l ≤ B →
      sum natS (fun b => (a + e) * (a + e) * nrm l B v b) l = (a + e) * (a + e) * fac B := fun v p q =>
    (mul_sum natS ((a + e) * (a + e)) (nrm l B v) l).symm.trans (congrArg (((a + e) * (a + e)) * ·) (nrm_total l B v p q))
  refine TV_ratio l _ _ ((a + e) * (a + e) * fac B) (a * a) (e * (2 * a + e)) _ ?_ (tot w h0 hB) (tot w' h0' hB') (fun b => ?_) ?_
  · exact Nat.le_trans (Nat.mul_le_mul ha ha) (Nat.le_add_right _ _)
  · rw [s]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl ((a + e) * (a + e)))
      (nrm_ratio l B a e w w' h0 hB h0' hB' h h' b)) (Nat.le_refl _))
    generalize nrm l B w b = x; lib_nat
  · rw [s]; refine Nat.le_of_eq ?_
    generalize fac B = x; lib_nat

/-- **Spot check: weights (2, 1) and (1, 2) with B = 3 have normalised weights (4, 2) and (2, 4), of total 3! = 6.** -/
theorem ratio_check : nrm [true, false] 3 (fun b => cond b 2 1) true = 4 ∧ nrm [true, false] 3 (fun b => cond b 1 2) true = 2 ∧ fac 3 = 6 ∧
    nrm [true, false] 4 (fun b => cond b 1 1) true = 12 := by decide

end LibDobRatio

#print axioms LibDobRatio.mn_zero
#print axioms LibDobRatio.ex_zero
#print axioms LibDobRatio.mn_ex
#print axioms LibDobRatio.mn_ex'
#print axioms LibDobRatio.mn_or
#print axioms LibDobRatio.ex_add
#print axioms LibDobRatio.le_cancel
#print axioms LibDobRatio.TV_ratio
#print axioms LibDobRatio.fac_pos
#print axioms LibDobRatio.cofd_mul
#print axioms LibDobRatio.cof_mul
#print axioms LibDobRatio.nrm_total
#print axioms LibDobRatio.nrm_ratio
#print axioms LibDobRatio.nrm_tv
#print axioms LibDobRatio.ratio_check
