/-
  lang/CLift — T51 / G4 (b1) at all n, (pp2) step (h4): **Hensel lifting of the conic count**: for p = j + 2 prime,
  p ∤ 11, p | M = m + 1 and M' + 1 = pM,
    c_rg     C(k) as a double sum over [0, k + 1)²
    fibre    Σ_{s,t < p} [pM | nf(a + Ms, b + Mt)] = p · [M | nf(a, b)]   (FibreZero / FibreTerm / FibreCount / NonDeg11)
    c_lift   C(M') = p · C(m)
  (sums split by RangeSplit.sum_mul and reordered by YMChain.sumK_swap).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.CMult
import lang.FibreZero
import lang.FibreTerm
import lang.FibreCount
import lang.NonDeg11

namespace CLift

open FTAChain DetChain YMChain FiniteRecChain ZMod CMInert RangeSplit

local notation "Z" => LibInt.intR

theorem sum_zero {A : Type} : ∀ l : List A, sumK Z (fun _ => (0 : Int)) l = 0
  | [] => rfl
  | _ :: as => by
    show (0 : Int) + sumK Z (fun _ => (0 : Int)) as = 0
    rw [sum_zero as]
    rfl

theorem mul_sum {A : Type} (c : Int) (f : A → Int) : ∀ l, sumK Z (fun a => c * f a) l = c * sumK Z f l
  | [] => by
    show (0 : Int) = c * 0
    lib_int
  | x :: xs => by
    show c * f x + sumK Z (fun a => c * f a) xs = c * (f x + sumK Z f xs)
    rw [mul_sum c f xs]
    lib_int

theorem c_rg (k : Nat) : CMult.C k
    = sumK Z (fun a => sumK Z (fun b => CMult.ind k (CMult.nf a b)) (rg (k + 1))) (rg (k + 1)) := by
  unfold CMult.C
  rw [ConvMult.sumK_pairs]
  refine Eq.trans ?_ (RangeSplit.allZ_rg k (fun a => sumK Z (fun b => CMult.ind k (CMult.nf a b)) (rg (k + 1)))
    (k + 1) (Nat.le_refl _))
  exact sumK_ext Z _ _ (fun (z : Zp k) => RangeSplit.allZ_rg k (fun b => CMult.ind k (CMult.nf z.val b)) (k + 1) (Nat.le_refl _)) _

theorem fibre (j m M' a b : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h11 : ¬ Dv (j + 1 + 1) 11)
    (hdiv : Dv (j + 1 + 1) (m + 1)) (hM : M' + 1 = (j + 1 + 1) * (m + 1)) :
    sumK Z (fun s => sumK Z (fun t => CMult.ind M' (CMult.nf (a + (m + 1) * s) (b + (m + 1) * t))) (rg (j + 1 + 1)))
      (rg (j + 1 + 1)) = Int.ofNat (j + 1 + 1) * CMult.ind m (CMult.nf a b) := by
  by_cases h0 : md m (CMult.nf a b) = 0
  · obtain ⟨T, hT0⟩ := md_zero_dv m _ h0
    have hT : a * a + a * b + 3 * (b * b) + 1 = (m + 1) * T := hT0.trans (nmul_comm T (m + 1))
    have hpt : ∀ s t, CMult.ind M' (CMult.nf (a + (m + 1) * s) (b + (m + 1) * t))
        = FibreCount.ind (j + 1) (T + (s * (2 * a + b) + t * (a + 6 * b))) := by
      intro s t
      have hi := FibreTerm.term_iff j m M' a b s t T hM hdiv hT
      unfold CMult.ind FibreCount.ind
      by_cases hc : md (j + 1) (T + (s * (2 * a + b) + t * (a + 6 * b))) = 0
      · rw [ite_pos' _ _ (show md M' (CMult.nf (a + (m + 1) * s) (b + (m + 1) * t)) = 0 from hi.2 hc), ite_pos' _ _ hc]
      · rw [ite_neg' _ _ (fun (e : md M' (CMult.nf (a + (m + 1) * s) (b + (m + 1) * t)) = 0) => hc (hi.1 e)), ite_neg' _ _ hc]
    rw [sumK_ext Z _ _ (fun s => sumK_ext Z _ _ (fun t => hpt s t) _) _]
    have hnz : ¬ (md (j + 1) (2 * a + b) = 0 ∧ md (j + 1) (a + 6 * b) = 0) := fun ⟨hu, hv⟩ =>
      NonDeg11.nondeg j a b hpr h11 (dv_trans _ (m + 1) _ hdiv ⟨T, hT.trans (nmul_comm (m + 1) T)⟩)
        (md_zero_dv (j + 1) _ hu) (md_zero_dv (j + 1) _ hv)
    rw [FibreCount.fibre_count j T (2 * a + b) (a + 6 * b) hpr hnz]
    unfold CMult.ind
    rw [ite_pos' _ _ h0]
    lib_int
  · have hM' : M' + 1 = (m + 1) * (j + 1 + 1) := hM.trans (nmul_comm _ _)
    have hz : ∀ s t, CMult.ind M' (CMult.nf (a + (m + 1) * s) (b + (m + 1) * t)) = 0 := by
      intro s t
      unfold CMult.ind
      exact ite_neg' _ _ (FibreZero.fibre_zero m M' (j + 1 + 1) a b s t hM' h0)
    rw [sumK_ext Z _ _ (fun s => (sumK_ext Z _ _ (fun t => hz s t) _).trans (sum_zero _)) _, sum_zero]
    unfold CMult.ind
    rw [ite_neg' _ _ h0]
    lib_int

theorem c_lift (j m M' : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h11 : ¬ Dv (j + 1 + 1) 11)
    (hdiv : Dv (j + 1 + 1) (m + 1)) (hM : M' + 1 = (j + 1 + 1) * (m + 1)) :
    CMult.C M' = Int.ofNat (j + 1 + 1) * CMult.C m := by
  rw [c_rg M', c_rg m]
  have hM2 : M' + 1 = (m + 1) * (j + 1 + 1) := hM.trans (nmul_comm _ _)
  rw [hM2]
  -- split the inner sums, then the outer sum
  rw [sumK_ext Z _ _ (fun a => RangeSplit.sum_mul (fun b => CMult.ind M' (CMult.nf a b)) (m + 1) (j + 1 + 1)) _]
  rw [RangeSplit.sum_mul _ (m + 1) (j + 1 + 1)]
  -- Σ_s Σ_a Σ_t Σ_b  →  Σ_a Σ_s Σ_t Σ_b
  rw [sumK_swap Z _ (rg (m + 1)) (rg (j + 1 + 1))]
  -- inside: Σ_s Σ_t Σ_b → Σ_b Σ_s Σ_t
  have inner : ∀ a : Nat,
      sumK Z (fun s => sumK Z (fun t => sumK Z (fun b => CMult.ind M' (CMult.nf (a + (m + 1) * s) (b + (m + 1) * t)))
        (rg (m + 1))) (rg (j + 1 + 1))) (rg (j + 1 + 1))
      = sumK Z (fun b => Int.ofNat (j + 1 + 1) * CMult.ind m (CMult.nf a b)) (rg (m + 1)) := by
    intro a
    rw [sumK_ext Z _ _ (fun s => sumK_swap Z (fun t b => CMult.ind M' (CMult.nf (a + (m + 1) * s) (b + (m + 1) * t)))
      (rg (m + 1)) (rg (j + 1 + 1))) _]
    rw [sumK_swap Z _ (rg (m + 1)) (rg (j + 1 + 1))]
    exact sumK_ext Z _ _ (fun b => fibre j m M' a b hpr h11 hdiv hM) _
  rw [sumK_ext Z _ _ inner _]
  exact (sumK_ext Z _ _ (fun a => mul_sum _ _ _) _).trans (mul_sum _ _ _)

end CLift

#print axioms CLift.sum_zero
#print axioms CLift.mul_sum
#print axioms CLift.c_rg
#print axioms CLift.fibre
#print axioms CLift.c_lift
