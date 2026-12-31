/-
  lib/MobiusMul.lean — T46 shared library, cycle 313 (G3-3): multiplicativity of the Möbius function.

    mu_mul      cop m n, m, n > 0 ⇒ μ(mn) = μ(m) μ(n)
  Proof: fuel induction on mn. If m, n ≥ 2 then 0 = Σ_{d∣mn} μ = Σ_{a∣m} Σ_{b∣n} μ(ab) (CopDivSum), and the terms with (a, b) ≠ (m, n) are μ(a)μ(b) by induction;
  since Σ Σ μ(a)μ(b) = (Σ μ)(Σ μ) = 0, the remaining difference μ(mn) − μ(m)μ(n) is 0.
  Lean 4 core only, no axioms.
-/
import lib.CopDivSum
import lib.MobiusPow

namespace LibMobiusMul
open DetChain LibRing LibSum LibSemi LibMod LibFastGcd LibCRTList LibCopDiv LibCopDivSum LibDivs LibMobius LibLegSum

variable {R : Type} (K : CRing R)

theorem mulS' {A : Type} (c : R) (f : A → R) (l : List A) :
    K.mul c (sum (toSemi K) f l) = sum (toSemi K) (fun a => K.mul c (f a)) l := mul_sum (toSemi K) c f l

theorem sum_addK' {A : Type} (f g : A → R) (l : List A) :
    sum (toSemi K) (fun a => K.add (f a) (g a)) l = K.add (sum (toSemi K) f l) (sum (toSemi K) g l) := sum_add (toSemi K) f g l

theorem lt_prod {a b m n : Nat} (ha : 0 < a) (hb : 0 < b) (ham : a ≤ m) (hbn : b ≤ n) (hne : ¬ (a = m ∧ b = n)) :
    a * b < m * n := by
  cases Nat.eq_or_lt_of_le ham with
  | inr l => exact Nat.mul_lt_mul_of_lt_of_le l hbn (Nat.lt_of_lt_of_le hb hbn)
  | inl e =>
    cases Nat.eq_or_lt_of_le hbn with
    | inl e2 => exact absurd ⟨e, e2⟩ hne
    | inr l2 => rw [e]; exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl m) l2 (Nat.lt_of_lt_of_le ha ham)

theorem one_lt {m : Nat} (hm : 0 < m) (h1 : m ≠ 1) : 2 ≤ m := by
  cases m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ k => cases k with
    | zero => exact absurd rfl h1
    | succ j => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))

/-- **μ(mn) = μ(m)μ(n)** (coprime). -/
theorem mu_mul : ∀ (N m n : Nat), m * n < N → 0 < m → 0 < n → cop m n → mu K (m * n) = K.mul (mu K m) (mu K n)
  | 0, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, m, n, hN, hm, hn, hc => by
    cases Nat.decEq m 1 with
    | isTrue e => rw [e, show 1 * n = n by lib_nat, mu_one]; lib_ring
    | isFalse e1 =>
    cases Nat.decEq n 1 with
    | isTrue e => rw [e, show m * 1 = m by lib_nat, mu_one]; lib_ring
    | isFalse e2 =>
    have hm2 := one_lt hm e1
    have hn2 := one_lt hn e2
    have hmn2 : 2 ≤ m * n := Nat.le_trans hm2 (by
      obtain ⟨t, ht⟩ := LibNatSub.le_ex hn; rw [ht, show m * (1 + t) = m + m * t by lib_nat]; exact Nat.le_add_right _ _)
    -- D(a,b) = μ(ab) − μ(a)μ(b)
    let D : Nat → Nat → R := fun a b => K.add (mu K (a * b)) (K.neg (K.mul (mu K a) (mu K b)))
    have hS := mu_sum K (m * n) hmn2
    rw [divsum_mul K (fun d => mu K d) hm hn hc] at hS
    have hT : sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (mu K a) (mu K b)) (divs n)) (divs m) = K.zero := by
      rw [sum_ext (toSemi K) _ (fun a => K.mul (mu K a) (sum (toSemi K) (fun b => mu K b) (divs n)))
        (fun a => (mulS' K (mu K a) (fun b => mu K b) (divs n)).symm), mu_sum K n hn2]
      rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun a => by show K.mul _ K.zero = K.zero; lib_ring)]
      exact sum_zero (toSemi K) _
    -- D can be nonzero only at (m, n)
    have hD : ∀ a b, a ∈ divs m → b ∈ divs n → ¬ (a = m ∧ b = n) → D a b = K.zero := by
      intro a b ha hb hne
      have had := mem_divs ha
      have hbd := mem_divs hb
      have hlt := lt_prod had.1 hbd.1 (LibOrd.le_of_dvd' hm had.2) (LibOrd.le_of_dvd' hn hbd.2) hne
      have := mu_mul N a b (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hN)) had.1 hbd.1 (cop_sub hc had.2 hbd.2)
      show K.add (mu K (a * b)) (K.neg (K.mul (mu K a) (mu K b))) = K.zero
      rw [this]; lib_ring
    have hsum : sum (toSemi K) (fun a => sum (toSemi K) (fun b => D a b) (divs n)) (divs m) = D m n := by
      rw [sum_ext_mem (toSemi K) _ (fun a => K.mul (indK (toSemi K) (decide (a = m))) (D m n)) _ (fun a ha => by
        rw [sum_ext_mem (toSemi K) _ (fun b => K.mul (indK (toSemi K) (decide (b = n))) (D a b)) _ (fun b hb => by
          by_cases eb : b = n
          · rw [decide_eq_true eb, eb]; show _ = K.mul K.one _; lib_ring
          · rw [decide_eq_false eb, hD a b ha hb (fun h => eb h.2)]; show _ = K.mul K.zero _; lib_ring)]
        refine Eq.trans (pickK (toSemi K) (divs n) n (LibCharOrth.onehot_of_dist K n (divs n) (LibDivsDist.divs_dist n)
          (divs_of hn hn ⟨1, by lib_nat⟩)) (fun b => D a b)) ?_
        by_cases ea : a = m
        · rw [decide_eq_true ea, ea]; show _ = K.mul K.one _; lib_ring
        · rw [decide_eq_false ea, hD a n ha (divs_of hn hn ⟨1, by lib_nat⟩) (fun h => ea h.1)]; show _ = K.mul K.zero _; lib_ring)]
      exact pickK (toSemi K) (divs m) m (LibCharOrth.onehot_of_dist K m (divs m) (LibDivsDist.divs_dist m)
        (divs_of hm hm ⟨1, by lib_nat⟩)) (fun _ => D m n)
    have hdiff : sum (toSemi K) (fun a => sum (toSemi K) (fun b => D a b) (divs n)) (divs m)
        = K.add (sum (toSemi K) (fun a => sum (toSemi K) (fun b => mu K (a * b)) (divs n)) (divs m))
            (K.neg (sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.mul (mu K a) (mu K b)) (divs n)) (divs m))) := by
      rw [← sum_neg K, ← sum_addK' K]
      apply sum_ext (toSemi K); intro a
      rw [← sum_neg K, ← sum_addK' K]
    rw [hsum, hS, hT] at hdiff
    have : mu K (m * n) = K.add (K.add (mu K (m * n)) (K.neg (K.mul (mu K m) (mu K n)))) (K.mul (mu K m) (mu K n)) := by lib_ring
    rw [this]
    show K.add (D m n) _ = _
    rw [hdiff]; lib_ring

end LibMobiusMul

#print axioms LibMobiusMul.mu_mul

#print axioms LibMobiusMul.mulS'
#print axioms LibMobiusMul.sum_addK'
#print axioms LibMobiusMul.lt_prod
#print axioms LibMobiusMul.one_lt
