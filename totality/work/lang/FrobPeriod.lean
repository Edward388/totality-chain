/-
  lang/FrobPeriod — the Frobenius period of θ in 𝔽_ℓ[y]/(h̄) is the degree (LGL P2d-0, T4, Tr23d-2a).
  For a prime ℓ = j + 2 and h̄ = h0 :: hs ++ [1] irreducible over ℤ/ℓ of degree d = |hs| + 1:
      θ^(ℓ^d) = θ   in 𝔽_ℓ[y]/(h̄).                                                                 (fi_period)
  θ^(ℓ^d) is a root of h̄ (UnramGal.root_fi). If it differed from θ, θ^ℓ, …, θ^(ℓ^(d−1)) (decided by the zero test
  of the field), these d + 1 roots would be distinct (FrobOrbit.orbit_q), against LibPoly.roots_lt. So it is one
  of them, θ^(ℓ^i); i ≥ 1 would give θ^(ℓ^(d−i)) = θ (Frobenius injective), against orbit_q again.
    add_comm', lt_or_eq', dec_eq, find_fi, gen_mem_r, dist_gen, allZ_last, fi_period
  Lean 4 core plus lang/UnramGal; proofs by hand (lib_ring), no axioms.
-/
import lang.UnramGal

namespace FrobPeriod

open DetChain
open LibPoly (ev AllZ Dist)
open Found.Mot60 (mk polRing)
open ResEuclid (FieldT)
open AdjRootZ (iota theta)
open PolQuotZ (qRing)
open FrobHom (fi)
open UnramGal (gen gen_len succ_add' zero_add' le_ex)

theorem add_comm' (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zero_add' a).symm
  | b + 1 => (congrArg Nat.succ (add_comm' a b)).trans (succ_add' b a).symm

theorem lt_or_eq' {i n : Nat} (h : i < n + 1) : i < n ∨ i = n := by
  obtain ⟨s, hs⟩ := le_ex (Nat.le_of_succ_le_succ h)
  cases s with
  | zero => exact Or.inr hs.symm
  | succ s =>
    refine Or.inl ?_
    rw [hs]
    exact Nat.succ_le_succ (Nat.le_add_right i s)

section
variable {U : Type} (L : CRing U)

/-- equality is decided by the zero test of a field. -/
theorem dec_eq (FL : FieldT L) (h10 : L.one = L.zero → False) (x y : U) : x = y ∨ (x = y → False) := by
  cases hz : FL.Z.isZ (L.add x (L.neg y)) with
  | true =>
    refine Or.inl ?_
    have e := FL.Z.sound _ hz
    have e2 : x = L.add (L.add x (L.neg y)) y := by lib_ring
    rw [e2, e]
    lib_ring
  | false =>
    refine Or.inr (fun exy => h10 ?_)
    have e := FL.inv_mul _ hz
    rw [exy] at e
    have hy : L.add y (L.neg y) = L.zero := by lib_ring
    rw [hy] at e
    exact e.symm.trans (by lib_ring)

/-- x is one of f 0, …, f (n − 1), or none of them. -/
theorem find_fi (FL : FieldT L) (h10 : L.one = L.zero → False) (f : Nat → U) (x : U) : ∀ n : Nat,
    (Exists fun i => i < n ∧ x = f i) ∨ (∀ i, i < n → x = f i → False)
  | 0 => Or.inr (fun i hi _ => (Nat.not_lt_zero i hi).elim)
  | n + 1 =>
    match find_fi FL h10 f x n with
    | Or.inl ⟨i, hi, e⟩ => Or.inl (Exists.intro i (And.intro (Nat.le_succ_of_le hi) e))
    | Or.inr hn =>
      match dec_eq L FL h10 x (f n) with
      | Or.inl e => Or.inl (Exists.intro n (And.intro (Nat.lt_succ_self n) e))
      | Or.inr hne => Or.inr (fun i hi e => by
          cases lt_or_eq' hi with
          | inl hlt => exact hn i hlt e
          | inr heq =>
            rw [heq] at e
            exact hne e)

end

theorem gen_mem_r {α : Type} (f : Nat → α) (x : α) : ∀ n k, x ∈ gen f k n →
    Exists fun i => k ≤ i ∧ i < k + n ∧ x = f i
  | 0, _, hm => (IrrProd.nil_false x hm).elim
  | n + 1, k, hm => by
    have hm' : List.Mem x (f k :: gen f (k + 1) n) := hm
    cases hm' with
    | head => exact Exists.intro k (And.intro (Nat.le_refl k) (And.intro (Nat.lt_succ_of_le (Nat.le_add_right k n)) rfl))
    | tail _ h2 =>
      obtain ⟨i, hki, hin, e⟩ := gen_mem_r f x n (k + 1) h2
      have e1 : k + 1 + n = k + (n + 1) :=
        (UnramGal.add_assoc' k 1 n).trans (congrArg (fun t => k + t) (FrobOrbit.one_add n))
      refine Exists.intro i (And.intro (Nat.le_of_succ_le hki) (And.intro ?_ e))
      rw [← e1]
      exact hin

theorem dist_gen {U : Type} (f : Nat → U) (M : Nat) (hf : ∀ a b, a < b → b < M → f b = f a → False) :
    ∀ n k, k + n ≤ M → Dist (gen f k n)
  | 0, _, _ => trivial
  | n + 1, k, hM => by
    have e1 : k + 1 + n = k + (n + 1) :=
      (UnramGal.add_assoc' k 1 n).trans (congrArg (fun t => k + t) (FrobOrbit.one_add n))
    refine And.intro (fun y hy => ?_) (dist_gen f M hf n (k + 1) (by rw [e1]; exact hM))
    obtain ⟨i, hki, hin, e⟩ := gen_mem_r f y n (k + 1) hy
    rw [e]
    rw [e1] at hin
    exact hf k i hki (Nat.lt_of_lt_of_le hin hM)

theorem allZ_last {U : Type} (L : CRing U) (c : U) : ∀ l : List U, AllZ L (l ++ [c]) → c = L.zero
  | [], h => h.1
  | _ :: l, h => allZ_last L c l h.2

/-- **θ^(ℓ^d) = θ** in 𝔽_ℓ[y]/(h0 :: hs ++ [1]), d = |hs| + 1. -/
theorem fi_period (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h0 : ZMod.Zp (j + 1)) (hs : List (ZMod.Zp (j + 1)))
    (hirr : LibIrrDomain.Irr (polRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1))) (mk (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) ((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]))) :
    fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (hs.length + 1) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) = (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) := by
  have FQ := QuotField.quotField (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (h0 :: hs)
    (SepIrr.irr_res (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (h0 :: hs) hirr)
  have h10 : (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).one = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).zero → False := OracleLift.k0_nontriv (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (GaussDesc.red_pnz j) h0 hs
  have hL : NoZD (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) := OracleLift.field_nozd _ FQ
  have hp := FrobHom.char_of (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))
  have horb : ∀ a b, a < b → b < hs.length + 1 → fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j b (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) = fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j a (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) → False := fun a b hab hb e => by
    obtain ⟨s, hsb⟩ := @le_ex (a + 1) b hab
    have hd : s + 1 + a ≤ hs.length := by
      rw [← UnramGal.swap1 a s, ← hsb]
      exact Nat.le_of_lt_succ hb
    rw [hsb, UnramGal.swap1 a s] at e
    exact FrobOrbit.orbit_q j hpr h0 hs hirr a s hd e.symm
  cases find_fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) FQ h10 (fun k => fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))) (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (hs.length + 1) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))) (hs.length + 1) with
  | inr hne =>
    exfalso
    have hdist : Dist (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (hs.length + 1) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) :: gen (fun k => fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))) 0 (hs.length + 1)) := by
      refine And.intro (fun y hy => ?_) (dist_gen _ (hs.length + 1) horb (hs.length + 1) 0 (by rw [zero_add']; exact Nat.le_refl _))
      obtain ⟨i, _, hin, e⟩ := gen_mem_r _ y _ _ hy
      rw [zero_add'] at hin
      rw [e]
      exact fun e2 => hne i hin e2.symm
    have hroot : ∀ y, y ∈ fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (hs.length + 1) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) :: gen (fun k => fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))) 0 (hs.length + 1) →
        ev (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) (((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).f) y = (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).zero := by
      intro y hy
      have hy' : List.Mem y (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (hs.length + 1) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) :: gen (fun k => fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))) 0 (hs.length + 1)) := hy
      cases hy' with
      | head => exact UnramGal.root_fi j (h0 :: hs) hpr (hs.length + 1)
      | tail _ h2 =>
        obtain ⟨i, _, _, e⟩ := gen_mem_r _ y _ _ h2
        rw [e]
        exact UnramGal.root_fi j (h0 :: hs) hpr i
    have hnz : AllZ (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) (((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).f) → False := fun hz => by
      rw [SimpleSplit.map_app'] at hz
      exact h10 (((iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).one).symm.trans (allZ_last (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) _ _ hz))
    have hlt := LibPoly.roots_lt (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) hL _ _ hnz hdist hroot
    have e1 : (((h0 :: hs) ++ [(ZMod.ring (j + 1)).one]).map (iota (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)).f).length = hs.length + 1 + 1 := (FixFp.len_map _ _).trans (SepIrr.len_app1 _ _)
    have e2 : (fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (hs.length + 1) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) :: gen (fun k => fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j k (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs))) 0 (hs.length + 1)).length = hs.length + 1 + 1 :=
      congrArg Nat.succ (gen_len _ _ _)
    rw [e1, e2] at hlt
    exact Nat.lt_irrefl _ hlt
  | inl hex =>
    obtain ⟨i, hi, e⟩ := hex
    cases i with
    | zero => exact e
    | succ i' =>
      exfalso
      obtain ⟨s, hsl⟩ := le_ex (Nat.le_of_lt_succ hi)
      have e3 : hs.length + 1 = s + 1 + (i' + 1) := by
        rw [hsl]
        exact (congrArg Nat.succ (add_comm' (i' + 1) s)).trans (succ_add' s (i' + 1)).symm
      rw [e3, FrobHom.fi_comp (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (s + 1) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) (i' + 1)] at e
      have hfix : fi (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j (s + 1) (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) = (theta (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) := FrobHom.fi_inj (qRing (ZMod.ring (j + 1)) (ZpField.zTest (j + 1)) (h0 :: hs)) j hpr hp hL _ _ (i' + 1) e
      have hd : s + 1 + 0 ≤ hs.length := by
        rw [hsl, add_comm' (i' + 1) s]
        exact Nat.succ_le_succ (Nat.le_add_right s i')
      exact FrobOrbit.orbit_q j hpr h0 hs hirr 0 s hd hfix.symm

end FrobPeriod

#print axioms FrobPeriod.add_comm'
#print axioms FrobPeriod.lt_or_eq'
#print axioms FrobPeriod.dec_eq
#print axioms FrobPeriod.find_fi
#print axioms FrobPeriod.gen_mem_r
#print axioms FrobPeriod.dist_gen
#print axioms FrobPeriod.allZ_last
#print axioms FrobPeriod.fi_period
