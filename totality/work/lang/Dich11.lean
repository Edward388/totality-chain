/-
  lang/Dich11 — T51 / G4 (b1) at all n: **the split/inert dichotomy for ℤ[θ], θ = (1 + √−11)/2**.
    split_norm   q = 2r + 3 prime, q ≡ 1, 3, 4, 5, 9 (mod 11)  ⇒  q = x² + xy + 3y² = N(x + yθ)
    dichotomy    q ≢ 0 (mod 11)  ⇒  q ≡ 1, 3, 4, 5, 9 (split) or q ≡ 2, 6, 7, 8, 10 (inert) (mod 11)
    split_pi     split q ⇒ ∃ π primary (Prim11.normalize11) with N π = q
    split_or_inert  every prime q = P + 2 with 11 ∤ q: π primary of norm q, or q ≡ 2, 6, 7, 8, 10 (mod 11) in the
                    form taken by RSplit11.r_inert_even / r_inert_odd
  Chain: Sq11.neg11_sq (c² = −11 in 𝔽_q, quadratic reciprocity) → C² + 11 = qt → Dich11Cong.z_root (Z² − Z + 3 ≡ 0)
  → Dich11Grid.grid_val (Thue grid, 4N = A² + 11B² = 4jq, j ≤ 4) → Dich11Cases.dich_cases (q = N(x + yθ)).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Sq11
import lang.Dich11Cong
import lang.Dich11Grid
import lang.Dich11Cases
import lang.Prim11

namespace Dich11

open FTAChain ZMod YMChain QRChain

/-- Nat.beq a a = true. -/
theorem beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

/-- an equation a = b with Nat.beq a b = false is impossible (for numeral equations). -/
theorem ne_lit {a b : Nat} (h : a = b) (hb : Nat.beq a b = false) : False := by
  cases h
  exact Bool.noConfusion (hb.symm.trans (beq_self a))

theorem c_sq (r : Nat) (c : Zp (2 * r + 1 + 1))
    (hc : (ring (2 * r + 1 + 1)).mul c c = (ring (2 * r + 1 + 1)).neg (mk (2 * r + 1 + 1) 11)) :
    ∃ C t : Nat, C * C + 11 = (2 * (r + 1) + 1) * t := by
  obtain ⟨C, hC⟩ : ∃ C, c = mk (2 * r + 1 + 1) C := ⟨c.val, (mk_val _ c).symm⟩
  have e1 : (ring (2 * r + 1 + 1)).add ((ring (2 * r + 1 + 1)).mul c c) (mk (2 * r + 1 + 1) 11)
      = (ring (2 * r + 1 + 1)).zero := by
    rw [hc, (ring (2 * r + 1 + 1)).add_comm, (ring (2 * r + 1 + 1)).add_neg]
  rw [hC, TwoPower.mk_mul, PrimeOneModQ.mk_add] at e1
  have hv := congrArg Subtype.val e1
  rw [Sq11.mk_v, Sq11.zero_v] at hv
  obtain ⟨t, ht⟩ := md_zero_dv (2 * r + 1 + 1) (C * C + 11) hv
  exact ⟨C, t, ht.trans (by lib_nat)⟩

theorem odd_q (r : Nat) : par (2 * r + 1 + 1 + 1) = true := by
  show (!(!(!par (2 * r)))) = true
  rw [par_mul]
  all_goals rfl

theorem split_norm (r : Nat) (hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1)
    (h : Sq11.Res (2 * r + 1 + 1 + 1)) : Dich11Cases.Rep (2 * r + 1 + 1 + 1) := by
  obtain ⟨c, hc⟩ := Sq11.neg11_sq r hq h
  obtain ⟨C, t, ht⟩ := c_sq r c hc
  have hInt : Int.ofNat C * Int.ofNat C + 11 = (2 * Int.ofNat (r + 1) + 1) * Int.ofNat t := congrArg Int.ofNat ht
  obtain ⟨Q, hQ⟩ := Dich11Cong.z_root (Int.ofNat C) (Int.ofNat (r + 1)) (Int.ofNat t) hInt
  have hz : Int.ofNat ((r + 1 + 1) * (C + 1)) * Int.ofNat ((r + 1 + 1) * (C + 1)) - Int.ofNat ((r + 1 + 1) * (C + 1)) + 3
      = Int.ofNat (2 * r + 1 + 1 + 1) * Q := by
    have e : Int.ofNat (2 * r + 1 + 1 + 1) = 2 * Int.ofNat (r + 1) + 1 := congrArg Int.ofNat (show 2 * r + 1 + 1 + 1 = 2 * (r + 1) + 1 by lib_nat)
    rw [e]
    exact hQ
  obtain ⟨A, B, hAB⟩ := Dich11Grid.grid_val (2 * r + 1) hq ((r + 1 + 1) * (C + 1)) Q hz
  exact Dich11Cases.dich_cases A B (2 * r + 1 + 1 + 1) (odd_q r) hAB

/-- The inert residues mod 11. -/
def Inert (q : Nat) : Prop := md 10 q = 2 ∨ md 10 q = 6 ∨ md 10 q = 7 ∨ md 10 q = 8 ∨ md 10 q = 10

theorem res_cases : ∀ x : Nat, x < 10 + 1 → x ≠ 0 →
    (x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 9) ∨ (x = 2 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 10)
  | 0, _, h => absurd rfl h
  | 1, _, _ => Or.inl (Or.inl rfl)
  | 2, _, _ => Or.inr (Or.inl rfl)
  | 3, _, _ => Or.inl (Or.inr (Or.inl rfl))
  | 4, _, _ => Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  | 5, _, _ => Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 6, _, _ => Or.inr (Or.inr (Or.inl rfl))
  | 7, _, _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 8, _, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 9, _, _ => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | 10, _, _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | x + 11, hx, _ => absurd hx (Nat.not_lt_of_le (Nat.le_add_left 11 x))

theorem dichotomy (q : Nat) (h11 : md 10 q ≠ 0) : Sq11.Res q ∨ Inert q :=
  res_cases (md 10 q) (md_lt 10 q) h11

theorem not11 (q : Nat) (h : Sq11.Res q) (k : Int) : Int.ofNat q ≠ 11 * k := by
  intro e
  have h0 := dv_md_zero 10 q (Dich11Grid.dv_of_int q 10 k e)
  rcases h with e' | e' | e' | e' | e' <;> rw [h0] at e' <;> exact Nat.noConfusion e'

theorem split_pi (r : Nat) (hq : ∀ d, Dv d (2 * r + 1 + 1 + 1) → d = 1 ∨ d = 2 * r + 1 + 1 + 1)
    (h : Sq11.Res (2 * r + 1 + 1 + 1)) :
    ∃ π : Int × Int, Euc11.nrm π = 2 * r + 1 + 1 + 1 ∧ Prim11.Prim11 π := by
  obtain ⟨x, y, hxy⟩ := split_norm r hq h
  have hα : Euc11.en (x, y) = Int.ofNat (2 * r + 1 + 1 + 1) := hxy
  obtain ⟨u, hu, pu⟩ := Prim11.normalize11 (x, y) (fun k e => not11 _ h k (hα.symm.trans e))
  refine ⟨(Ring11.ring11 LibInt.intR).mul u (x, y), ?_, pu⟩
  show Int.natAbs (Euc11.en ((Ring11.ring11 LibInt.intR).mul u (x, y))) = _
  rw [Euc11.en_mul, hu, hα]
  exact congrArg Int.natAbs (show (1 : Int) * Int.ofNat (2 * r + 1 + 1 + 1) = Int.ofNat (2 * r + 1 + 1 + 1) by lib_int)

theorem cast_res (q t c : Nat) (ht : q = c + t * (10 + 1)) : Int.ofNat q = 11 * Int.ofNat t + Int.ofNat c := by
  rw [ht]
  show Int.ofNat c + Int.ofNat t * 11 = _
  lib_int

theorem inert_hc (q : Nat) (h : Inert q) :
    ∃ K, Int.ofNat q = 11 * K + 2 ∨ Int.ofNat q = 11 * K + 6 ∨ Int.ofNat q = 11 * K + 7
      ∨ Int.ofNat q = 11 * K + 8 ∨ Int.ofNat q = 11 * K + 10 := by
  obtain ⟨t, ht⟩ := md_spec 10 q
  refine ⟨Int.ofNat t, ?_⟩
  rcases h with e | e | e | e | e <;> rw [e] at ht
  · exact Or.inl (cast_res q t 2 ht)
  · exact Or.inr (Or.inl (cast_res q t 6 ht))
  · exact Or.inr (Or.inr (Or.inl (cast_res q t 7 ht)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (cast_res q t 8 ht))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (cast_res q t 10 ht))))

theorem res_pi (P : Nat) (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (hres : Sq11.Res (P + 1 + 1)) :
    ∃ π : Int × Int, Euc11.nrm π = P + 1 + 1 ∧ Prim11.Prim11 π := by
  cases hp : par P with
  | false =>
    exfalso
    obtain ⟨r, hr⟩ := (par_split P).1 hp
    rcases hpr 2 ⟨r + 1, by rw [hr]; lib_nat⟩ with e | e
    · exact Nat.noConfusion (Nat.succ.inj e)
    · have hP : P = 0 := (Nat.succ.inj (Nat.succ.inj e)).symm
      rw [hP] at hres
      rcases hres with e' | e' | e' | e' | e' <;> exact ne_lit ((rfl : (2 : Nat) = md 10 (0 + 1 + 1)).trans e') rfl
  | true =>
    obtain ⟨r, hr⟩ := (par_split P).2 hp
    have e2 : P + 1 + 1 = 2 * r + 1 + 1 + 1 := by rw [hr]; lib_nat
    rw [e2] at hpr hres ⊢
    exact split_pi r hpr hres

theorem not_res (q : Nat) (hin : Inert q) (hres : Sq11.Res q) : False := by
  rcases hin with e | e | e | e | e <;> rcases hres with e' | e' | e' | e' | e' <;> rw [e] at e' <;>
    exact ne_lit e' rfl

theorem split_or_inert (P : Nat) (hpr : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (h11 : md 10 (P + 1 + 1) ≠ 0) :
    (∃ π : Int × Int, Euc11.nrm π = P + 1 + 1 ∧ Prim11.Prim11 π)
    ∨ (∃ K, Int.ofNat (P + 1 + 1) = 11 * K + 2 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 6 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 7
      ∨ Int.ofNat (P + 1 + 1) = 11 * K + 8 ∨ Int.ofNat (P + 1 + 1) = 11 * K + 10) := by
  rcases dichotomy (P + 1 + 1) h11 with hres | hin
  · exact Or.inl (res_pi P hpr hres)
  · exact Or.inr (inert_hc _ hin)

end Dich11

#print axioms Dich11.beq_self
#print axioms Dich11.ne_lit
#print axioms Dich11.c_sq
#print axioms Dich11.odd_q
#print axioms Dich11.split_norm
#print axioms Dich11.res_cases
#print axioms Dich11.dichotomy
#print axioms Dich11.not11
#print axioms Dich11.split_pi
#print axioms Dich11.cast_res
#print axioms Dich11.inert_hc
#print axioms Dich11.res_pi
#print axioms Dich11.not_res
#print axioms Dich11.split_or_inert
