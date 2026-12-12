/-
  lang/Euc19 — T48/T50, cycle 657: ℤ[θ], θ = (1 + √−19)/2: norm facts and Euclid's lemma, and the gcd as a combination via a
  **Dedekind–Hasse step** (ℤ[θ] is not norm-Euclidean): for β ≠ 0 there are s ∈ {1, 2, θ, θ̄} and q with
    N(sα − qβ) < N(β),  and sα − qβ = 0 only for s = 1.
  N(a + bθ) = a² + ab + 5b², 4N = (2a + b)² + 19b².
    norm facts (en_rep, nrm_cast, four_nrm, mul_cj, en_mul, en_cj, nrm_zero)
    dh_r        the step on a two-step remainder r (|2r₁ + r₂|, 2|r₂| ≤ N): s = 1 if 4N(r) < 4N², else s = 2 (19(N − 2|r₂|)² < 3N²),
                and at the half points (0, ±N/2), (∓N/2, ±N/2) s = θ̄, θ with remainder (±N/2, 0)
    edh, egcd_exists, eeuclid
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Ring19
import lang.GaussEuclid
import lang.W36Mul

namespace Euc19

open FTAChain DetChain LibInt


def en (z : Int × Int) : Int := z.1 * z.1 + z.1 * z.2 + 5 * (z.2 * z.2)
def nrm (z : Int × Int) : Nat := Int.natAbs (en z)
def cj (z : Int × Int) : Int × Int := (z.1 + z.2, -z.2)
def Dvd' (a b : Int × Int) : Prop := ∃ c, b = (Ring19.ring19 LibInt.intR).mul a c

theorem sgn (x : Int) : x = Int.ofNat (Int.natAbs x) ∨ x = -Int.ofNat (Int.natAbs x) := by
  cases x with
  | ofNat n => exact Or.inl rfl
  | negSucc n => exact Or.inr rfl

theorem le_dest (a b : Nat) (h : a ≤ b) : ∃ c, c + a = b := by
  induction h with
  | refl => exact ⟨0, Nat.zero_add a⟩
  | step _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, by rw [← hc]; lib_nat⟩

theorem ab_le (A B : Nat) : A * B ≤ A * A + 5 * (B * B) := by
  cases Nat.le_total A B with
  | inl h => exact Nat.le_trans (Nat.mul_le_mul_right B h) (Nat.le_trans (Nat.le_add_left _ (A * A)) (Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (Nat.le_add_left 1 4))) _))
  | inr h => exact Nat.le_trans (Nat.mul_le_mul_left A h) (Nat.le_add_right _ _)

theorem en_rep (z : Int × Int) : ∃ c : Nat, en z = Int.ofNat c := by
  generalize hA : Int.natAbs z.1 = A
  generalize hB : Int.natAbs z.2 = B
  obtain ⟨c, hc⟩ := le_dest _ _ (ab_le A B)
  have e : Int.ofNat c + Int.ofNat A * Int.ofNat B = Int.ofNat A * Int.ofNat A + 5 * (Int.ofNat B * Int.ofNat B) := congrArg Int.ofNat hc
  have opp : en z = Int.ofNat A * Int.ofNat A + 5 * (Int.ofNat B * Int.ofNat B) + -(Int.ofNat A * Int.ofNat B) → ∃ c : Nat, en z = Int.ofNat c :=
    fun h => ⟨c, by rw [h, ← e]; lib_int⟩
  have same : en z = Int.ofNat A * Int.ofNat A + 5 * (Int.ofNat B * Int.ofNat B) + Int.ofNat A * Int.ofNat B → ∃ c : Nat, en z = Int.ofNat c :=
    fun h => ⟨A * A + 5 * (B * B) + A * B, h⟩
  unfold en
  rcases sgn z.1 with h1 | h1 <;> rcases sgn z.2 with h2 | h2 <;> rw [hA] at h1 <;> rw [hB] at h2
  · exact same (by unfold en; rw [h1, h2]; lib_int)
  · exact opp (by unfold en; rw [h1, h2]; lib_int)
  · exact opp (by unfold en; rw [h1, h2]; lib_int)
  · exact same (by unfold en; rw [h1, h2]; lib_int)

theorem nrm_cast (z : Int × Int) : Int.ofNat (nrm z) = en z := by
  obtain ⟨c, hc⟩ := en_rep z
  unfold nrm; rw [hc]; rfl

theorem four_nrm (z : Int × Int) : 4 * nrm z = Int.natAbs (2 * z.1 + z.2) * Int.natAbs (2 * z.1 + z.2) + 19 * (Int.natAbs z.2 * Int.natAbs z.2) := by
  apply Int.ofNat.inj
  show 4 * Int.ofNat (nrm z) = Int.ofNat (Int.natAbs (2 * z.1 + z.2) * Int.natAbs (2 * z.1 + z.2)) + 19 * Int.ofNat (Int.natAbs z.2 * Int.natAbs z.2)
  rw [nrm_cast, GaussEuclid.nas, GaussEuclid.nas]; unfold en; lib_int

theorem mul_cj (z : Int × Int) : (Ring19.ring19 LibInt.intR).mul z (cj z) = (en z, 0) := by
  apply Prod.ext
  · show z.1 * (z.1 + z.2) + -(z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2 + z.2 * -z.2) = z.1 * z.1 + z.1 * z.2 + 5 * (z.2 * z.2)
    lib_int
  · show z.1 * -z.2 + z.2 * (z.1 + z.2) + z.2 * -z.2 = 0
    lib_int

theorem en_mul (x y : Int × Int) : en ((Ring19.ring19 LibInt.intR).mul x y) = en x * en y := by
  show (x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2)) * (x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2)) + (x.1 * y.1 + -(x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2 + x.2 * y.2)) * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
      + 5 * ((x.1 * y.2 + x.2 * y.1 + x.2 * y.2) * (x.1 * y.2 + x.2 * y.1 + x.2 * y.2)) =
    (x.1 * x.1 + x.1 * x.2 + 5 * (x.2 * x.2)) * (y.1 * y.1 + y.1 * y.2 + 5 * (y.2 * y.2))
  lib_int

theorem en_cj (z : Int × Int) : en (cj z) = en z := by
  show (z.1 + z.2) * (z.1 + z.2) + (z.1 + z.2) * -z.2 + 5 * (-z.2 * -z.2) = z.1 * z.1 + z.1 * z.2 + 5 * (z.2 * z.2)
  lib_int

theorem nrm_zero (z : Int × Int) (h : nrm z = 0) : z = (Ring19.ring19 LibInt.intR).zero := by
  have h4 := four_nrm z
  rw [h] at h4
  have hB : Int.natAbs z.2 * Int.natAbs z.2 = 0 := by
    have : 19 * (Int.natAbs z.2 * Int.natAbs z.2) = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq h4.symm)) (Nat.zero_le _)
    cases nat_mul_zero _ _ this with
    | inl e => exact Nat.noConfusion e
    | inr e => exact e
  have hT : Int.natAbs (2 * z.1 + z.2) * Int.natAbs (2 * z.1 + z.2) = 0 := Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h4.symm)) (Nat.zero_le _)
  have b0 : z.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hB with | inl e => exact e | inr e => exact e)
  have t0 : 2 * z.1 + z.2 = 0 := GaussEuclid.natAbs_zero _ (by cases nat_mul_zero _ _ hT with | inl e => exact e | inr e => exact e)
  have a0 : z.1 = 0 := W36Mul.two_cancel_int z.1 0 (by rw [show 2 * z.1 = 2 * z.1 + z.2 by rw [b0]; lib_int, t0]; rfl)
  exact Prod.ext a0 b0

theorem egcd_base (α β : Int × Int) (hb : β = (Ring19.ring19 LibInt.intR).zero) :
    ∃ d x y, d = (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul x α) ((Ring19.ring19 LibInt.intR).mul y β) ∧ Dvd' d α ∧ Dvd' d β :=
  ⟨α, (Ring19.ring19 LibInt.intR).one, (Ring19.ring19 LibInt.intR).zero, by rw [hb]; lib_ring, ⟨(Ring19.ring19 LibInt.intR).one, by lib_ring⟩, ⟨(Ring19.ring19 LibInt.intR).zero, by rw [hb]; lib_ring⟩⟩

/-- **Euclid's lemma in ℤ[ω].** -/
theorem eeuclid (α β γ x y : Int × Int) (h1 : (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul x α) ((Ring19.ring19 LibInt.intR).mul y β) = (Ring19.ring19 LibInt.intR).one) (h : Dvd' α ((Ring19.ring19 LibInt.intR).mul β γ)) : Dvd' α γ :=
  match h with
  | ⟨c, hc⟩ => ⟨(Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul x γ) ((Ring19.ring19 LibInt.intR).mul y c), by
      calc γ = (Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul x α) ((Ring19.ring19 LibInt.intR).mul y β)) γ := by rw [h1]; lib_ring
        _ = (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul ((Ring19.ring19 LibInt.intR).mul x α) γ) ((Ring19.ring19 LibInt.intR).mul y ((Ring19.ring19 LibInt.intR).mul β γ)) := by lib_ring
        _ = (Ring19.ring19 LibInt.intR).mul α ((Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul x γ) ((Ring19.ring19 LibInt.intR).mul y c)) := by rw [hc]; lib_ring⟩

set_option maxHeartbeats 0 in
/-- 2B + u = N, 3N² ≤ 19B², N > 0 ⇒ 19u² < 3N². -/
theorem ineq19 (N B u : Nat) (hN : N = 2 * B + u) (h : 3 * (N * N) ≤ 19 * (B * B)) (hpos : 0 < N) : 19 * (u * u) < 3 * (N * N) := by
  cases Nat.lt_or_ge (19 * (u * u)) (3 * (N * N)) with
  | inl h' => exact h'
  | inr hc =>
    exfalso
    subst hN
    have hA : 12 * (B * u) + 3 * (u * u) ≤ 7 * (B * B) := GaussEuclid.le_cancel _ _ (12 * (B * B)) (by
      calc 12 * (B * u) + 3 * (u * u) + 12 * (B * B) = 3 * ((2 * B + u) * (2 * B + u)) := by lib_nat
        _ ≤ 19 * (B * B) := h
        _ = 7 * (B * B) + 12 * (B * B) := by lib_nat)
    have hB : 12 * (B * B) + 12 * (B * u) ≤ 16 * (u * u) := GaussEuclid.le_cancel _ _ (3 * (u * u)) (by
      calc 12 * (B * B) + 12 * (B * u) + 3 * (u * u) = 3 * ((2 * B + u) * (2 * B + u)) := by lib_nat
        _ ≤ 19 * (u * u) := hc
        _ = 16 * (u * u) + 3 * (u * u) := by lib_nat)
    have h3 : 228 * (B * u) + 36 * (B * B) ≤ 112 * (B * B) := by
      calc 228 * (B * u) + 36 * (B * B) = 192 * (B * u) + 3 * (12 * (B * B) + 12 * (B * u)) := by lib_nat
        _ ≤ 192 * (B * u) + 3 * (16 * (u * u)) := Nat.add_le_add_left (Nat.mul_le_mul_left 3 hB) _
        _ = 16 * (12 * (B * u) + 3 * (u * u)) := by lib_nat
        _ ≤ 16 * (7 * (B * B)) := Nat.mul_le_mul_left 16 hA
        _ = 112 * (B * B) := by lib_nat
    have h4 : 228 * (B * u) ≤ 76 * (B * B) := GaussEuclid.le_cancel _ _ (36 * (B * B)) (Nat.le_trans h3 (Nat.le_of_eq (by lib_nat)))
    cases B with
    | zero =>
      have : 3 * ((2 * 0 + u) * (2 * 0 + u)) = 0 := Nat.le_antisymm (Nat.le_trans h (Nat.le_of_eq (by lib_nat))) (Nat.zero_le _)
      have hu : u * u = 0 := by
        rw [show 3 * ((2 * 0 + u) * (2 * 0 + u)) = 3 * (u * u) by lib_nat] at this
        cases nat_mul_zero _ _ this with
        | inl e => exact Nat.noConfusion e
        | inr e => exact e
      have u0 : u = 0 := by cases nat_mul_zero _ _ hu with | inl e => exact e | inr e => exact e
      rw [u0] at hpos; exact Nat.lt_irrefl 0 hpos
    | succ B' =>
      have h5 : 3 * u ≤ B' + 1 := by
        apply Nat.le_of_mul_le_mul_left (show (B' + 1) * (3 * u) ≤ (B' + 1) * (B' + 1) from
          Nat.le_of_mul_le_mul_left (show 76 * ((B' + 1) * (3 * u)) ≤ 76 * ((B' + 1) * (B' + 1)) from Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans h4 (Nat.le_of_eq (by lib_nat)))) (Nat.zero_lt_succ 75)) (Nat.zero_lt_succ B')
      have h6 : 9 * (u * u) ≤ (B' + 1) * (B' + 1) := Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.mul_le_mul h5 h5)
      have h7 : 108 * ((B' + 1) * (B' + 1)) ≤ 16 * ((B' + 1) * (B' + 1)) := by
        calc 108 * ((B' + 1) * (B' + 1)) ≤ 9 * (12 * ((B' + 1) * (B' + 1)) + 12 * ((B' + 1) * u)) := by
              rw [show 9 * (12 * ((B' + 1) * (B' + 1)) + 12 * ((B' + 1) * u)) = 108 * ((B' + 1) * (B' + 1)) + 108 * ((B' + 1) * u) by lib_nat]; exact Nat.le_add_right _ _
          _ ≤ 9 * (16 * (u * u)) := Nat.mul_le_mul_left 9 hB
          _ = 16 * (9 * (u * u)) := by lib_nat
          _ ≤ 16 * ((B' + 1) * (B' + 1)) := Nat.mul_le_mul_left 16 h6
      have : 92 * ((B' + 1) * (B' + 1)) + 16 * ((B' + 1) * (B' + 1)) ≤ 0 + 16 * ((B' + 1) * (B' + 1)) := Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans h7 (Nat.le_of_eq (by lib_nat)))
      have h8 := GaussEuclid.le_cancel _ _ _ this
      rw [show 92 * ((B' + 1) * (B' + 1)) = (92 * (B' * B' + 2 * B') + 91) + 1 by lib_nat] at h8
      exact Nat.not_succ_le_zero _ h8

theorem nrm_lt (z : Int × Int) (N : Nat) (h : Int.natAbs (2 * z.1 + z.2) * Int.natAbs (2 * z.1 + z.2) + 19 * (Int.natAbs z.2 * Int.natAbs z.2) < 4 * (N * N)) :
    nrm z < N * N := by
  cases Nat.lt_or_ge (nrm z) (N * N) with
  | inl h' => exact h'
  | inr h' =>
    exfalso
    rw [← four_nrm] at h
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left 4 h'))

theorem sq_le (T N : Nat) (h : T ≤ N) : T * T ≤ N * N := Nat.mul_le_mul h h

/-- **The Dedekind–Hasse step on a remainder.** -/
theorem dh_r (N0 : Nat) (r1 r2 : Int) (h2 : 2 * Int.natAbs r2 ≤ N0 + 1) (ht : Int.natAbs (2 * r1 + r2) ≤ N0 + 1) :
    ∃ s e : Int × Int, nrm ((Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul s (r1, r2)) ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) < (N0 + 1) * (N0 + 1) ∧
      ((Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul s (r1, r2)) ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))) = (Ring19.ring19 LibInt.intR).zero → s = (Ring19.ring19 LibInt.intR).one) := by
  have h4 := four_nrm (r1, r2)
  generalize hT : Int.natAbs (2 * r1 + r2) = T at h4 ht
  generalize hB : Int.natAbs r2 = B at h4 h2
  have h4' : 4 * nrm (r1, r2) = T * T + 19 * (B * B) := h4
  cases Nat.lt_or_ge (T * T + 19 * (B * B)) (4 * ((N0 + 1) * (N0 + 1))) with
  | inl hl =>
    refine ⟨(Ring19.ring19 LibInt.intR).one, (Ring19.ring19 LibInt.intR).zero, ?_, fun _ => rfl⟩
    have e : (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul (Ring19.ring19 LibInt.intR).one (r1, r2)) ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul (Ring19.ring19 LibInt.intR).zero (Int.ofNat (N0 + 1), 0))) = (r1, r2) := by lib_ring
    rw [e]
    exact nrm_lt (r1, r2) (N0 + 1) (by rw [hT, hB]; exact hl)
  | inr hg =>
    have h3 : 3 * ((N0 + 1) * (N0 + 1)) ≤ 19 * (B * B) := GaussEuclid.le_cancel _ _ ((N0 + 1) * (N0 + 1)) (by
      calc 3 * ((N0 + 1) * (N0 + 1)) + (N0 + 1) * (N0 + 1) = 4 * ((N0 + 1) * (N0 + 1)) := by lib_nat
        _ ≤ T * T + 19 * (B * B) := hg
        _ ≤ (N0 + 1) * (N0 + 1) + 19 * (B * B) := Nat.add_le_add_right (sq_le T _ ht) _
        _ = 19 * (B * B) + (N0 + 1) * (N0 + 1) := by lib_nat)
    obtain ⟨u, hu⟩ := EisEuclid.le_dest _ _ h2
    have hN : N0 + 1 = 2 * B + u := by rw [← hu]; lib_nat
    have hineq := ineq19 (N0 + 1) B u hN h3 (Nat.zero_lt_succ N0)
    -- the sign of r2
    have hsg : ∃ d2 : Int, (d2 = 1 ∨ d2 = -1) ∧ r2 = d2 * Int.ofNat B := by
      rcases EisEuclid.sgn r2 with e | e
      · exact ⟨1, Or.inl rfl, by rw [e, hB]; lib_int⟩
      · exact ⟨-1, Or.inr rfl, by rw [e, hB]; lib_int⟩
    obtain ⟨d2, hd2, hr2⟩ := hsg
    obtain ⟨d1, t', hrd, hb1⟩ := GaussEuclid.rnd (2 * (2 * r1 + r2) + -(d2 * Int.ofNat (N0 + 1))) (2 * N0 + 1)
    have hr2' : 2 * r2 + -(d2 * Int.ofNat (N0 + 1)) = -(d2 * Int.ofNat u) := by
      rw [hr2, show Int.ofNat (N0 + 1) = 2 * Int.ofNat B + Int.ofNat u from congrArg Int.ofNat hN]; lib_int
    have hrd' : 2 * (2 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (2 * r2 + -(d2 * Int.ofNat (N0 + 1))) = t' := by
      have e2 : Int.ofNat (2 * N0 + 1 + 1) = 2 * Int.ofNat (N0 + 1) := by show Int.ofNat (2 * N0 + 1 + 1) = 2 * (Int.ofNat N0 + 1); show 2 * Int.ofNat N0 + 1 + 1 = _; lib_int
      calc 2 * (2 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (2 * r2 + -(d2 * Int.ofNat (N0 + 1))) = 2 * (2 * r1 + r2) + -(d2 * Int.ofNat (N0 + 1)) + -(d1 * (2 * Int.ofNat (N0 + 1))) := by lib_int
        _ = t' := by rw [hrd, ← e2]; lib_int
    have hT' : Int.natAbs t' ≤ N0 + 1 := Nat.le_of_mul_le_mul_left (Nat.le_trans hb1 (Nat.le_of_eq (by lib_nat))) (Nat.zero_lt_succ 1)
    have hu' : Int.natAbs (2 * r2 + -(d2 * Int.ofNat (N0 + 1))) = u := by
      rw [hr2']; rcases hd2 with e | e <;> rw [e]
      · show Int.natAbs (-(1 * Int.ofNat u)) = u; rw [show -(1 * Int.ofNat u) = -Int.ofNat u by lib_int]; exact Int.natAbs_neg _
      · show Int.natAbs (-(-1 * Int.ofNat u)) = u; rw [show -(-1 * Int.ofNat u) = Int.ofNat u by lib_int]; rfl
    generalize hrr : (2 * r1 + -(d1 * Int.ofNat (N0 + 1)), 2 * r2 + -(d2 * Int.ofNat (N0 + 1))) = r'
    have hexpr : (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul (2, 0) (r1, r2)) ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul (d1, d2) (Int.ofNat (N0 + 1), 0))) = r' := by
      rw [← hrr]
      apply Prod.ext
      · show 2 * r1 + -(0 * r2 + 0 * r2 + 0 * r2 + 0 * r2 + 0 * r2) + -(d1 * Int.ofNat (N0 + 1) + -(d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0 + d2 * 0)) = 2 * r1 + -(d1 * Int.ofNat (N0 + 1)); lib_int
      · show 2 * r2 + 0 * r1 + 0 * r2 + -(d1 * 0 + d2 * Int.ofNat (N0 + 1) + d2 * 0) = 2 * r2 + -(d2 * Int.ofNat (N0 + 1)); lib_int
    by_cases hz : r' = (Ring19.ring19 LibInt.intR).zero
    · -- half points: N = 2B, r1 = d1 B
      have z1 : 2 * r1 + -(d1 * Int.ofNat (N0 + 1)) = 0 := by rw [← hrr] at hz; exact congrArg Prod.fst hz
      have z2 : 2 * r2 + -(d2 * Int.ofNat (N0 + 1)) = 0 := by rw [← hrr] at hz; exact congrArg Prod.snd hz
      have u0 : u = 0 := by rw [← hu', z2]; rfl
      have hNB : Int.ofNat (N0 + 1) = 2 * Int.ofNat B := by rw [show Int.ofNat (N0 + 1) = 2 * Int.ofNat B + Int.ofNat u from congrArg Int.ofNat hN, u0]; show _ + 0 = _; lib_int
      have hr1 : r1 = d1 * Int.ofNat B := W36Mul.two_cancel_int _ _ (by
        calc 2 * r1 = 2 * r1 + -(d1 * Int.ofNat (N0 + 1)) + d1 * Int.ofNat (N0 + 1) := by lib_int
          _ = 2 * (d1 * Int.ofNat B) := by rw [z1, hNB]; lib_int)
      have hBpos : B ≠ 0 := fun e => by rw [e] at hN; rw [u0] at hN; exact Nat.noConfusion hN
      have nB : nrm (d2 * Int.ofNat B, 0) < (N0 + 1) * (N0 + 1) := by
        apply nrm_lt
        have e1 : Int.natAbs (2 * (d2 * Int.ofNat B) + 0) = 2 * B := by
          rcases hd2 with e | e <;> rw [e]
          · show Int.natAbs (2 * (1 * Int.ofNat B) + 0) = 2 * B; rw [show 2 * (1 * Int.ofNat B) + 0 = Int.ofNat (2 * B) by show _ = 2 * Int.ofNat B; lib_int]; rfl
          · show Int.natAbs (2 * (-1 * Int.ofNat B) + 0) = 2 * B; rw [show 2 * (-1 * Int.ofNat B) + 0 = -Int.ofNat (2 * B) by show _ = -(2 * Int.ofNat B); lib_int]; exact Int.natAbs_neg _
        show Int.natAbs (2 * (d2 * Int.ofNat B) + 0) * Int.natAbs (2 * (d2 * Int.ofNat B) + 0) + 19 * (Int.natAbs 0 * Int.natAbs 0) < _
        rw [e1, hN, u0]
        have hBs : ∃ B', B = B' + 1 := by
          cases B with
          | zero => exact absurd rfl hBpos
          | succ b => exact ⟨b, rfl⟩
        obtain ⟨B', hB'⟩ := hBs
        rw [hB']
        show (2 * (B' + 1)) * (2 * (B' + 1)) + 19 * 0 < 4 * ((2 * (B' + 1) + 0) * (2 * (B' + 1) + 0))
        rw [show 4 * ((2 * (B' + 1) + 0) * (2 * (B' + 1) + 0)) = (2 * (B' + 1)) * (2 * (B' + 1)) + 19 * 0 + (12 * (B' * B' + 2 * B') + 11 + 1) by lib_nat]
        exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
      have nz : (d2 * Int.ofNat B, (0 : Int)) ≠ (Ring19.ring19 LibInt.intR).zero := fun e => by
        have : d2 * Int.ofNat B = 0 := congrArg Prod.fst e
        rcases hd2 with e2 | e2 <;> rw [e2] at this
        · exact hBpos (Int.ofNat.inj (show Int.ofNat B = 0 from by calc Int.ofNat B = 1 * Int.ofNat B := by lib_int
            _ = 0 := this))
        · exact hBpos (Int.ofNat.inj (show Int.ofNat B = 0 from by calc Int.ofNat B = -(-1 * Int.ofNat B) := by lib_int
            _ = -0 := by rw [this]
            _ = 0 := rfl))
      have fin : ∀ sv ev : Int × Int, (Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul sv (r1, r2)) ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul ev (Int.ofNat (N0 + 1), 0))) = (d2 * Int.ofNat B, 0) →
          ∃ s e : Int × Int, nrm ((Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul s (r1, r2)) ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0)))) < (N0 + 1) * (N0 + 1) ∧
            ((Ring19.ring19 LibInt.intR).add ((Ring19.ring19 LibInt.intR).mul s (r1, r2)) ((Ring19.ring19 LibInt.intR).neg ((Ring19.ring19 LibInt.intR).mul e (Int.ofNat (N0 + 1), 0))) = (Ring19.ring19 LibInt.intR).zero → s = (Ring19.ring19 LibInt.intR).one) :=
        fun sv ev he => ⟨sv, ev, by rw [he]; exact nB, fun h0 => absurd (he.symm.trans h0) nz⟩
      rcases GaussInt.int_even_odd d1 with ⟨k, hk⟩ | ⟨k, hk⟩
      · -- s = θ̄ = (1, −1), e = (k + 2 d2, −k)
        apply fin (1, -1) (k + 2 * d2, -k)
        apply Prod.ext
        · show 1 * r1 + -(-1 * r2 + -1 * r2 + -1 * r2 + -1 * r2 + -1 * r2) + -((k + 2 * d2) * Int.ofNat (N0 + 1) + -(-k * 0 + -k * 0 + -k * 0 + -k * 0 + -k * 0)) = d2 * Int.ofNat B
          rw [hr1, hr2, hk, hNB]; lib_int
        · show 1 * r2 + -1 * r1 + -1 * r2 + -((k + 2 * d2) * 0 + -k * Int.ofNat (N0 + 1) + -k * 0) = 0
          rw [hr1, hk, hNB]; lib_int
      · -- s = θ = (0, 1), e = (−3 d2, (d1 + d2)/2)
        rcases hd2 with e2 | e2
        · apply fin (0, 1) (-(3 * d2), k + 1)
          apply Prod.ext
          · show 0 * r1 + -(1 * r2 + 1 * r2 + 1 * r2 + 1 * r2 + 1 * r2) + -(-(3 * d2) * Int.ofNat (N0 + 1) + -((k + 1) * 0 + (k + 1) * 0 + (k + 1) * 0 + (k + 1) * 0 + (k + 1) * 0)) = d2 * Int.ofNat B
            rw [hr2, hNB, e2]; lib_int
          · show 0 * r2 + 1 * r1 + 1 * r2 + -(-(3 * d2) * 0 + (k + 1) * Int.ofNat (N0 + 1) + (k + 1) * 0) = 0
            rw [hr1, hr2, hk, hNB, e2]; lib_int
        · apply fin (0, 1) (-(3 * d2), k)
          apply Prod.ext
          · show 0 * r1 + -(1 * r2 + 1 * r2 + 1 * r2 + 1 * r2 + 1 * r2) + -(-(3 * d2) * Int.ofNat (N0 + 1) + -(k * 0 + k * 0 + k * 0 + k * 0 + k * 0)) = d2 * Int.ofNat B
            rw [hr2, hNB, e2]; lib_int
          · show 0 * r2 + 1 * r1 + 1 * r2 + -(-(3 * d2) * 0 + k * Int.ofNat (N0 + 1) + k * 0) = 0
            rw [hr1, hr2, hk, hNB, e2]; lib_int
    · -- s = 2
      refine ⟨(2, 0), (d1, d2), ?_, fun h0 => absurd (hexpr.symm.trans h0) hz⟩
      rw [hexpr, ← hrr]
      apply nrm_lt
      show Int.natAbs (2 * (2 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (2 * r2 + -(d2 * Int.ofNat (N0 + 1)))) * Int.natAbs (2 * (2 * r1 + -(d1 * Int.ofNat (N0 + 1))) + (2 * r2 + -(d2 * Int.ofNat (N0 + 1))))
        + 19 * (Int.natAbs (2 * r2 + -(d2 * Int.ofNat (N0 + 1))) * Int.natAbs (2 * r2 + -(d2 * Int.ofNat (N0 + 1)))) < _
      rw [hrd', hu']
      calc Int.natAbs t' * Int.natAbs t' + 19 * (u * u) < (N0 + 1) * (N0 + 1) + 3 * ((N0 + 1) * (N0 + 1)) := Nat.add_lt_add_of_le_of_lt (sq_le _ _ hT') hineq
        _ = 4 * ((N0 + 1) * (N0 + 1)) := by lib_nat

end Euc19

#print axioms Euc19.sgn
#print axioms Euc19.le_dest
#print axioms Euc19.ab_le
#print axioms Euc19.en_rep
#print axioms Euc19.nrm_cast
#print axioms Euc19.four_nrm
#print axioms Euc19.mul_cj
#print axioms Euc19.en_mul
#print axioms Euc19.en_cj
#print axioms Euc19.nrm_zero
#print axioms Euc19.egcd_base
#print axioms Euc19.ineq19
#print axioms Euc19.nrm_lt
#print axioms Euc19.sq_le
#print axioms Euc19.dh_r
#print axioms Euc19.eeuclid
