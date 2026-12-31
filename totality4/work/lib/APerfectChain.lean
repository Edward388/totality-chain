/-
  lib/APerfectChain.lean — T46 shared library (abundancy bounds for increasing prime lists, checked by tables):
    gapB / gap_of_gapB     a Boolean table (compB) that every p strictly between two primes is composite ⇒ gap b b'
    ppP, qqP               prod (b+1), prod b over the first k entries of B;  ppT B L = ppP B |L|,  qqT B L = qqP B |L|
    not_perfect_chain      B gap-valid, all b ≥ 1, prefix products ppP B k ≤ 2 qqP B k for k ≤ |B| (one Boolean check),
                           increasing primes p_i = P_i + 1 with P_1 ≥ b_1 and at most |B| of them  ⇒  not perfect
    no35_lt15              an odd perfect number prime to 15 has at least 15 distinct prime factors
                           (7/6 · 11/10 · ... · 59/58 < 2 over the 14 primes 7 … 59)
    no357_lt27             an odd perfect number prime to 105 has at least 27 distinct prime factors (primes 11 … 113)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfectSmallOmega
import lib.ClassOneData
import lib.APowCycle

namespace LibAPerfectChain
open DetChain LibInt LibAOddPerfectList LibAOddPerfectNo3 LibAOddPerfectSmallOmega LibAPowCycle

/-- `gapB b n`: the numbers p = Q + 1 for b < Q ≤ b + n are all composite. -/
def gapB (b : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => LibClassOneData.compB (b + 1 + n + 1) && gapB b n

theorem and_true' {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

theorem gapB_spec (b : Nat) : ∀ n, gapB b n = true → ∀ i, i < n → LibClassOneData.compB (b + 1 + i + 1) = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' := and_true' (x := LibClassOneData.compB (b + 1 + n + 1)) (y := gapB b n) h
    cases Nat.lt_or_ge i n with
    | inl hl => exact gapB_spec b n h'.2 i hl
    | inr hg =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
      rw [e]; exact h'.1

theorem gap_of_gapB (b n : Nat) (h : gapB b n = true) : gap b (b + 1 + n) := fun Q hq hbQ => by
  obtain ⟨i, hi⟩ := Nat.le.dest (show b + 1 ≤ Q from hbQ)
  cases Nat.lt_or_ge i n with
  | inl hl =>
    have hc := gapB_spec b n h i hl
    rw [← hi] at hq
    exact (LibClassOneData.not_prime_of hc hq).elim
  | inr hg => rw [← hi]; exact Nat.add_le_add_left hg _

/-! ### Products over prefixes -/

def ppP : List Nat → Nat → Nat
  | [], _ => 1
  | _ :: _, 0 => 1
  | b :: B, k + 1 => (b + 1) * ppP B k

def qqP : List Nat → Nat → Nat
  | [], _ => 1
  | _ :: _, 0 => 1
  | b :: B, k + 1 => b * qqP B k

theorem ppT_eq : ∀ (B : List Nat) (L : List (Nat × Nat)), ppT B L = ppP B L.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: B, _ :: L => congrArg ((b + 1) * ·) (ppT_eq B L)

theorem qqT_eq : ∀ (B : List Nat) (L : List (Nat × Nat)), qqT B L = qqP B L.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: B, _ :: L => congrArg (b * ·) (qqT_eq B L)

theorem len_le : ∀ (B : List Nat) (L : List (Nat × Nat)), lenLe B L → L.length ≤ B.length
  | _, [], _ => Nat.zero_le _
  | [], _ :: _, h => h.elim
  | _ :: B, _ :: L, h => Nat.succ_le_succ (len_le B L h)

/-- **Abundancy bound for an increasing prime list, from tables.** -/
theorem not_perfect_chain (b : Nat) (B : List Nat) (x : Nat × Nat) (L : List (Nat × Nat))
    (hv : validB (b :: B)) (hpos : allL (fun c => 1 ≤ c) (b :: B))
    (htab : allBelow (fun k => Nat.ble (ppP (b :: B) k) (2 * qqP (b :: B) k)) (b :: B).length = true)
    (hp : primesP (x :: L)) (hc : chainP (x :: L)) (hb : b ≤ x.1) (hlen : lenLe (b :: B) (x :: L)) :
    LibDivFun.sig intR 1 (nval (x :: L)) ≠ 2 * ((nval (x :: L) : Nat) : Int) := by
  have ha := bound_chain b B (x :: L) hv hp hc hb hlen
  apply not_perfect_of_allLe (b :: B) x L hp hc hpos ha hlen
  rw [ppT_eq, qqT_eq]
  exact Nat.le_of_ble_eq_true (allBelow_spec _ _ htab _ (len_le _ _ hlen))

/-! ### Odd perfect numbers prime to 15 -/

/-- P-values (p - 1) of the primes 7, 11, ..., 59. -/
def B14 : List Nat := [6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58]

theorem valid14 : validB B14 :=
  ⟨gap_of_gapB 6 3 (by decide), gap_of_gapB 10 1 (by decide), gap_of_gapB 12 3 (by decide),
   gap_of_gapB 16 1 (by decide), gap_of_gapB 18 3 (by decide), gap_of_gapB 22 5 (by decide),
   gap_of_gapB 28 1 (by decide), gap_of_gapB 30 5 (by decide), gap_of_gapB 36 3 (by decide),
   gap_of_gapB 40 1 (by decide), gap_of_gapB 42 3 (by decide), gap_of_gapB 46 5 (by decide),
   gap_of_gapB 52 5 (by decide), trivial⟩

theorem pos14 : allL (fun c => 1 ≤ c) B14 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, trivial⟩

/-- **An odd perfect number prime to 15 has at least 15 distinct prime factors.** -/
theorem no35_lt15 (x : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: L)) (hc : chainP (x :: L))
    (h7 : 6 ≤ x.1) (hlen : lenLe B14 (x :: L)) :
    LibDivFun.sig intR 1 (nval (x :: L)) ≠ 2 * ((nval (x :: L) : Nat) : Int) :=
  not_perfect_chain 6 [10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58] x L valid14 pos14 (by decide) hp hc h7 hlen

/-! ### Odd perfect numbers prime to 105 -/

/-- P-values (p - 1) of the 26 primes 11, 13, ..., 113. -/
def B26 : List Nat := [10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60, 66, 70, 72, 78, 82, 88, 96, 100, 102, 106, 108, 112]

theorem valid26 : validB B26 :=
  ⟨gap_of_gapB 10 1 (by decide),
   gap_of_gapB 12 3 (by decide),
   gap_of_gapB 16 1 (by decide),
   gap_of_gapB 18 3 (by decide),
   gap_of_gapB 22 5 (by decide),
   gap_of_gapB 28 1 (by decide),
   gap_of_gapB 30 5 (by decide),
   gap_of_gapB 36 3 (by decide),
   gap_of_gapB 40 1 (by decide),
   gap_of_gapB 42 3 (by decide),
   gap_of_gapB 46 5 (by decide),
   gap_of_gapB 52 5 (by decide),
   gap_of_gapB 58 1 (by decide),
   gap_of_gapB 60 5 (by decide),
   gap_of_gapB 66 3 (by decide),
   gap_of_gapB 70 1 (by decide),
   gap_of_gapB 72 5 (by decide),
   gap_of_gapB 78 3 (by decide),
   gap_of_gapB 82 5 (by decide),
   gap_of_gapB 88 7 (by decide),
   gap_of_gapB 96 3 (by decide),
   gap_of_gapB 100 1 (by decide),
   gap_of_gapB 102 3 (by decide),
   gap_of_gapB 106 1 (by decide),
   gap_of_gapB 108 3 (by decide), trivial⟩

theorem pos26 : allL (fun c => 1 ≤ c) B26 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩

/-- **An odd perfect number prime to 105 has at least 27 distinct prime factors.** -/
theorem no357_lt27 (x : Nat × Nat) (L : List (Nat × Nat)) (hp : primesP (x :: L)) (hc : chainP (x :: L))
    (h11 : 10 ≤ x.1) (hlen : lenLe B26 (x :: L)) :
    LibDivFun.sig intR 1 (nval (x :: L)) ≠ 2 * ((nval (x :: L) : Nat) : Int) :=
  not_perfect_chain 10 [12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60, 66, 70, 72, 78, 82, 88, 96, 100, 102, 106, 108, 112] x L valid26 pos26 (by decide) hp hc h11 hlen

end LibAPerfectChain

#print axioms LibAPerfectChain.gapB_spec
#print axioms LibAPerfectChain.gap_of_gapB
#print axioms LibAPerfectChain.ppT_eq
#print axioms LibAPerfectChain.not_perfect_chain
#print axioms LibAPerfectChain.valid14
#print axioms LibAPerfectChain.no35_lt15
#print axioms LibAPerfectChain.no357_lt27

#print axioms LibAPerfectChain.and_true'
#print axioms LibAPerfectChain.qqT_eq
#print axioms LibAPerfectChain.len_le
#print axioms LibAPerfectChain.pos14
#print axioms LibAPerfectChain.valid26
#print axioms LibAPerfectChain.pos26
