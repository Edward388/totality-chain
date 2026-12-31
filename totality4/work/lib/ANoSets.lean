/-
  lib/ANoSets.lean — T46 shared library (prime sets that cannot all divide an odd perfect number):
    twosF, oneAt         minimal exponent patterns: 2 everywhere, or 1 at one position
    euler_low            Euler shape on F ++ T with every exponent in F at least 1  ⇒
                         minimal exponents (2, ..., 2) on F, or 1 at one special position i of F (and 2 elsewhere);
                         0 on T
    no_3_5_11_13, no_3_5_11_17, no_3_5_11_19
                         an odd perfect number is not divisible by 3·5·11·13, 3·5·11·17 or 3·5·11·19
                         (σ(n)/n ≥ 13/9 · 6/5 · 133/121 · (1 + 1/s + 1/s²) > 2 in every case of the special prime)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ANo105

namespace LibANoSets
open DetChain LibInt LibAOddPerfectList LibAOddEuler LibASigLower LibANo105

def twosF : List (Nat × Nat) → List Nat
  | [] => []
  | _ :: F => 2 :: twosF F

def oneAt : List (Nat × Nat) → Nat → List Nat
  | [], _ => []
  | _ :: F, 0 => 1 :: twosF F
  | _ :: F, i + 1 => 2 :: oneAt F i

def nthP : List (Nat × Nat) → Nat → Nat × Nat
  | [], _ => (0, 0)
  | x :: _, 0 => x
  | _ :: F, i + 1 => nthP F i

def posE (F : List (Nat × Nat)) : Prop := allL (fun y => 1 ≤ y.2) F

theorem even_low : ∀ (F T : List (Nat × Nat)), allL evenE (F ++ T) → posE F → lowP (F ++ T) (twosF F ++ zeros T)
  | [], T, _, _ => zeros_low T
  | _ :: F, T, he, hp => ⟨even_pos he.1 hp.1, even_low F T he.2 hp.2⟩

/-- **Minimal exponents from Euler's shape.** -/
theorem euler_low : ∀ (F T : List (Nat × Nat)), eulerP (F ++ T) → posE F →
    lowP (F ++ T) (twosF F ++ zeros T) ∨ ∃ i, special (nthP F i) ∧ lowP (F ++ T) (oneAt F i ++ zeros T)
  | [], T, _, _ => Or.inl (zeros_low T)
  | x :: F, T, he, hp => by
    cases he with
    | inl hs => exact Or.inr ⟨0, hs.1, ⟨hp.1, even_low F T hs.2 hp.2⟩⟩
    | inr hs =>
      cases euler_low F T hs.2 hp.2 with
      | inl h => exact Or.inl ⟨even_pos hs.1 hp.1, h⟩
      | inr h =>
        obtain ⟨i, hi, hl⟩ := h
        exact Or.inr ⟨i + 1, hi, ⟨even_pos hs.1 hp.1, hl⟩⟩

theorem not_sp3 {x : Nat × Nat} (R : Nat) (hx : x.1 + 1 = 4 * R + 3) : ¬ special x :=
  LibAOddPerfect371117.not_special3 R hx

/-- The common finish for a four-prime prefix [3, 5, 11, s] with s ≡ 1 or 3 mod 4. -/
theorem finish4 (a b c S d : Nat) (T : List (Nat × Nat))
    (hp : primesP ((2, a) :: (4, b) :: (10, c) :: (S, d) :: T))
    (hd : distinctP ((2, a) :: (4, b) :: (10, c) :: (S, d) :: T))
    (ho : oddsP ((2, a) :: (4, b) :: (10, c) :: (S, d) :: T))
    (hpos : posE [(2, a), (4, b), (10, c), (S, d)])
    (b0 : 2 * (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (S + 1) ^ 2))) < sg 3 2 * (sg 5 2 * (sg 11 2 * sg (S + 1) 2)))
    (b2 : 2 * (3 ^ 2 * (5 ^ 1 * (11 ^ 2 * (S + 1) ^ 2))) < sg 3 2 * (sg 5 1 * (sg 11 2 * sg (S + 1) 2)))
    (b4 : ¬ special (S, d) ∨
      2 * (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * (S + 1) ^ 1))) < sg 3 2 * (sg 5 2 * (sg 11 2 * sg (S + 1) 1)))
    (h : LibDivFun.sig intR 1 (nval ((2, a) :: (4, b) :: (10, c) :: (S, d) :: T))
      = 2 * ((nval ((2, a) :: (4, b) :: (10, c) :: (S, d) :: T) : Nat) : Int)) : False := by
  have he := euler_form _ hp hd ho h
  have hz1 := zeros_pm T
  have hz2 := zeros_sg T
  cases euler_low [(2, a), (4, b), (10, c), (S, d)] T he hpos with
  | inl hl =>
    refine not_perfect_lower _ _ hp hd hl ?_ h
    show 2 * (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * ((S + 1) ^ 2 * pmL T (zeros T)))))
      < sg 3 2 * (sg 5 2 * (sg 11 2 * (sg (S + 1) 2 * sgL T (zeros T))))
    rw [hz1, hz2, Nat.mul_one, Nat.mul_one]
    exact b0
  | inr hr =>
    obtain ⟨i, hs, hl⟩ := hr
    match i, hs, hl with
    | 0, hs, _ => exact absurd hs (not_sp3 0 rfl)
    | 1, _, hl =>
      refine not_perfect_lower _ _ hp hd hl ?_ h
      show 2 * (3 ^ 2 * (5 ^ 1 * (11 ^ 2 * ((S + 1) ^ 2 * pmL T (zeros T)))))
        < sg 3 2 * (sg 5 1 * (sg 11 2 * (sg (S + 1) 2 * sgL T (zeros T))))
      rw [hz1, hz2, Nat.mul_one, Nat.mul_one]
      exact b2
    | 2, hs, _ => exact absurd hs (not_sp3 2 rfl)
    | 3, hs, hl =>
      cases b4 with
      | inl hn => exact absurd hs hn
      | inr hb =>
        refine not_perfect_lower _ _ hp hd hl ?_ h
        show 2 * (3 ^ 2 * (5 ^ 2 * (11 ^ 2 * ((S + 1) ^ 1 * pmL T (zeros T)))))
          < sg 3 2 * (sg 5 2 * (sg 11 2 * (sg (S + 1) 1 * sgL T (zeros T))))
        rw [hz1, hz2, Nat.mul_one, Nat.mul_one]
        exact hb
    | k + 4, hs, _ =>
      obtain ⟨t, ht⟩ := hs.2
      exact Nat.noConfusion (show (0 : Nat) = 4 * t + 1 from ht)

theorem no_3_5_11_13 (a b c d : Nat) (T : List (Nat × Nat))
    (hp : primesP ((2, a) :: (4, b) :: (10, c) :: (12, d) :: T))
    (hd : distinctP ((2, a) :: (4, b) :: (10, c) :: (12, d) :: T))
    (ho : oddsP ((2, a) :: (4, b) :: (10, c) :: (12, d) :: T))
    (hpos : posE [(2, a), (4, b), (10, c), (12, d)])
    (h : LibDivFun.sig intR 1 (nval ((2, a) :: (4, b) :: (10, c) :: (12, d) :: T))
      = 2 * ((nval ((2, a) :: (4, b) :: (10, c) :: (12, d) :: T) : Nat) : Int)) : False :=
  finish4 a b c 12 d T hp hd ho hpos (by decide) (by decide) (Or.inr (by decide)) h

theorem no_3_5_11_17 (a b c d : Nat) (T : List (Nat × Nat))
    (hp : primesP ((2, a) :: (4, b) :: (10, c) :: (16, d) :: T))
    (hd : distinctP ((2, a) :: (4, b) :: (10, c) :: (16, d) :: T))
    (ho : oddsP ((2, a) :: (4, b) :: (10, c) :: (16, d) :: T))
    (hpos : posE [(2, a), (4, b), (10, c), (16, d)])
    (h : LibDivFun.sig intR 1 (nval ((2, a) :: (4, b) :: (10, c) :: (16, d) :: T))
      = 2 * ((nval ((2, a) :: (4, b) :: (10, c) :: (16, d) :: T) : Nat) : Int)) : False :=
  finish4 a b c 16 d T hp hd ho hpos (by decide) (by decide) (Or.inr (by decide)) h

theorem no_3_5_11_19 (a b c d : Nat) (T : List (Nat × Nat))
    (hp : primesP ((2, a) :: (4, b) :: (10, c) :: (18, d) :: T))
    (hd : distinctP ((2, a) :: (4, b) :: (10, c) :: (18, d) :: T))
    (ho : oddsP ((2, a) :: (4, b) :: (10, c) :: (18, d) :: T))
    (hpos : posE [(2, a), (4, b), (10, c), (18, d)])
    (h : LibDivFun.sig intR 1 (nval ((2, a) :: (4, b) :: (10, c) :: (18, d) :: T))
      = 2 * ((nval ((2, a) :: (4, b) :: (10, c) :: (18, d) :: T) : Nat) : Int)) : False :=
  finish4 a b c 18 d T hp hd ho hpos (by decide) (by decide) (Or.inl (not_sp3 4 rfl)) h

end LibANoSets

#print axioms LibANoSets.euler_low
#print axioms LibANoSets.finish4
#print axioms LibANoSets.no_3_5_11_13
#print axioms LibANoSets.no_3_5_11_17
#print axioms LibANoSets.no_3_5_11_19

#print axioms LibANoSets.even_low
#print axioms LibANoSets.not_sp3
