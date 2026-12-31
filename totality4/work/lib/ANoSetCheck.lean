/-
  lib/ANoSetCheck.lean — T46 shared library (a Boolean checker for prime sets that cannot divide an odd perfect number):
    fstL, nthN, twosP, oneAtP, pmB, sgB    the P-values of a list and the bound products on them
    pmL_app, sgL_app, pm_twos, pm_one, ... bridges from ASigLower / ANoSets
    checkP Ps        2·prod p^2 < prod σ(p^2) (all exponents ≥ 2), and for every position i with p_i ≡ 1 (mod 4)
                     the same with exponent 1 at i  (one Boolean)
    not_perfect_set  checkP (P-values of F) = true, all exponents in F ≥ 1, F ++ T distinct odd primes  ⇒  not perfect
    tests            {3,5,7}, {3,5,11,13}, {3,5,11,23,29}, {3,5,13,17,19}
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ANoSets

namespace LibANoSetCheck
open DetChain LibInt LibMod LibAOddPerfectList LibAOddEuler LibASigLower LibANo105 LibANoSets LibAPowCycle

def fstL : List (Nat × Nat) → List Nat
  | [] => []
  | x :: F => x.1 :: fstL F

def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | p :: _, 0 => p
  | _ :: Ps, i + 1 => nthN Ps i

def twosP : List Nat → List Nat
  | [] => []
  | _ :: Ps => 2 :: twosP Ps

def oneAtP : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: Ps, 0 => 1 :: twosP Ps
  | _ :: Ps, i + 1 => 2 :: oneAtP Ps i

def pmB : List Nat → List Nat → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | P :: Ps, m :: ms => (P + 1) ^ m * pmB Ps ms

def sgB : List Nat → List Nat → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | P :: Ps, m :: ms => sg (P + 1) m * sgB Ps ms

def bnd (Ps ms : List Nat) : Bool := Nat.blt (2 * pmB Ps ms) (sgB Ps ms)

def checkP (Ps : List Nat) : Bool :=
  bnd Ps (twosP Ps) &&
    allBelow (fun i => !(Nat.beq ((nthN Ps i + 1) % 4) 1) || bnd Ps (oneAtP Ps i)) Ps.length

theorem pm_twos : ∀ F : List (Nat × Nat), pmL F (twosF F) = pmB (fstL F) (twosP (fstL F))
  | [] => rfl
  | x :: F => congrArg ((x.1 + 1) ^ 2 * ·) (pm_twos F)

theorem sg_twos : ∀ F : List (Nat × Nat), sgL F (twosF F) = sgB (fstL F) (twosP (fstL F))
  | [] => rfl
  | x :: F => congrArg (sg (x.1 + 1) 2 * ·) (sg_twos F)

theorem pm_one : ∀ (F : List (Nat × Nat)) (i : Nat), pmL F (oneAt F i) = pmB (fstL F) (oneAtP (fstL F) i)
  | [], _ => rfl
  | x :: F, 0 => congrArg ((x.1 + 1) ^ 1 * ·) (pm_twos F)
  | x :: F, i + 1 => congrArg ((x.1 + 1) ^ 2 * ·) (pm_one F i)

theorem sg_one : ∀ (F : List (Nat × Nat)) (i : Nat), sgL F (oneAt F i) = sgB (fstL F) (oneAtP (fstL F) i)
  | [], _ => rfl
  | x :: F, 0 => congrArg (sg (x.1 + 1) 1 * ·) (sg_twos F)
  | x :: F, i + 1 => congrArg (sg (x.1 + 1) 2 * ·) (sg_one F i)

def lenEq : List (Nat × Nat) → List Nat → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | _ :: F, _ :: A => lenEq F A

theorem pmL_app (T : List (Nat × Nat)) (B : List Nat) : ∀ (F : List (Nat × Nat)) (A : List Nat), lenEq F A →
    pmL (F ++ T) (A ++ B) = pmL F A * pmL T B
  | [], [], _ => (Nat.one_mul _).symm
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | x :: F, m :: A, h => by
    show (x.1 + 1) ^ m * pmL (F ++ T) (A ++ B) = (x.1 + 1) ^ m * pmL F A * pmL T B
    rw [pmL_app T B F A h]; generalize (x.1 + 1) ^ m = u; generalize pmL F A = v; lib_nat

theorem sgL_app (T : List (Nat × Nat)) (B : List Nat) : ∀ (F : List (Nat × Nat)) (A : List Nat), lenEq F A →
    sgL (F ++ T) (A ++ B) = sgL F A * sgL T B
  | [], [], _ => (Nat.one_mul _).symm
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | x :: F, m :: A, h => by
    show sg (x.1 + 1) m * sgL (F ++ T) (A ++ B) = sg (x.1 + 1) m * sgL F A * sgL T B
    rw [sgL_app T B F A h]; generalize sg (x.1 + 1) m = u; generalize sgL F A = v; lib_nat

theorem len_twos : ∀ F : List (Nat × Nat), lenEq F (twosF F)
  | [] => trivial
  | _ :: F => len_twos F

theorem len_one : ∀ (F : List (Nat × Nat)) (i : Nat), lenEq F (oneAt F i)
  | [], _ => trivial
  | _ :: F, 0 => len_twos F
  | _ :: F, i + 1 => len_one F i

theorem nth_fst : ∀ (F : List (Nat × Nat)) (i : Nat), i < (fstL F).length → (nthP F i).1 = nthN (fstL F) i
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: F, i + 1, h => nth_fst F i (Nat.lt_of_succ_lt_succ h)

theorem nth_out : ∀ (F : List (Nat × Nat)) (i : Nat), (fstL F).length ≤ i → nthP F i = (0, 0)
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: F, i + 1, h => nth_out F i (Nat.le_of_succ_le_succ h)

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem and_split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x with
  | false => exact Bool.noConfusion h
  | true => exact ⟨rfl, h⟩

theorem or_split {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x with
  | false => exact Or.inr h
  | true => exact Or.inl rfl

/-- **Prime sets ruled out by a Boolean check.** -/
theorem not_perfect_set (F T : List (Nat × Nat)) (Ps : List Nat) (hc : checkP Ps = true) (hF : fstL F = Ps)
    (hp : primesP (F ++ T)) (hd : distinctP (F ++ T)) (ho : oddsP (F ++ T)) (hpos : posE F)
    (h : LibDivFun.sig intR 1 (nval (F ++ T)) = 2 * ((nval (F ++ T) : Nat) : Int)) : False := by
  have he := euler_form _ hp hd ho h
  obtain ⟨h0, htab⟩ := and_split hc
  have hz1 := zeros_pm T
  have hz2 := zeros_sg T
  cases euler_low F T he hpos with
  | inl hl =>
    refine not_perfect_lower _ _ hp hd hl ?_ h
    rw [pmL_app T _ F _ (len_twos F), sgL_app T _ F _ (len_twos F), hz1, hz2, Nat.mul_one, Nat.mul_one,
      pm_twos, sg_twos, hF]
    exact lt_of_blt h0
  | inr hr =>
    obtain ⟨i, hs, hl⟩ := hr
    cases Nat.lt_or_ge i Ps.length with
    | inr hge =>
      rw [nth_out F i (by rw [hF]; exact hge)] at hs
      obtain ⟨t, ht⟩ := hs.2
      exact Nat.noConfusion (show (0 : Nat) = 4 * t + 1 from ht)
    | inl hlt =>
      refine not_perfect_lower _ _ hp hd hl ?_ h
      rw [pmL_app T _ F _ (len_one F i), sgL_app T _ F _ (len_one F i), hz1, hz2, Nat.mul_one, Nat.mul_one,
        pm_one, sg_one, hF]
      have hi := allBelow_spec _ Ps.length htab i (Nat.le_of_lt hlt)
      cases or_split hi with
      | inr hb => exact lt_of_blt hb
      | inl hn =>
        obtain ⟨R, hR⟩ := hs.1
        have e : nthN Ps i = (nthP F i).1 := by rw [nth_fst F i (by rw [hF]; exact hlt), hF]
        rw [e, hR] at hn
        have m4 : (4 * R + 1) % 4 = 1 := (md_eq_mod (by decide) _).symm.trans (md_unique (by decide) rfl).1
        rw [m4] at hn
        exact Bool.noConfusion hn

/-! ### Tests -/

theorem test_357 (a b c : Nat) (T : List (Nat × Nat)) (hp : primesP ([(2, a), (4, b), (6, c)] ++ T))
    (hd : distinctP ([(2, a), (4, b), (6, c)] ++ T)) (ho : oddsP ([(2, a), (4, b), (6, c)] ++ T))
    (hpos : posE [(2, a), (4, b), (6, c)])
    (h : LibDivFun.sig intR 1 (nval ([(2, a), (4, b), (6, c)] ++ T))
      = 2 * ((nval ([(2, a), (4, b), (6, c)] ++ T) : Nat) : Int)) : False :=
  not_perfect_set _ T [2, 4, 6] (by decide) rfl hp hd ho hpos h

theorem test_3_5_11_23_29 (a b c d e : Nat) (T : List (Nat × Nat))
    (hp : primesP ([(2, a), (4, b), (10, c), (22, d), (28, e)] ++ T))
    (hd : distinctP ([(2, a), (4, b), (10, c), (22, d), (28, e)] ++ T))
    (ho : oddsP ([(2, a), (4, b), (10, c), (22, d), (28, e)] ++ T))
    (hpos : posE [(2, a), (4, b), (10, c), (22, d), (28, e)])
    (h : LibDivFun.sig intR 1 (nval ([(2, a), (4, b), (10, c), (22, d), (28, e)] ++ T))
      = 2 * ((nval ([(2, a), (4, b), (10, c), (22, d), (28, e)] ++ T) : Nat) : Int)) : False :=
  not_perfect_set _ T [2, 4, 10, 22, 28] (by decide) rfl hp hd ho hpos h

theorem test_3_5_13_17_19 (a b c d e : Nat) (T : List (Nat × Nat))
    (hp : primesP ([(2, a), (4, b), (12, c), (16, d), (18, e)] ++ T))
    (hd : distinctP ([(2, a), (4, b), (12, c), (16, d), (18, e)] ++ T))
    (ho : oddsP ([(2, a), (4, b), (12, c), (16, d), (18, e)] ++ T))
    (hpos : posE [(2, a), (4, b), (12, c), (16, d), (18, e)])
    (h : LibDivFun.sig intR 1 (nval ([(2, a), (4, b), (12, c), (16, d), (18, e)] ++ T))
      = 2 * ((nval ([(2, a), (4, b), (12, c), (16, d), (18, e)] ++ T) : Nat) : Int)) : False :=
  not_perfect_set _ T [2, 4, 12, 16, 18] (by decide) rfl hp hd ho hpos h

end LibANoSetCheck

#print axioms LibANoSetCheck.pmL_app
#print axioms LibANoSetCheck.not_perfect_set
#print axioms LibANoSetCheck.test_357
#print axioms LibANoSetCheck.test_3_5_11_23_29
#print axioms LibANoSetCheck.test_3_5_13_17_19

#print axioms LibANoSetCheck.pm_twos
#print axioms LibANoSetCheck.sg_twos
#print axioms LibANoSetCheck.pm_one
#print axioms LibANoSetCheck.sg_one
#print axioms LibANoSetCheck.sgL_app
#print axioms LibANoSetCheck.len_twos
#print axioms LibANoSetCheck.len_one
#print axioms LibANoSetCheck.nth_fst
#print axioms LibANoSetCheck.nth_out
#print axioms LibANoSetCheck.lt_of_blt
#print axioms LibANoSetCheck.and_split
#print axioms LibANoSetCheck.or_split
