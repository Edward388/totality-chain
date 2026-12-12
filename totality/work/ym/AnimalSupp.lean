/-
  ym/AnimalSupp — T27, cycle 46 (area law, lattice-animal count, step 7): the swept support has size ≤ |supp n| + w·|C|.
    ind_le, nz_zadd     |supp (s + q)| ≤ |supp s| + |supp q|
    allQ                every plaquette has at most w links
    sweep_supp          |supp s'| + w·#c ≤ |supp s| + w·#c' through one sweep
    iter_supp           |supp (iter k).2| ≤ |supp n| + w·#(iter k).1
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AnimalDeg

namespace AnimalSupp

open YMChain GKS S2cComp S2cIter AnimalRec AnimalTouch AnimalDeg

theorem ind_le : ∀ a b : Nat, (if a + b = 0 then 0 else 1) ≤ (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)
  | 0, 0 => Nat.le_refl 0
  | 0, b + 1 => by
    rw [FiniteRecChain.ite_neg' _ _ (fun e => Nat.noConfusion e : ¬ 0 + (b + 1) = 0), FiniteRecChain.ite_pos' _ _ (rfl : (0 : Nat) = 0),
      FiniteRecChain.ite_neg' _ _ (fun e => Nat.noConfusion e : ¬ b + 1 = 0)]
    exact Nat.le_refl 1
  | a + 1, b => by
    rw [FiniteRecChain.ite_neg' _ _ (fun e => Nat.noConfusion (show Nat.succ (a + b) = 0 by rw [← e, Nat.succ_add]) : ¬ a + 1 + b = 0),
      FiniteRecChain.ite_neg' _ _ (fun e => Nat.noConfusion e : ¬ a + 1 = 0)]
    exact Nat.le_add_right 1 _

theorem nz_zadd : ∀ s q : List Nat, nz (zadd s q) ≤ nz s + nz q
  | [], q => Nat.le_of_eq (Nat.zero_add _).symm
  | _ :: _, [] => Nat.le_add_right _ _
  | a :: s, b :: q => by
    show (if a + b = 0 then 0 else 1) + nz (zadd s q) ≤ ((if a = 0 then 0 else 1) + nz s) + ((if b = 0 then 0 else 1) + nz q)
    have h := Nat.add_le_add (ind_le a b) (nz_zadd s q)
    have e : (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) + (nz s + nz q) =
        ((if a = 0 then 0 else 1) + nz s) + ((if b = 0 then 0 else 1) + nz q) := by
      generalize (if a = 0 then 0 else 1) = x
      generalize (if b = 0 then 0 else 1) = y
      generalize nz s = u
      generalize nz q = v
      lib_nat
    rw [← e]; exact h

theorem le_cancel (a c : Nat) : ∀ b, a + b ≤ c + b → a ≤ c
  | 0, h => h
  | b + 1, h => le_cancel a c b (Nat.le_of_succ_le_succ h)

def allQ : List (List Nat) → Nat → Prop
  | [], _ => True
  | q :: P, w => nz q ≤ w ∧ allQ P w

theorem sweep_supp (w : Nat) : ∀ (P : List (List Nat)) (m c : List Bool) (s : List Nat), P.length = m.length → m.length = c.length →
    allQ P w → nz (sweep P m c s).2 + w * cnt c ≤ nz s + w * cnt (sweep P m c s).1
  | [], [], [], _, _, _, _ => Nat.le_refl _
  | q :: P, b :: m, x :: c, s, h1, h2, hq => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = c.length := Nat.succ.inj h2
    by_cases hsw : (b && !x && touch q s) = true
    · have hx : x = false := by
        have := and_r _ _ (and_l _ _ hsw)
        cases x with
        | false => rfl
        | true => exact absurd this (fun e => Bool.noConfusion e)
      rw [sw_add q P b x m c s hsw]
      have ih := sweep_supp w P m c (zadd s q) h1' h2' hq.2
      have e1 : (if x = true then 1 else 0) = 0 := by rw [hx]; rfl
      show nz (sweep P m c (zadd s q)).2 + w * ((if x = true then 1 else 0) + cnt c) ≤ nz s + w * (1 + cnt (sweep P m c (zadd s q)).1)
      rw [e1, Nat.zero_add]
      have h3 : nz (zadd s q) ≤ nz s + w := Nat.le_trans (nz_zadd s q) (Nat.add_le_add_left hq.1 _)
      have e2 : (nz s + w) + w * cnt (sweep P m c (zadd s q)).1 = nz s + w * (1 + cnt (sweep P m c (zadd s q)).1) := by
        generalize nz s = u
        generalize cnt (sweep P m c (zadd s q)).1 = X
        lib_nat
      rw [← e2]
      exact Nat.le_trans ih (Nat.add_le_add_right h3 _)
    · rw [sw_skip q P b x m c s hsw]
      have ih := sweep_supp w P m c s h1' h2' hq.2
      show nz (sweep P m c s).2 + w * ((if x = true then 1 else 0) + cnt c) ≤ nz s + w * ((if x = true then 1 else 0) + cnt (sweep P m c s).1)
      generalize (if x = true then 1 else 0) = z
      have h := Nat.add_le_add_right ih (w * z)
      have eL : nz (sweep P m c s).2 + w * (z + cnt c) = nz (sweep P m c s).2 + w * cnt c + w * z := by
        generalize nz (sweep P m c s).2 = u
        generalize cnt c = X
        lib_nat
      have eR : nz s + w * (z + cnt (sweep P m c s).1) = nz s + w * cnt (sweep P m c s).1 + w * z := by
        generalize nz s = u
        generalize cnt (sweep P m c s).1 = X
        lib_nat
      rw [eL, eR]; exact h

/-- **The support after k sweeps has size ≤ |supp n| + w · #(selected).** -/
theorem iter_supp (w : Nat) (P : List (List Nat)) (m : List Bool) (n : List Nat) (hm : P.length = m.length) (hq : allQ P w) :
    ∀ k, nz (iter P m n k).2 ≤ nz n + w * cnt (iter P m n k).1
  | 0 => by
    show nz n ≤ nz n + w * cnt (falses P.length)
    rw [AnimalLen.cnt_falses]; exact Nat.le_refl _
  | k + 1 => by
    have ih := iter_supp w P m n hm hq k
    have hs := sweep_supp w P m (iter P m n k).1 (iter P m n k).2 hm (by rw [iter_len P m n hm k, hm]) hq
    show nz (sweep P m (iter P m n k).1 (iter P m n k).2).2 ≤ nz n + w * cnt (sweep P m (iter P m n k).1 (iter P m n k).2).1
    generalize nz (sweep P m (iter P m n k).1 (iter P m n k).2).2 = F at hs ⊢
    generalize cnt (sweep P m (iter P m n k).1 (iter P m n k).2).1 = X at hs ⊢
    generalize w * cnt (iter P m n k).1 = Y at hs ih
    generalize nz (iter P m n k).2 = Z at hs ih
    have h2 : F + Y ≤ (nz n + w * X) + Y := by
      have e : nz n + Y + w * X = (nz n + w * X) + Y := by
        generalize nz n = u
        generalize w * X = v
        lib_nat
      rw [← e]; exact Nat.le_trans hs (Nat.add_le_add_right ih _)
    exact le_cancel F _ Y h2

end AnimalSupp

#print axioms AnimalSupp.ind_le
#print axioms AnimalSupp.nz_zadd
#print axioms AnimalSupp.le_cancel
#print axioms AnimalSupp.allQ
#print axioms AnimalSupp.sweep_supp
#print axioms AnimalSupp.iter_supp
