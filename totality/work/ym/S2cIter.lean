/-
  ym/S2cIter — T27, cycle 33 (S2c, step 4): iterating the growth sweep until it stops.
    falses k          the empty mask;  cnt_falses, leB_falses
    sweep_s           if the sweep adds nothing, the support is unchanged
    iter P m n k      k sweeps from the empty selection and the loop support n
    stab              for every k: the sweep is fixed at step k, or k + 1 plaquettes are selected after k + 1 sweeps
    comp_closed       after |P| sweeps the selection is closed: no plaquette of m outside it meets its support
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.S2cComp

namespace S2cIter

open YMChain GKS S2cComp

def falses : Nat → List Bool
  | 0 => []
  | k + 1 => false :: falses k

theorem len_falses : ∀ k, (falses k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_falses k)

theorem cnt_le_len : ∀ c : List Bool, cnt c ≤ c.length
  | [] => Nat.le_refl 0
  | x :: c => by
    show (if x = true then 1 else 0) + cnt c ≤ c.length + 1
    have ih := cnt_le_len c
    by_cases hx : x = true
    · rw [FiniteRecChain.ite_pos' _ _ hx, Nat.add_comm]; exact Nat.succ_le_succ ih
    · rw [FiniteRecChain.ite_neg' _ _ hx, Nat.zero_add]; exact Nat.le_trans ih (Nat.le_succ _)

theorem leB_falses : ∀ m : List Bool, leB (falses m.length) m
  | [] => trivial
  | _ :: m => ⟨fun h => Bool.noConfusion h, leB_falses m⟩

theorem sweep_s : ∀ (P : List (List Nat)) (m c : List Bool) (s : List Nat), P.length = m.length → m.length = c.length →
    (sweep P m c s).1 = c → (sweep P m c s).2 = s
  | [], [], [], _, _, _, _ => rfl
  | q :: P, b :: m, x :: c, s, h1, h2, hf => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = c.length := Nat.succ.inj h2
    by_cases ha : (b && !x && touch q s) = true
    · exfalso
      have e : (sweep (q :: P) (b :: m) (x :: c) s).1 = true :: (sweep P m c (zadd s q)).1 := by
        show (if (b && !x && touch q s) = true then ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
          else ((x :: (sweep P m c s).1), (sweep P m c s).2)).1 = _
        rw [FiniteRecChain.ite_pos' _ _ ha]
      rw [e] at hf
      have hx : x = true := (List.cons.inj hf).1.symm
      rw [hx] at ha
      exact absurd ha (by cases b <;> exact fun e => Bool.noConfusion e)
    · have e : sweep (q :: P) (b :: m) (x :: c) s = ((x :: (sweep P m c s).1), (sweep P m c s).2) := by
        show (if (b && !x && touch q s) = true then ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
          else ((x :: (sweep P m c s).1), (sweep P m c s).2)) = _
        rw [FiniteRecChain.ite_neg' _ _ ha]
      rw [e] at hf ⊢
      exact sweep_s P m c s h1' h2' (List.cons.inj hf).2

def iter (P : List (List Nat)) (m : List Bool) (n : List Nat) : Nat → List Bool × List Nat
  | 0 => (falses P.length, n)
  | k + 1 => sweep P m (iter P m n k).1 (iter P m n k).2

theorem iter_len (P : List (List Nat)) (m : List Bool) (n : List Nat) (hm : P.length = m.length) : ∀ k, (iter P m n k).1.length = P.length
  | 0 => len_falses _
  | k + 1 => by
    show (sweep P m (iter P m n k).1 (iter P m n k).2).1.length = P.length
    rw [sweep_len P m _ _ hm (by rw [← hm, iter_len P m n hm k])]; exact iter_len P m n hm k

def fixedAt (P : List (List Nat)) (m : List Bool) (n : List Nat) (k : Nat) : Prop := (iter P m n (k + 1)).1 = (iter P m n k).1

theorem stab (P : List (List Nat)) (m : List Bool) (n : List Nat) (hm : P.length = m.length) :
    ∀ k, fixedAt P m n k ∨ k + 1 ≤ cnt (iter P m n (k + 1)).1
  | 0 => by
    by_cases h : (iter P m n (0 + 1)).1 = (iter P m n 0).1
    · exact Or.inl h
    · refine Or.inr ?_
      have hl : m.length = (iter P m n 0).1.length := by rw [← hm, iter_len P m n hm 0]
      have := cnt_lt _ _ (sweep_infl P m (iter P m n 0).1 (iter P m n 0).2 hm hl) (fun e => h e.symm)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
  | k + 1 => by
    have hl : ∀ j, m.length = (iter P m n j).1.length := fun j => by rw [← hm, iter_len P m n hm j]
    rcases stab P m n hm k with hk | hk
    · refine Or.inl ?_
      have hs := sweep_s P m (iter P m n k).1 (iter P m n k).2 hm (hl k) hk
      have e : iter P m n (k + 1) = iter P m n k := Prod.ext hk hs
      show (sweep P m (iter P m n (k + 1)).1 (iter P m n (k + 1)).2).1 = (iter P m n (k + 1)).1
      rw [e]; exact hk
    · by_cases h : (iter P m n (k + 1 + 1)).1 = (iter P m n (k + 1)).1
      · exact Or.inl h
      · refine Or.inr ?_
        have := cnt_lt _ _ (sweep_infl P m (iter P m n (k + 1)).1 (iter P m n (k + 1)).2 hm (hl (k + 1))) (fun e => h e.symm)
        exact Nat.lt_of_le_of_lt hk this

/-- **After |P| sweeps the selection is closed.** -/
theorem comp_closed (P : List (List Nat)) (m : List Bool) (n : List Nat) (hm : P.length = m.length) :
    closedM P m (iter P m n P.length).1 (iter P m n P.length).2 := by
  have hl : m.length = (iter P m n P.length).1.length := by rw [← hm, iter_len P m n hm P.length]
  rcases stab P m n hm P.length with h | h
  · exact sweep_fix P m _ _ hm hl h
  · exfalso
    have := Nat.le_trans h (cnt_le_len _)
    rw [iter_len P m n hm] at this
    exact Nat.lt_irrefl _ this

end S2cIter

#print axioms S2cIter.falses
#print axioms S2cIter.len_falses
#print axioms S2cIter.cnt_le_len
#print axioms S2cIter.leB_falses
#print axioms S2cIter.sweep_s
#print axioms S2cIter.iter
#print axioms S2cIter.iter_len
#print axioms S2cIter.fixedAt
#print axioms S2cIter.stab
#print axioms S2cIter.comp_closed
