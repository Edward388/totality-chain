/-
  ym/S2cComp — T27, cycle 32 (S2c, step 3): one growth sweep of the link-connected part of a plaquette mask.
    touch a b          the link supports of a and b meet
    sweep P m c s      walk through P: a plaquette in the mask m, not yet in c, whose links meet the current support s is added
                       to c and its links to s (s grows within the sweep)
    sweep_infl         c ≤ sweep c          (pointwise on masks)
    sweep_le           c ≤ m ⇒ sweep c ≤ m
    sweep_fix          if the sweep adds nothing, no plaquette of m \ c meets s (closure at a fixed point)
    cnt_le, cnt_lt     the number of selected plaquettes does not decrease, and increases when the sweep changes c
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.InjSum
import ym.S2cMask

namespace S2cComp

open YMChain GKS

def touch : List Nat → List Nat → Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => ((a != 0) && (b != 0)) || touch as bs

def sweep : List (List Nat) → List Bool → List Bool → List Nat → List Bool × List Nat
  | [], _, _, s => ([], s)
  | _ :: _, [], _, s => ([], s)
  | _ :: _, _ :: _, [], s => ([], s)
  | q :: P, b :: m, x :: c, s =>
    if (b && !x && touch q s) = true then
      ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
    else ((x :: (sweep P m c s).1), (sweep P m c s).2)

def leB : List Bool → List Bool → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: c, y :: d => (x = true → y = true) ∧ leB c d

def cnt : List Bool → Nat
  | [] => 0
  | x :: c => (if x = true then 1 else 0) + cnt c

theorem leB_refl : ∀ c : List Bool, leB c c
  | [] => trivial
  | _ :: c => ⟨id, leB_refl c⟩

theorem sweep_len : ∀ (P : List (List Nat)) (m c : List Bool) (s : List Nat), P.length = m.length → m.length = c.length →
    (sweep P m c s).1.length = c.length
  | [], [], [], _, _, _ => rfl
  | q :: P, b :: m, x :: c, s, h1, h2 => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = c.length := Nat.succ.inj h2
    show (if (b && !x && touch q s) = true then ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
      else ((x :: (sweep P m c s).1), (sweep P m c s).2)).1.length = (x :: c).length
    by_cases ha : (b && !x && touch q s) = true
    · rw [FiniteRecChain.ite_pos' _ _ ha]; exact congrArg Nat.succ (sweep_len P m c _ h1' h2')
    · rw [FiniteRecChain.ite_neg' _ _ ha]; exact congrArg Nat.succ (sweep_len P m c _ h1' h2')

theorem sweep_infl : ∀ (P : List (List Nat)) (m c : List Bool) (s : List Nat), P.length = m.length → m.length = c.length →
    leB c (sweep P m c s).1
  | [], [], [], _, _, _ => trivial
  | q :: P, b :: m, x :: c, s, h1, h2 => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = c.length := Nat.succ.inj h2
    show leB (x :: c) (if (b && !x && touch q s) = true then ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
      else ((x :: (sweep P m c s).1), (sweep P m c s).2)).1
    by_cases ha : (b && !x && touch q s) = true
    · rw [FiniteRecChain.ite_pos' _ _ ha]; exact ⟨fun _ => rfl, sweep_infl P m c _ h1' h2'⟩
    · rw [FiniteRecChain.ite_neg' _ _ ha]; exact ⟨id, sweep_infl P m c _ h1' h2'⟩

theorem and3 (b x t : Bool) (h : (b && !x && t) = true) : b = true ∧ x = false ∧ t = true := by
  cases b <;> cases x <;> cases t <;> first | exact absurd h (fun e => Bool.noConfusion e) | exact ⟨rfl, rfl, rfl⟩

theorem sweep_le : ∀ (P : List (List Nat)) (m c : List Bool) (s : List Nat), P.length = m.length → m.length = c.length →
    leB c m → leB (sweep P m c s).1 m
  | [], [], [], _, _, _, _ => trivial
  | q :: P, b :: m, x :: c, s, h1, h2, hc => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = c.length := Nat.succ.inj h2
    show leB (if (b && !x && touch q s) = true then ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
      else ((x :: (sweep P m c s).1), (sweep P m c s).2)).1 (b :: m)
    by_cases ha : (b && !x && touch q s) = true
    · rw [FiniteRecChain.ite_pos' _ _ ha]; exact ⟨fun _ => (and3 b x _ ha).1, sweep_le P m c _ h1' h2' hc.2⟩
    · rw [FiniteRecChain.ite_neg' _ _ ha]; exact ⟨hc.1, sweep_le P m c _ h1' h2' hc.2⟩


def closedM : List (List Nat) → List Bool → List Bool → List Nat → Prop
  | [], _, _, _ => True
  | _ :: _, [], _, _ => True
  | _ :: _, _ :: _, [], _ => True
  | q :: P, b :: m, x :: c, s => ((b && !x) = true → touch q s = false) ∧ closedM P m c s

theorem and2 (b x t : Bool) (h : (b && !x) = true) (ht : ¬ (b && !x && t) = true) : t = false := by
  cases b <;> cases x <;> cases t <;> first | exact absurd h (fun e => Bool.noConfusion e) | rfl | exact absurd rfl ht

/-- **At a fixed point of the sweep, no plaquette of m \ c meets the support.** -/
theorem sweep_fix : ∀ (P : List (List Nat)) (m c : List Bool) (s : List Nat), P.length = m.length → m.length = c.length →
    (sweep P m c s).1 = c → closedM P m c s
  | [], [], [], _, _, _, _ => trivial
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
    · have e : (sweep (q :: P) (b :: m) (x :: c) s).1 = x :: (sweep P m c s).1 := by
        show (if (b && !x && touch q s) = true then ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
          else ((x :: (sweep P m c s).1), (sweep P m c s).2)).1 = _
        rw [FiniteRecChain.ite_neg' _ _ ha]
      rw [e] at hf
      exact ⟨fun hb => and2 b x _ hb ha, sweep_fix P m c s h1' h2' (List.cons.inj hf).2⟩

theorem cnt_le : ∀ c d : List Bool, leB c d → cnt c ≤ cnt d
  | [], [], _ => Nat.le_refl 0
  | x :: c, y :: d, h => by
    show (if x = true then 1 else 0) + cnt c ≤ (if y = true then 1 else 0) + cnt d
    have ih := cnt_le c d h.2
    by_cases hx : x = true
    · rw [FiniteRecChain.ite_pos' _ _ hx, FiniteRecChain.ite_pos' _ _ (h.1 hx)]; exact Nat.add_le_add_left ih 1
    · rw [FiniteRecChain.ite_neg' _ _ hx]
      exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans ih (Nat.le_add_left _ _))

theorem cnt_lt : ∀ c d : List Bool, leB c d → c ≠ d → cnt c < cnt d
  | [], [], _, hne => absurd rfl hne
  | x :: c, y :: d, h, hne => by
    show (if x = true then 1 else 0) + cnt c < (if y = true then 1 else 0) + cnt d
    by_cases hxy : x = y
    · have hcd : c ≠ d := fun e => hne (by rw [hxy, e])
      have ih := cnt_lt c d h.2 hcd
      rw [hxy]; exact Nat.add_lt_add_left ih _
    · -- x ≠ y and x → y: x = false, y = true
      have hx : x = false := by
        cases x with
        | false => rfl
        | true => exact absurd (h.1 rfl).symm hxy
      have hy : y = true := by
        cases y with
        | true => rfl
        | false => rw [hx] at hxy; exact absurd rfl hxy
      rw [hx, hy, FiniteRecChain.ite_neg' _ _ (fun e => Bool.noConfusion e), FiniteRecChain.ite_pos' _ _ rfl]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (cnt_le c d h.2)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq (Nat.add_comm (cnt d) 1)))

end S2cComp
#print axioms S2cComp.touch
#print axioms S2cComp.sweep
#print axioms S2cComp.leB
#print axioms S2cComp.cnt
#print axioms S2cComp.leB_refl
#print axioms S2cComp.sweep_len
#print axioms S2cComp.sweep_infl
#print axioms S2cComp.and3
#print axioms S2cComp.sweep_le
#print axioms S2cComp.closedM
#print axioms S2cComp.and2
#print axioms S2cComp.sweep_fix
#print axioms S2cComp.cnt_le
#print axioms S2cComp.cnt_lt
