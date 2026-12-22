/-
  lib/acc/AccSurjCount.lean — T46 shared library, P vs NP cell 5' (round 226, route (ii): the counting step of
  Smolensky's theorem): a surjection count without choice. If every vector of a duplicate-free list X of Nat lists
  is the image h y of some y in Y, then |X| ≤ |Y| (surj_count; induction on Y, removing h y from X with a Boolean
  list equality). The list allV m of all residue vectors in {0,1,2}^m is duplicate-free of length 3^m (len_allV,
  nd_allV). With the parity split this bounds the agreement set: 3^|S| ≤ (number of reduced polynomials).
    leq, leq_eq, leq_refl, ers, Nd, mem_ers_sub, mem_ers, nd_ers, len_ers, surj_count, lenA, memA_or, nd_app,
    mem_cons_map, nd_map, allV, len_map', len_allV, nd_allV, pow3_pos, pow3_le
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYSplit

namespace LibAccSurjCount

def leq : List Nat → List Nat → Bool
  | [], [] => true
  | a :: u, b :: v => Nat.beq a b && leq u v
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem leq_eq : ∀ u v : List Nat, leq u v = true → u = v
  | [], [], _ => rfl
  | a :: u, b :: v, h => by
    have h' : (Nat.beq a b && leq u v) = true := h
    match e1 : Nat.beq a b, e2 : leq u v with
    | true, true => rw [Nat.eq_of_beq_eq_true e1, leq_eq u v e2]
    | true, false => rw [e1, e2] at h'; exact Bool.noConfusion h'
    | false, _ => rw [e1] at h'; exact Bool.noConfusion h'
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

theorem beqr : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beqr n

theorem leq_refl : ∀ u : List Nat, leq u u = true
  | [] => rfl
  | a :: u => by
    show (Nat.beq a a && leq u u) = true
    rw [beqr a, leq_refl u]; rfl

def ers (w : List Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | v :: X => match leq v w with
    | true => X
    | false => v :: ers w X

def Nd : List (List Nat) → Prop
  | [] => True
  | v :: X => (v ∈ X → False) ∧ Nd X

theorem mem_ers_sub (w : List Nat) : ∀ (X : List (List Nat)) (u : List Nat), u ∈ ers w X → u ∈ X
  | [], _, h => nomatch h
  | v :: X, u, h => by
    unfold ers at h
    match e : leq v w, h with
    | true, h => exact List.Mem.tail _ h
    | false, h =>
      match h with
      | List.Mem.head _ => exact List.Mem.head _
      | List.Mem.tail _ h' => exact List.Mem.tail _ (mem_ers_sub w X u h')

theorem mem_ers (w : List Nat) : ∀ (X : List (List Nat)), Nd X → ∀ u, u ∈ ers w X → u ≠ w
  | [], _, _, h => nomatch h
  | v :: X, hn, u, h => by
    unfold ers at h
    match e : leq v w, h with
    | true, h =>
      have ev : v = w := leq_eq v w e
      intro uw
      rw [uw, ← ev] at h
      exact hn.1 h
    | false, h =>
      match h with
      | List.Mem.head _ =>
        intro uw
        rw [uw, leq_refl] at e
        exact Bool.noConfusion e
      | List.Mem.tail _ h' => exact mem_ers w X hn.2 u h'

theorem nd_ers (w : List Nat) : ∀ (X : List (List Nat)), Nd X → Nd (ers w X)
  | [], _ => trivial
  | v :: X, hn => by
    unfold ers
    match leq v w with
    | true => exact hn.2
    | false => exact ⟨fun h => hn.1 (mem_ers_sub w X v h), nd_ers w X hn.2⟩

theorem len_ers (w : List Nat) : ∀ (X : List (List Nat)), X.length ≤ (ers w X).length + 1
  | [] => Nat.zero_le _
  | v :: X => by
    unfold ers
    match leq v w with
    | true => exact Nat.le_refl _
    | false => exact Nat.succ_le_succ (len_ers w X)

theorem mem_cons_or {α : Type} {a b : α} {l : List α} (h : a ∈ b :: l) : a = b ∨ a ∈ l :=
  match h with
  | List.Mem.head _ => Or.inl rfl
  | List.Mem.tail _ h => Or.inr h

/-- **Surjection count.** -/
theorem surj_count {α : Type} (h : α → List Nat) : ∀ (Y : List α) (X : List (List Nat)), Nd X →
    (∀ v, v ∈ X → ∃ y, y ∈ Y ∧ h y = v) → X.length ≤ Y.length
  | [], [], _, _ => Nat.le_refl 0
  | [], v :: _, _, hs => match hs v (List.Mem.head _) with
    | ⟨_, hy, _⟩ => nomatch hy
  | y :: Y, X, hn, hs => by
    have ih := surj_count h Y (ers (h y) X) (nd_ers (h y) X hn) (fun v hv => by
      obtain ⟨y', hy', e⟩ := hs v (mem_ers_sub (h y) X v hv)
      match mem_cons_or hy' with
      | Or.inl ey => exact absurd (show v = h y by rw [← ey]; exact e.symm) (mem_ers (h y) X hn v hv)
      | Or.inr hy'' => exact ⟨y', hy'', e⟩)
    exact Nat.le_trans (len_ers (h y) X) (Nat.succ_le_succ ih)

theorem lenA : ∀ (A B : List (List Nat)), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [lenA A B, Nat.succ_add]

theorem memA_or : ∀ (A B : List (List Nat)) (u : List Nat), u ∈ A ++ B → u ∈ A ∨ u ∈ B
  | [], _, _, h => Or.inr h
  | _ :: _, _, _, List.Mem.head _ => Or.inl (List.Mem.head _)
  | _ :: A, B, u, List.Mem.tail _ h => match memA_or A B u h with
    | Or.inl h1 => Or.inl (List.Mem.tail _ h1)
    | Or.inr h2 => Or.inr h2

theorem nd_app : ∀ (A B : List (List Nat)), Nd A → Nd B → (∀ u, u ∈ A → u ∈ B → False) → Nd (A ++ B)
  | [], _, _, hB, _ => hB
  | v :: A, B, hA, hB, hd => ⟨fun h => match memA_or A B v h with
      | Or.inl h1 => hA.1 h1
      | Or.inr h2 => hd v (List.Mem.head _) h2,
    nd_app A B hA.2 hB (fun u hu hb => hd u (List.Mem.tail _ hu) hb)⟩

theorem mem_cons_map (c : Nat) : ∀ (A : List (List Nat)) (u : List Nat), u ∈ A.map (fun v => c :: v) →
    ∃ v, v ∈ A ∧ u = c :: v
  | [], _, h => nomatch h
  | v :: _, _, List.Mem.head _ => ⟨v, List.Mem.head _, rfl⟩
  | _ :: A, u, List.Mem.tail _ h => match mem_cons_map c A u h with
    | ⟨v', h1, h2⟩ => ⟨v', List.Mem.tail _ h1, h2⟩

theorem cons_inj' {a b : Nat} {u v : List Nat} (h : a :: u = b :: v) : a = b ∧ u = v :=
  ⟨congrArg (fun l => List.headD l a) h, congrArg List.tail h⟩

theorem nd_map (c : Nat) : ∀ (A : List (List Nat)), Nd A → Nd (A.map (fun v => c :: v))
  | [], _ => trivial
  | _ :: A, hA => ⟨fun h => match mem_cons_map c A _ h with
      | ⟨_, h1, h2⟩ => hA.1 ((cons_inj' h2).2 ▸ h1), nd_map c A hA.2⟩

/-- all residue vectors in {0,1,2}^m. -/
def allV : Nat → List (List Nat)
  | 0 => [[]]
  | m + 1 => (allV m).map (fun v => 0 :: v) ++ ((allV m).map (fun v => 1 :: v) ++ (allV m).map (fun v => 2 :: v))

theorem len_map' (c : Nat) : ∀ (A : List (List Nat)), (A.map (fun v => c :: v)).length = A.length
  | [] => rfl
  | _ :: A => congrArg Nat.succ (len_map' c A)

theorem len_allV : ∀ m, (allV m).length = 3 ^ m
  | 0 => rfl
  | m + 1 => by
    show ((allV m).map (fun v => 0 :: v) ++ ((allV m).map (fun v => 1 :: v) ++ (allV m).map (fun v => 2 :: v))).length
      = 3 ^ m * 3
    rw [lenA, lenA, len_map', len_map', len_map', len_allV m]
    generalize 3 ^ m = t; lib_nat

theorem head_ne {a b : Nat} (hab : a ≠ b) (A B : List (List Nat)) :
    ∀ u, u ∈ A.map (fun v => a :: v) → u ∈ B.map (fun v => b :: v) → False := by
  intro u h1 h2
  obtain ⟨v1, _, e1⟩ := mem_cons_map a A u h1
  obtain ⟨v2, _, e2⟩ := mem_cons_map b B u h2
  exact hab (cons_inj' (e1.symm.trans e2)).1

theorem nd_allV : ∀ m, Nd (allV m)
  | 0 => ⟨(fun h => nomatch h), trivial⟩
  | m + 1 => by
    have h := nd_allV m
    refine nd_app _ _ (nd_map 0 _ h) (nd_app _ _ (nd_map 1 _ h) (nd_map 2 _ h)
      (head_ne (by decide : (1 : Nat) ≠ 2) _ _)) ?_
    intro u h1 h2
    match memA_or _ _ u h2 with
    | Or.inl h3 => exact head_ne (by decide : (0 : Nat) ≠ 1) _ _ u h1 h3
    | Or.inr h3 => exact head_ne (by decide : (0 : Nat) ≠ 2) _ _ u h1 h3

theorem pow3_pos : ∀ a : Nat, 1 ≤ 3 ^ a
  | 0 => Nat.le_refl 1
  | a + 1 => Nat.le_trans (pow3_pos a) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by decide : 1 ≤ 3)))

theorem pow3_le : ∀ a b : Nat, 3 ^ a ≤ 3 ^ b → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | a + 1, 0, h => absurd h (Nat.not_le_of_gt (by
      show 1 < 3 ^ a * 3
      have : 1 ≤ 3 ^ a := pow3_pos a
      exact Nat.lt_of_lt_of_le (by decide : 1 < 3) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul 3).symm) (Nat.mul_le_mul_right 3 this))))
  | a + 1, b + 1, h => Nat.succ_le_succ (pow3_le a b (Nat.le_of_mul_le_mul_right h (by decide : 0 < 3)))

end LibAccSurjCount

#print axioms LibAccSurjCount.leq_eq
#print axioms LibAccSurjCount.beqr
#print axioms LibAccSurjCount.leq_refl
#print axioms LibAccSurjCount.mem_ers_sub
#print axioms LibAccSurjCount.mem_ers
#print axioms LibAccSurjCount.nd_ers
#print axioms LibAccSurjCount.len_ers
#print axioms LibAccSurjCount.mem_cons_or
#print axioms LibAccSurjCount.surj_count
#print axioms LibAccSurjCount.lenA
#print axioms LibAccSurjCount.memA_or
#print axioms LibAccSurjCount.nd_app
#print axioms LibAccSurjCount.mem_cons_map
#print axioms LibAccSurjCount.cons_inj'
#print axioms LibAccSurjCount.nd_map
#print axioms LibAccSurjCount.len_map'
#print axioms LibAccSurjCount.len_allV
#print axioms LibAccSurjCount.head_ne
#print axioms LibAccSurjCount.nd_allV
#print axioms LibAccSurjCount.pow3_pos
#print axioms LibAccSurjCount.pow3_le
