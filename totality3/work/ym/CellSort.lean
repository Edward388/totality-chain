/-
  ym/CellSort — T45, CL1-b3 (Band0, region of BandP, step 47m-13d): cells given by the value of a function.
  κ gives each point a natural number; the cell k is the list of the points of l with κ = k.
    mem_ce   the points of the cell k have the value k
    sort     **if κ < M on l, the sums over the M cells together are the sums over l**
    len      there are M cells
  This is the condition on the cells in ym/OneAv, for which the order of the points does not matter.  Finite sums over a commutative ring.  Lean 4 core only, no axioms.
-/
import ym.OneAv

namespace CellSort

open YMChain UVRec GaussSum CellLoss BoxModes

variable {R : Type} (K : DetChain.CRing R) {A : Type} (κ : A → Nat)

/-- equal numbers -/
def eqb : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => eqb a b
theorem eqb_1 : ∀ a b, eqb a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg (· + 1) (eqb_1 a b h)

/-- the points with the value k -/
def ce (k : Nat) : List A → List A
  | [] => []
  | x :: l => match eqb (κ x) k with
    | true => x :: ce k l
    | false => ce k l

theorem mem_ce (k : Nat) : ∀ (l : List A) (x : A), x ∈ ce κ k l → κ x = k
  | [], _, h => nomatch h
  | y :: l, x, h => by
    unfold ce at h
    cases e : eqb (κ y) k with
    | false =>
      rw [e] at h
      exact mem_ce k l x h
    | true =>
      rw [e] at h
      cases h with
      | head => exact eqb_1 _ _ e
      | tail _ h => exact mem_ce k l x h

/-- the cells 0, …, M - 1 -/
def cs (l : List A) : Nat → List (List A)
  | 0 => []
  | M + 1 => ce κ M l :: cs l M

theorem len (l : List A) : ∀ M, (cs κ l M).length = M
  | 0 => rfl
  | M + 1 => congrArg (· + 1) (len l M)

theorem mem_cs (l : List A) : ∀ M c, c ∈ cs κ l M → ∃ k, k < M ∧ c = ce κ k l
  | 0, _, h => nomatch h
  | M + 1, c, h => by
    cases h with
    | head => exact ⟨M, Nat.lt_succ_self M, rfl⟩
    | tail _ h =>
      obtain ⟨k, hk, e⟩ := mem_cs l M c h
      exact ⟨k, Nat.lt_succ_of_lt hk, e⟩

/-- f where the value is k, and 0 elsewhere -/
def pt (f : A → R) (k : Nat) (x : A) : R := match eqb (κ x) k with
  | true => f x
  | false => K.zero

theorem ce_sm (f : A → R) (k : Nat) : ∀ l : List A, sm K f (ce κ k l) = sm K (pt K κ f k) l
  | [] => rfl
  | x :: l => by
    show sm K f (ce κ k (x :: l)) = K.add (pt K κ f k x) (sm K (pt K κ f k) l)
    rw [← ce_sm f k l]
    exact st (eqb (κ x) k) (ce κ k l)
where
  st {x : A} : ∀ (b : Bool) (l' : List A), sm K f (match b with | true => x :: l' | false => l') = K.add (match b with | true => f x | false => K.zero) (sm K f l')
    | true, _ => rfl
    | false, l' => by
      show sm K f l' = K.add K.zero (sm K f l')
      generalize sm K f l' = y
      lib_ring

/-- the sum of the parts of one value -/
def Pt (f : A → R) (x : A) : Nat → R
  | 0 => K.zero
  | M + 1 => K.add (pt K κ f M x) (Pt f x M)

theorem eqb_n : ∀ a b, b < a → eqb a b = false
  | 0, b, h => absurd h (Nat.not_lt_zero b)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => eqb_n a b (Nat.lt_of_succ_lt_succ h)
theorem eqb_r : ∀ a, eqb a a = true
  | 0 => rfl
  | a + 1 => eqb_r a
theorem eqb_l : ∀ a b, a < b → eqb a b = false
  | a, 0, h => absurd h (Nat.not_lt_zero a)
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => eqb_l a b (Nat.lt_of_succ_lt_succ h)

theorem Pt_0 (f : A → R) (x : A) : ∀ M, M ≤ κ x → Pt K κ f x M = K.zero
  | 0, _ => rfl
  | M + 1, h => by
    show K.add (pt K κ f M x) (Pt K κ f x M) = K.zero
    rw [Pt_0 f x M (Nat.le_of_succ_le h)]
    unfold pt
    rw [eqb_n (κ x) M h]
    show K.add K.zero K.zero = K.zero
    lib_ring
theorem Pt_1 (f : A → R) (x : A) : ∀ M, κ x < M → Pt K κ f x M = f x
  | 0, h => absurd h (Nat.not_lt_zero _)
  | M + 1, h => by
    show K.add (pt K κ f M x) (Pt K κ f x M) = f x
    cases Nat.lt_or_ge (κ x) M with
    | inl g =>
      rw [Pt_1 f x M g]
      unfold pt
      rw [eqb_l (κ x) M g]
      show K.add K.zero (f x) = f x
      generalize f x = y
      lib_ring
    | inr g =>
      have e : κ x = M := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      rw [Pt_0 K κ f x M g]
      unfold pt
      rw [e, eqb_r]
      show K.add (f x) K.zero = f x
      generalize f x = y
      lib_ring

theorem li_sm (f : A → R) (l : List A) : ∀ M, sm K f (li (fun c => c) (cs κ l M)) = sm K (fun x => Pt K κ f x M) l
  | 0 => by
    show K.zero = sm K (fun _ => K.zero) l
    exact (z l).symm
  | M + 1 => by
    show sm K f (ce κ M l ++ li (fun c => c) (cs κ l M)) = sm K (fun x => K.add (pt K κ f M x) (Pt K κ f x M)) l
    rw [sm_app, ce_sm, li_sm f l M]
    exact (sm_ad K _ _ l).symm
where
  z : ∀ l : List A, sm K (fun _ => K.zero) l = K.zero
    | [] => rfl
    | _ :: l => by
      show K.add K.zero (sm K (fun _ => K.zero) l) = K.zero
      rw [z l]
      lib_ring

theorem sm_on (f g : A → R) : ∀ l : List A, (∀ x, x ∈ l → f x = g x) → sm K f l = sm K g l
  | [], _ => rfl
  | x :: l, h => by
    show K.add (f x) (sm K f l) = K.add (g x) (sm K g l)
    rw [h x (List.Mem.head _), sm_on f g l (fun y hy => h y (List.Mem.tail _ hy))]

/-- **the cells together** -/
theorem sort (l : List A) (M : Nat) (h : ∀ x, x ∈ l → κ x < M) (f : A → R) : sm K f (li (fun c => c) (cs κ l M)) = sm K f l :=
  (li_sm K κ f l M).trans (sm_on K _ _ l (fun x hx => Pt_1 K κ f x M (h x hx)))

end CellSort
#print axioms CellSort.eqb_1
#print axioms CellSort.mem_ce
#print axioms CellSort.len
#print axioms CellSort.mem_cs
#print axioms CellSort.ce_sm
#print axioms CellSort.eqb_n
#print axioms CellSort.eqb_r
#print axioms CellSort.eqb_l
#print axioms CellSort.Pt_0
#print axioms CellSort.Pt_1
#print axioms CellSort.li_sm
#print axioms CellSort.sm_on
#print axioms CellSort.sort
