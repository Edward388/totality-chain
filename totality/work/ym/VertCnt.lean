/-
  ym/VertCnt — T27, cycle 67 (link degree, step 2): the vertex enumeration lists every vertex at most once.
    lbeq            Boolean equality of coordinate lists (lbeq_eq, lbeq_refl)
    cnt_upto1       #{y ∈ [0, n) : y = b} ≤ 1
    cnt_verts       #{v ∈ verts n k : v = u} ≤ 1
    cnt_unique      a predicate true on at most one value counts ≤ 1 on a list listing each value at most once
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.DegIdx

namespace VertCnt

open YMChain LatList LoopCert PlaqDot S2cFinal AnimalSum

def lbeq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: u, b :: v => (a == b) && lbeq u v

theorem lbeq_eq : ∀ u v : List Nat, lbeq u v = true → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (fun c => Bool.noConfusion c)
  | _ :: _, [], h => absurd h (fun c => Bool.noConfusion c)
  | a :: u, b :: v, h => by
    rw [Box3Area.beq_nat a b (AnimalTouch.and_l _ _ h), lbeq_eq u v (AnimalTouch.and_r _ _ h)]

theorem lbeq_refl : ∀ u : List Nat, lbeq u u = true
  | [] => rfl
  | a :: u => by show ((a == a) && lbeq u u) = true; rw [SparseDot.beq_self, lbeq_refl u]; rfl

theorem lbeq_cons (x : Nat) (u : List Nat) : ∀ w : List Nat, lbeq (x :: u) w = true → ∃ y w', w = y :: w' ∧ x = y ∧ lbeq u w' = true
  | [], h => absurd h (fun c => Bool.noConfusion c)
  | y :: w', h => ⟨y, w', rfl, Box3Area.beq_nat _ _ (AnimalTouch.and_l _ _ h), AnimalTouch.and_r _ _ h⟩

theorem cntL_append' {A : Type} (p : A → Bool) (a b : List A) : cntL p (a ++ b) = cntL p a + cntL p b := cntL_append p a b

theorem cnt_bind {A : Type} (p : A → Bool) (F : Nat → List A) : ∀ l : List Nat,
    cntL p (bindL l F) = sumL (fun i => cntL p (F i)) l
  | [] => rfl
  | i :: l => by
    show cntL p (F i ++ bindL l F) = cntL p (F i) + sumL (fun i => cntL p (F i)) l
    rw [cntL_append, cnt_bind p F l]

theorem cnt_upto1 (b n : Nat) : cntL (fun y => y == b) (upto n) ≤ 1 := cnt_upto_le b n

theorem cnt_verts (n : Nat) : ∀ (k : Nat) (u : List Nat), cntL (fun v => lbeq v u) (verts n k) ≤ 1
  | 0, u => by
    show (if lbeq [] u = true then 1 else 0) + 0 ≤ 1
    cases lbeq [] u <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
  | k + 1, u => by
    show cntL (fun v => lbeq v u) (bindL (upto n) (fun x => (verts n k).map (fun v => x :: v))) ≤ 1
    rw [cnt_bind]
    cases u with
    | nil =>
      have z : ∀ x, cntL (fun v => lbeq v []) ((verts n k).map (fun v => x :: v)) = 0 := fun x => by
        rw [cntL_map]; exact cntL_false _ (fun _ => rfl) _
      refine Nat.le_trans (sumL_mono_mem _ (fun _ => 0) _ (fun x _ => Nat.le_of_eq (z x))) ?_
      rw [sumL_zero]; exact Nat.zero_le 1
    | cons y u' =>
      have hx : ∀ x, cntL (fun v => lbeq v (y :: u')) ((verts n k).map (fun v => x :: v)) ≤ (if (x == y) = true then 1 else 0) := by
        intro x
        rw [cntL_map]
        show cntL (fun v => (x == y) && lbeq v u') (verts n k) ≤ _
        cases hxy : (x == y)
        · exact Nat.le_of_eq (cntL_false _ (fun _ => rfl) _)
        · exact cnt_verts n k u'
      refine Nat.le_trans (sumL_mono_mem _ _ _ (fun x _ => hx x)) ?_
      rw [sumL_ind]
      exact cnt_upto1 y n
where
  sumL_zero : ∀ l : List Nat, sumL (fun _ => 0) l = 0
    | [] => rfl
    | _ :: l => by show 0 + sumL (fun _ => 0) l = 0; rw [sumL_zero l]

/-- **A predicate true on at most one value counts ≤ 1 on a list listing each value at most once.** -/
theorem cnt_unique (p : List Nat → Bool) : ∀ l : List (List Nat), (∀ u, cntL (fun v => lbeq v u) l ≤ 1) →
    (∀ a b, memL a l → memL b l → p a = true → p b = true → a = b) → cntL p l ≤ 1
  | [], _, _ => Nat.zero_le 1
  | x :: l, hd, hu => by
    show (if p x = true then 1 else 0) + cntL p l ≤ 1
    by_cases hp : p x = true
    · rw [FiniteRecChain.ite_pos' _ _ hp]
      have hx : cntL (fun v => lbeq v x) l = 0 := by
        have := hd x
        have e : cntL (fun v => lbeq v x) (x :: l) = 1 + cntL (fun v => lbeq v x) l := by
          show (if lbeq x x = true then 1 else 0) + _ = _
          rw [lbeq_refl]; rfl
        rw [e] at this
        exact Nat.le_antisymm (AnimalSupp.le_cancel _ 0 1 (by rw [Nat.add_comm]; exact this)) (Nat.zero_le _)
      have : cntL p l ≤ cntL (fun v => lbeq v x) l := cntL_mono_mem _ _ l (fun b hb hpb => by
        rw [hu x b (Or.inl rfl) (Or.inr hb) hp hpb]; exact lbeq_refl b)
      rw [hx] at this
      rw [Nat.le_zero.mp this]; exact Nat.le_refl 1
    · rw [FiniteRecChain.ite_neg' _ _ hp, Nat.zero_add]
      refine cnt_unique p l (fun u => ?_) (fun a b ha hb => hu a b (Or.inr ha) (Or.inr hb))
      have := hd u
      exact Nat.le_trans (Nat.le_add_left _ _) this

end VertCnt

#print axioms VertCnt.lbeq
#print axioms VertCnt.lbeq_eq
#print axioms VertCnt.lbeq_refl
#print axioms VertCnt.lbeq_cons
#print axioms VertCnt.cntL_append'
#print axioms VertCnt.cnt_bind
#print axioms VertCnt.cnt_upto1
#print axioms VertCnt.cnt_verts
#print axioms VertCnt.cnt_unique
