/-
  ym/MirrorBsL — T45C-g5 step 6a-1: the lower time-like links bsTL H (the mirrors of the upper time-like links
  MirrorBs.bsT H) and the two-sided conjugation list bsT2 H = bsT H ++ bsTL H of the involutive time reflection
  (every time-like link conjugated).  The list is without repetition.
    ends_fst, ndp_fst   ndp (ends l) ⇒ ndp (l.map Prod.fst)
    bsTL, ndp_bsTL      the lower time-like links, without repetition
    mem_bsTL            idxL a c₁ c₂ c₃ 0 ∈ bsTL H for (a, b) ∈ tp H
    bsTL_rep            every element of bsTL H is idxL a c₁ c₂ c₃ 0 with a < H
    ndp_bsT2            bsT H ++ bsTL H is without repetition (upper and lower links are distinct)
  Lean 4 core only, no axioms.
-/
import ym.MirrorBs

namespace MirrorBsL

open TorusRefl SwapPair MirrorNd MirrorMem MirrorBs

theorem ends_fst : ∀ (l : List (Nat × Nat)) (x : Nat), x ∈ l.map Prod.fst → x ∈ ends l
  | [], _, h => nomatch h
  | p :: l, x, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (List.Mem.tail _ (ends_fst l x h'))

theorem ndp_fst : ∀ l : List (Nat × Nat), ndp (ends l) → ndp (l.map Prod.fst)
  | [], _ => trivial
  | p :: l, h => by
    have h' : ¬ p.1 ∈ p.2 :: ends l ∧ (¬ p.2 ∈ ends l ∧ ndp (ends l)) := h
    exact ⟨fun hm => h'.1 (List.Mem.tail _ (ends_fst l p.1 hm)), ndp_fst l h'.2.2⟩

/-- the lower time-like links -/
def bL3 (H c1 c2 c3 : Nat) : List Nat := (tp H).map fun q => idxL H q.1 c1 c2 c3 0
def bL2 (H c1 c2 : Nat) : List Nat := flatL ((List.range (2 * H)).map (bL3 H c1 c2))
def bL1 (H c1 : Nat) : List Nat := flatL ((List.range (2 * H)).map (bL2 H c1))

def bsTL (H : Nat) : List Nat := flatL ((List.range (2 * H)).map (bL1 H))

/-- the two-sided conjugation list -/
def bsT2 (H : Nat) : List Nat := bsT H ++ bsTL H

theorem levL_rep (H c1 c2 c3 e : Nat) (he : e ∈ bL3 H c1 c2 c3) :
    ∃ a, a < H ∧ e = idxL H a c1 c2 c3 0 := by
  obtain ⟨q, hq, eq⟩ := mem_map_inv _ e (tp H) he
  have h' := tp_mem H q hq
  exact ⟨q.1, h'.1, eq⟩

theorem map_comp_fst (H c1 c2 c3 : Nat) :
    bL3 H c1 c2 c3 = ((tp H).map Prod.fst).map (fun a => idxL H a c1 c2 c3 0) := by
  unfold bL3
  generalize tp H = l
  induction l with
  | nil => rfl
  | cons q l ih =>
    show idxL H q.1 c1 c2 c3 0 :: l.map (fun q => idxL H q.1 c1 c2 c3 0) =
      idxL H q.1 c1 c2 c3 0 :: (l.map Prod.fst).map (fun a => idxL H a c1 c2 c3 0)
    rw [ih]

theorem ndpL3 (H c1 c2 c3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) :
    ndp (bL3 H c1 c2 c3) := by
  rw [map_comp_fst]
  exact ndp_map_inj _ _ (fun x y _ _ e => (idxL_inj H x c1 c2 c3 0 y c1 c2 c3 0 h1 h2 h3 four_pos h1 h2 h3 four_pos e).1)
    (ndp_fst _ (ndp_tp H))

theorem disjL3 (H c1 c2 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (a b e : Nat) (ha : a ∈ List.range (2 * H))
    (hb : b ∈ List.range (2 * H)) (he : e ∈ bL3 H c1 c2 a) (he' : e ∈ bL3 H c1 c2 b) : a = b := by
  obtain ⟨x, _, ex⟩ := levL_rep H c1 c2 a e he
  obtain ⟨y, _, ey⟩ := levL_rep H c1 c2 b e he'
  exact (idxL_inj H x c1 c2 a 0 y c1 c2 b 0 h1 h2 (mem_range' ha) four_pos
    h1 h2 (mem_range' hb) four_pos (ex.symm.trans ey)).2.2.2.1

theorem ndpL2 (H c1 c2 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) : ndp (bL2 H c1 c2) :=
  ndp_flatN (bL3 H c1 c2) (List.range (2 * H)) (ndp_range _)
    (fun c3 h3 => ndpL3 H c1 c2 c3 h1 h2 (mem_range' h3)) (disjL3 H c1 c2 h1 h2)

theorem disjL2 (H c1 : Nat) (h1 : c1 < 2 * H) (a b e : Nat) (ha : a ∈ List.range (2 * H))
    (hb : b ∈ List.range (2 * H)) (he : e ∈ bL2 H c1 a) (he' : e ∈ bL2 H c1 b) : a = b := by
  obtain ⟨c3, h3, he3⟩ := mem_flat_nat (bL3 H c1 a) e (List.range (2 * H)) he
  obtain ⟨c3', h3', he3'⟩ := mem_flat_nat (bL3 H c1 b) e (List.range (2 * H)) he'
  obtain ⟨x, _, ex⟩ := levL_rep H c1 a c3 e he3
  obtain ⟨y, _, ey⟩ := levL_rep H c1 b c3' e he3'
  exact (idxL_inj H x c1 a c3 0 y c1 b c3' 0 h1 (mem_range' ha) (mem_range' h3) four_pos
    h1 (mem_range' hb) (mem_range' h3') four_pos (ex.symm.trans ey)).2.2.1

theorem ndpL1 (H c1 : Nat) (h1 : c1 < 2 * H) : ndp (bL1 H c1) :=
  ndp_flatN (bL2 H c1) (List.range (2 * H)) (ndp_range _)
    (fun c2 h2 => ndpL2 H c1 c2 h1 (mem_range' h2)) (disjL2 H c1 h1)

theorem disjL1 (H a b e : Nat) (ha : a ∈ List.range (2 * H))
    (hb : b ∈ List.range (2 * H)) (he : e ∈ bL1 H a) (he' : e ∈ bL1 H b) : a = b := by
  obtain ⟨c2, h2, he2⟩ := mem_flat_nat (bL2 H a) e (List.range (2 * H)) he
  obtain ⟨c2', h2', he2'⟩ := mem_flat_nat (bL2 H b) e (List.range (2 * H)) he'
  obtain ⟨c3, h3, he3⟩ := mem_flat_nat (bL3 H a c2) e (List.range (2 * H)) he2
  obtain ⟨c3', h3', he3'⟩ := mem_flat_nat (bL3 H b c2') e (List.range (2 * H)) he2'
  obtain ⟨x, _, ex⟩ := levL_rep H a c2 c3 e he3
  obtain ⟨y, _, ey⟩ := levL_rep H b c2' c3' e he3'
  exact (idxL_inj H x a c2 c3 0 y b c2' c3' 0 (mem_range' ha) (mem_range' h2) (mem_range' h3) four_pos
    (mem_range' hb) (mem_range' h2') (mem_range' h3') four_pos (ex.symm.trans ey)).2.1

/-- **the lower time-like links are without repetition** -/
theorem ndp_bsTL (H : Nat) : ndp (bsTL H) :=
  ndp_flatN (bL1 H) (List.range (2 * H)) (ndp_range _) (fun c1 h1 => ndpL1 H c1 (mem_range' h1)) (disjL1 H)

/-- **a lower time-like link is in the list** -/
theorem mem_bsTL (H a b c1 c2 c3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (hq : (a, b) ∈ tp H) :
    idxL H a c1 c2 c3 0 ∈ bsTL H :=
  mem_flat_intro _ (bL1 H) _ c1 (mem_range_of_lt h1) (mem_flat_intro _ (bL2 H c1) _ c2 (mem_range_of_lt h2)
    (mem_flat_intro _ (bL3 H c1 c2) _ c3 (mem_range_of_lt h3)
      (mem_map_intro (fun q : Nat × Nat => idxL H q.1 c1 c2 c3 0) (a, b) _ hq)))

/-- **every element is a lower time-like link** -/
theorem bsTL_rep (H e : Nat) (he : e ∈ bsTL H) :
    ∃ a c1 c2 c3, a < H ∧ c1 < 2 * H ∧ c2 < 2 * H ∧ c3 < 2 * H ∧ e = idxL H a c1 c2 c3 0 := by
  obtain ⟨c1, h1, he1⟩ := mem_flat_nat (bL1 H) e _ he
  obtain ⟨c2, h2, he2⟩ := mem_flat_nat (bL2 H c1) e _ he1
  obtain ⟨c3, h3, he3⟩ := mem_flat_nat (bL3 H c1 c2) e _ he2
  obtain ⟨a, ha, ea⟩ := levL_rep H c1 c2 c3 e he3
  exact ⟨a, c1, c2, c3, ha, mem_range' h1, mem_range' h2, mem_range' h3, ea⟩

/-- **upper and lower time-like links are distinct** -/
theorem disj_TL (H : Nat) : ∀ x, x ∈ bsT H → ¬ x ∈ bsTL H := fun x hx hx' => by
  obtain ⟨b, c1, c2, c3, hb, _, h1, h2, h3, eb⟩ := bsT_rep H x hx
  obtain ⟨a, d1, d2, d3, ha, k1, k2, k3, ea⟩ := bsTL_rep H x hx'
  have e := (idxL_inj H b c1 c2 c3 0 a d1 d2 d3 0 h1 h2 h3 four_pos k1 k2 k3 four_pos (eb.symm.trans ea)).1
  rw [e] at hb
  exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha hb)

/-- **the two-sided conjugation list is without repetition** -/
theorem ndp_bsT2 (H : Nat) : ndp (bsT2 H) :=
  ndp_app (bsT H) (bsTL H) (ndp_bsT H) (ndp_bsTL H) (disj_TL H)

end MirrorBsL

#print axioms MirrorBsL.ends_fst
#print axioms MirrorBsL.ndp_fst
#print axioms MirrorBsL.map_comp_fst
#print axioms MirrorBsL.ndpL3
#print axioms MirrorBsL.ndp_bsTL
#print axioms MirrorBsL.mem_bsTL
#print axioms MirrorBsL.bsTL_rep
#print axioms MirrorBsL.disj_TL
#print axioms MirrorBsL.ndp_bsT2
