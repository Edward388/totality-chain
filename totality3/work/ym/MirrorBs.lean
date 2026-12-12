/-
  ym/MirrorBs — T45C-g7d step 1d: the conjugated links of the torus time reflection: the upper time-like links
  bsT H (the mirrors of the lower time-like links).  The list is without repetition, so each of its links is
  conjugated exactly once (the hypothesis of ThetaEv.ev_link_star), and no other link is in it.
    ndp_snd        ndp (ends l) ⇒ ndp (l.map Prod.snd)
    elem_split     x ∈ l, ndp l ⇒ l = l₁ ++ x :: l₂ with x ∉ l₁, l₂
    bsT, ndp_bsT   the upper time-like links, without repetition
    mem_bsT        idxL b c₁ c₂ c₃ 0 ∈ bsT H for (a, b) ∈ tp H
    bsT_rep        every element of bsT H is idxL b c₁ c₂ c₃ 0 with H ≤ b < 2H
  Lean 4 core only, no axioms.
-/
import ym.MirrorNd
import ym.MirrorMem

namespace MirrorBs

open TorusRefl SwapPair MirrorNd MirrorMem

theorem ends_snd : ∀ (l : List (Nat × Nat)) (x : Nat), x ∈ l.map Prod.snd → x ∈ ends l
  | [], _, h => nomatch h
  | p :: l, x, h => by
    cases h with
    | head => exact List.Mem.tail _ (List.Mem.head _)
    | tail _ h' => exact List.Mem.tail _ (List.Mem.tail _ (ends_snd l x h'))

theorem ndp_snd : ∀ l : List (Nat × Nat), ndp (ends l) → ndp (l.map Prod.snd)
  | [], _ => trivial
  | p :: l, h => by
    have h' : ¬ p.1 ∈ p.2 :: ends l ∧ (¬ p.2 ∈ ends l ∧ ndp (ends l)) := h
    exact ⟨fun hm => h'.2.1 (ends_snd l p.2 hm), ndp_snd l h'.2.2⟩

/-- **an element of a list without repetition splits it** -/
theorem elem_split (x : Nat) : ∀ l : List Nat, x ∈ l → ndp l →
    ∃ l₁ l₂, l = l₁ ++ x :: l₂ ∧ (∀ b, b ∈ l₁ → b ≠ x) ∧ (∀ b, b ∈ l₂ → b ≠ x)
  | [], h, _ => nomatch h
  | y :: l, h, hn => by
    have hn' : ¬ y ∈ l ∧ ndp l := hn
    cases h with
    | head => exact ⟨[], l, rfl, (fun _ hb => nomatch hb), fun b hb e => hn'.1 (e ▸ hb)⟩
    | tail _ h' =>
      obtain ⟨l₁, l₂, e, h₁, h₂⟩ := elem_split x l h' hn'.2
      refine ⟨y :: l₁, l₂, by rw [e]; rfl, fun b hb => ?_, h₂⟩
      cases hb with
      | head => exact fun e' => hn'.1 (e' ▸ h')
      | tail _ hb' => exact h₁ b hb'

/-- the upper time-like links -/
def bT3 (H c1 c2 c3 : Nat) : List Nat := (tp H).map fun q => idxL H q.2 c1 c2 c3 0
def bT2 (H c1 c2 : Nat) : List Nat := flatL ((List.range (2 * H)).map (bT3 H c1 c2))
def bT1 (H c1 : Nat) : List Nat := flatL ((List.range (2 * H)).map (bT2 H c1))

def bsT (H : Nat) : List Nat := flatL ((List.range (2 * H)).map (bT1 H))

theorem mem_flat_nat (f : Nat → List Nat) (e : Nat) : ∀ L : List Nat, e ∈ flatL (L.map f) → ∃ y, y ∈ L ∧ e ∈ f y
  | [], h => nomatch h
  | x :: L, h => by
    cases mem_app_or e (f x) _ h with
    | inl h1 => exact ⟨x, List.Mem.head _, h1⟩
    | inr h2 =>
      obtain ⟨y, hy, he⟩ := mem_flat_nat f e L h2
      exact ⟨y, List.Mem.tail _ hy, he⟩

theorem ndp_flatN (f : Nat → List Nat) : ∀ L : List Nat, ndp L → (∀ x, x ∈ L → ndp (f x)) →
    (∀ x y e, x ∈ L → y ∈ L → e ∈ f x → e ∈ f y → x = y) → ndp (flatL (L.map f))
  | [], _, _, _ => trivial
  | x :: L, hL, hf, hd => by
    have hL' : ¬ x ∈ L ∧ ndp L := hL
    refine ndp_app (f x) _ (hf x (List.Mem.head _))
      (ndp_flatN f L hL'.2 (fun y hy => hf y (List.Mem.tail _ hy))
        (fun a b e ha hb => hd a b e (List.Mem.tail _ ha) (List.Mem.tail _ hb))) (fun e he he' => ?_)
    obtain ⟨y, hy, hey⟩ := mem_flat_nat f e L he'
    have exy := hd x y e (List.Mem.head _) (List.Mem.tail _ hy) he hey
    rw [← exy] at hy
    exact hL'.1 hy

theorem tp_snd_lt (H b : Nat) (h : b ∈ (tp H).map Prod.snd) : H ≤ b ∧ b < 2 * H := by
  obtain ⟨q, hq, e⟩ := mem_map_inv Prod.snd b (tp H) h
  have h' := tp_mem H q hq
  rw [e]; exact ⟨h'.2.1, h'.2.2.1⟩

theorem lev_rep (H c1 c2 c3 e : Nat) (he : e ∈ bT3 H c1 c2 c3) :
    ∃ b, H ≤ b ∧ b < 2 * H ∧ e = idxL H b c1 c2 c3 0 := by
  obtain ⟨q, hq, eq⟩ := mem_map_inv _ e (tp H) he
  have h' := tp_mem H q hq
  exact ⟨q.2, h'.2.1, h'.2.2.1, eq⟩

theorem map_comp_snd (H c1 c2 c3 : Nat) :
    bT3 H c1 c2 c3 = ((tp H).map Prod.snd).map (fun b => idxL H b c1 c2 c3 0) := by
  unfold bT3
  generalize tp H = l
  induction l with
  | nil => rfl
  | cons q l ih =>
    show idxL H q.2 c1 c2 c3 0 :: l.map (fun q => idxL H q.2 c1 c2 c3 0) =
      idxL H q.2 c1 c2 c3 0 :: (l.map Prod.snd).map (fun b => idxL H b c1 c2 c3 0)
    rw [ih]

theorem four_pos : 0 < 4 := Nat.succ_pos 3

theorem ndp_lev3 (H c1 c2 c3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) :
    ndp (bT3 H c1 c2 c3) := by
  rw [map_comp_snd]
  exact ndp_map_inj _ _ (fun x y _ _ e => (idxL_inj H x c1 c2 c3 0 y c1 c2 c3 0 h1 h2 h3 four_pos h1 h2 h3 four_pos e).1)
    (ndp_snd _ (ndp_tp H))

theorem disj3 (H c1 c2 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (a b e : Nat) (ha : a ∈ List.range (2 * H))
    (hb : b ∈ List.range (2 * H)) (he : e ∈ bT3 H c1 c2 a) (he' : e ∈ bT3 H c1 c2 b) : a = b := by
  obtain ⟨x, _, _, ex⟩ := lev_rep H c1 c2 a e he
  obtain ⟨y, _, _, ey⟩ := lev_rep H c1 c2 b e he'
  exact (idxL_inj H x c1 c2 a 0 y c1 c2 b 0 h1 h2 (mem_range' ha) four_pos
    h1 h2 (mem_range' hb) four_pos (ex.symm.trans ey)).2.2.2.1

theorem ndp_lev2 (H c1 c2 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) : ndp (bT2 H c1 c2) :=
  ndp_flatN (bT3 H c1 c2) (List.range (2 * H)) (ndp_range _)
    (fun c3 h3 => ndp_lev3 H c1 c2 c3 h1 h2 (mem_range' h3)) (disj3 H c1 c2 h1 h2)

theorem disj2 (H c1 : Nat) (h1 : c1 < 2 * H) (a b e : Nat) (ha : a ∈ List.range (2 * H))
    (hb : b ∈ List.range (2 * H)) (he : e ∈ bT2 H c1 a) (he' : e ∈ bT2 H c1 b) : a = b := by
  obtain ⟨c3, h3, he3⟩ := mem_flat_nat (bT3 H c1 a) e (List.range (2 * H)) he
  obtain ⟨c3', h3', he3'⟩ := mem_flat_nat (bT3 H c1 b) e (List.range (2 * H)) he'
  obtain ⟨x, _, _, ex⟩ := lev_rep H c1 a c3 e he3
  obtain ⟨y, _, _, ey⟩ := lev_rep H c1 b c3' e he3'
  exact (idxL_inj H x c1 a c3 0 y c1 b c3' 0 h1 (mem_range' ha) (mem_range' h3) four_pos
    h1 (mem_range' hb) (mem_range' h3') four_pos (ex.symm.trans ey)).2.2.1

theorem ndp_lev1 (H c1 : Nat) (h1 : c1 < 2 * H) : ndp (bT1 H c1) :=
  ndp_flatN (bT2 H c1) (List.range (2 * H)) (ndp_range _)
    (fun c2 h2 => ndp_lev2 H c1 c2 h1 (mem_range' h2)) (disj2 H c1 h1)

theorem disj1 (H a b e : Nat) (ha : a ∈ List.range (2 * H))
    (hb : b ∈ List.range (2 * H)) (he : e ∈ bT1 H a) (he' : e ∈ bT1 H b) : a = b := by
  obtain ⟨c2, h2, he2⟩ := mem_flat_nat (bT2 H a) e (List.range (2 * H)) he
  obtain ⟨c2', h2', he2'⟩ := mem_flat_nat (bT2 H b) e (List.range (2 * H)) he'
  obtain ⟨c3, h3, he3⟩ := mem_flat_nat (bT3 H a c2) e (List.range (2 * H)) he2
  obtain ⟨c3', h3', he3'⟩ := mem_flat_nat (bT3 H b c2') e (List.range (2 * H)) he2'
  obtain ⟨x, _, _, ex⟩ := lev_rep H a c2 c3 e he3
  obtain ⟨y, _, _, ey⟩ := lev_rep H b c2' c3' e he3'
  exact (idxL_inj H x a c2 c3 0 y b c2' c3' 0 (mem_range' ha) (mem_range' h2) (mem_range' h3) four_pos
    (mem_range' hb) (mem_range' h2') (mem_range' h3') four_pos (ex.symm.trans ey)).2.1

/-- **the conjugated links are without repetition** -/
theorem ndp_bsT (H : Nat) : ndp (bsT H) :=
  ndp_flatN (bT1 H) (List.range (2 * H)) (ndp_range _) (fun c1 h1 => ndp_lev1 H c1 (mem_range' h1)) (disj1 H)

/-- **the mirror of a lower time-like link is conjugated** -/
theorem mem_bsT (H a b c1 c2 c3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (hq : (a, b) ∈ tp H) :
    idxL H b c1 c2 c3 0 ∈ bsT H :=
  mem_flat_intro _ (bT1 H) _ c1 (mem_range_of_lt h1) (mem_flat_intro _ (bT2 H c1) _ c2 (mem_range_of_lt h2)
    (mem_flat_intro _ (bT3 H c1 c2) _ c3 (mem_range_of_lt h3)
      (mem_map_intro (fun q : Nat × Nat => idxL H q.2 c1 c2 c3 0) (a, b) _ hq)))

/-- **every conjugated link is an upper time-like link** -/
theorem bsT_rep (H e : Nat) (he : e ∈ bsT H) :
    ∃ b c1 c2 c3, H ≤ b ∧ b < 2 * H ∧ c1 < 2 * H ∧ c2 < 2 * H ∧ c3 < 2 * H ∧ e = idxL H b c1 c2 c3 0 := by
  obtain ⟨c1, h1, he1⟩ := mem_flat_nat (bT1 H) e _ he
  obtain ⟨c2, h2, he2⟩ := mem_flat_nat (bT2 H c1) e _ he1
  obtain ⟨c3, h3, he3⟩ := mem_flat_nat (bT3 H c1 c2) e _ he2
  obtain ⟨b, hb1, hb2, eb⟩ := lev_rep H c1 c2 c3 e he3
  exact ⟨b, c1, c2, c3, hb1, hb2, mem_range' h1, mem_range' h2, mem_range' h3, eb⟩

end MirrorBs

#print axioms MirrorBs.ends_snd
#print axioms MirrorBs.ndp_snd
#print axioms MirrorBs.elem_split
#print axioms MirrorBs.ndp_flatN
#print axioms MirrorBs.map_comp_snd
#print axioms MirrorBs.ndp_lev3
#print axioms MirrorBs.disj3
#print axioms MirrorBs.disj2
#print axioms MirrorBs.disj1
#print axioms MirrorBs.ndp_lev2
#print axioms MirrorBs.ndp_lev1
#print axioms MirrorBs.ndp_bsT
#print axioms MirrorBs.mem_bsT
#print axioms MirrorBs.bsT_rep
