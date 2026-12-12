/-
  ym/MirrorNd — T45C-g7d step 1b: the end points of the mirror pairs of the torus time reflection (TorusRefl) are
  without repetition, so every pair splits the pair list with the other pairs avoiding its two links
  (SwapPair.pair_split).
    idxL_inj        idxL H a₀ a₁ a₂ a₃ μ = idxL H b₀ b₁ b₂ b₃ ν, a_i, b_i < 2H (i ≥ 1), μ, ν < 4 ⇒ equal coordinates
    ndp_app, ndp_range, ndp_map_inj, ends_map, ndp_flatP   list tools
    ndp_tp, ndp_sp  the end points of tp H and sp H are without repetition
    mirror_ndp      ndp (ends (mirrorPairs H))
  Lean 4 core only, no axioms.
-/
import ym.TorusRefl
import ym.SwapPair
import ym.TorusIdx

namespace MirrorNd

open TorusRefl SwapPair

/-! ## the link index is injective -/

theorem idxL_inj (H a0 a1 a2 a3 μ b0 b1 b2 b3 ν : Nat) (h1 : a1 < 2 * H) (h2 : a2 < 2 * H) (h3 : a3 < 2 * H) (hμ : μ < 4)
    (k1 : b1 < 2 * H) (k2 : b2 < 2 * H) (k3 : b3 < 2 * H) (kν : ν < 4) (e : idxL H a0 a1 a2 a3 μ = idxL H b0 b1 b2 b3 ν) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ μ = ν := by
  unfold idxL at e
  obtain ⟨e3, eμ⟩ := TorusIdx.radix_inj 4 hμ kν _ _ e
  obtain ⟨e2, e3'⟩ := TorusIdx.radix_inj (2 * H) h3 k3 _ _ e3
  obtain ⟨e1, e2'⟩ := TorusIdx.radix_inj (2 * H) h2 k2 _ _ e2
  obtain ⟨e0, e1'⟩ := TorusIdx.radix_inj (2 * H) h1 k1 _ _ e1
  exact ⟨e0, e1', e2', e3', eμ⟩

/-! ## list tools -/

theorem ndp_app : ∀ l m : List Nat, ndp l → ndp m → (∀ x, x ∈ l → ¬ x ∈ m) → ndp (l ++ m)
  | [], _, _, hm, _ => hm
  | x :: l, m, hl, hm, hd => by
    have hl' : ¬ x ∈ l ∧ ndp l := hl
    refine ⟨fun hx => ?_, ndp_app l m hl'.2 hm (fun y hy => hd y (List.Mem.tail _ hy))⟩
    cases mem_app_or x l m hx with
    | inl h => exact hl'.1 h
    | inr h => exact hd x (List.Mem.head _) h

theorem ends_app : ∀ l m : List (Nat × Nat), ends (l ++ m) = ends l ++ ends m
  | [], _ => rfl
  | p :: l, m => by
    show p.1 :: p.2 :: ends (l ++ m) = p.1 :: p.2 :: (ends l ++ ends m)
    rw [ends_app l m]

theorem ends_map (G : Nat → Nat) : ∀ l : List (Nat × Nat), ends (l.map (fun q => (G q.1, G q.2))) = (ends l).map G
  | [] => rfl
  | p :: l => by
    show G p.1 :: G p.2 :: ends (l.map (fun q => (G q.1, G q.2))) = G p.1 :: G p.2 :: (ends l).map G
    rw [ends_map G l]

theorem ndp_map_inj (G : Nat → Nat) : ∀ l : List Nat, (∀ x y, x ∈ l → y ∈ l → G x = G y → x = y) → ndp l → ndp (l.map G)
  | [], _, _ => trivial
  | x :: l, hi, hl => by
    have hl' : ¬ x ∈ l ∧ ndp l := hl
    refine ⟨fun hx => ?_, ndp_map_inj G l (fun a b ha hb => hi a b (List.Mem.tail _ ha) (List.Mem.tail _ hb)) hl'.2⟩
    obtain ⟨y, hy, e⟩ := mem_map_inv G (G x) l hx
    have exy := hi x y (List.Mem.head _) (List.Mem.tail _ hy) e
    rw [← exy] at hy
    exact hl'.1 hy

theorem ndp_shift : ∀ l : List Nat, ndp l → ndp (l.map (fun x => x + 1)) :=
  fun l => ndp_map_inj _ l (fun x y _ _ e => Nat.succ.inj e)

theorem ndp_loop : ∀ (n : Nat) (acc : List Nat), ndp acc → (∀ y, y ∈ acc → n ≤ y) → ndp (List.range.loop n acc)
  | 0, _, h, _ => h
  | n + 1, acc, h, hb => ndp_loop n (n :: acc) ⟨fun hm => Nat.not_succ_le_self n (hb n hm), h⟩ (fun y hy => by
      cases hy with
      | head => exact Nat.le_refl n
      | tail _ hy' => exact Nat.le_of_succ_le (hb y hy'))

theorem ndp_range (n : Nat) : ndp (List.range n) := ndp_loop n [] trivial (fun _ h => nomatch h)

/-! ## the time pairs -/

theorem mem_cons_inv {x a : Nat} {l : List Nat} (h : x ∈ a :: l) : x = a ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

theorem ends_mem : ∀ (l : List (Nat × Nat)) (x : Nat), x ∈ ends l → ∃ p, p ∈ l ∧ (x = p.1 ∨ x = p.2)
  | [], _, h => nomatch h
  | p :: l, x, h => by
    cases mem_cons_inv h with
    | inl e => exact ⟨p, List.Mem.head _, Or.inl e⟩
    | inr h' =>
      cases mem_cons_inv h' with
      | inl e => exact ⟨p, List.Mem.head _, Or.inr e⟩
      | inr h'' =>
        obtain ⟨q, hq, e⟩ := ends_mem l x h''
        exact ⟨q, List.Mem.tail _ hq, e⟩

theorem le_two (H : Nat) : H ≤ 2 * H := by
  rw [show 2 * H = H + H by lib_nat]; exact Nat.le_add_right H H

theorem ends_shift (l : List (Nat × Nat)) :
    ends (l.map (fun p => (p.1 + 1, p.2 + 1))) = (ends l).map (fun x => x + 1) :=
  ends_map (fun x => x + 1) l

theorem ndp_tp : ∀ H : Nat, ndp (ends (tp H))
  | 0 => trivial
  | H + 1 => by
    have hb : ∀ x, x ∈ ends (tp H) → x < 2 * H := fun x hx => by
      obtain ⟨p, hp, hx'⟩ := ends_mem (tp H) x hx
      have q := tp_mem H p hp
      cases hx' with
      | inl h => rw [h]; exact Nat.lt_of_lt_of_le q.1 (le_two H)
      | inr h => rw [h]; exact q.2.2.1
    show ¬ 0 ∈ (2 * H + 1) :: ends ((tp H).map (fun p => (p.1 + 1, p.2 + 1))) ∧
      (¬ (2 * H + 1) ∈ ends ((tp H).map (fun p => (p.1 + 1, p.2 + 1))) ∧ ndp (ends ((tp H).map (fun p => (p.1 + 1, p.2 + 1)))))
    rw [ends_shift]
    refine ⟨fun hm => ?_, fun hm => ?_, ndp_shift _ (ndp_tp H)⟩
    · cases mem_cons_inv hm with
      | inl e => exact Nat.noConfusion e
      | inr hm' =>
        obtain ⟨y, _, ey⟩ := mem_map_inv _ 0 _ hm'
        exact Nat.noConfusion ey
    · obtain ⟨y, hy, ey⟩ := mem_map_inv _ (2 * H + 1) _ hm
      have h1 : 2 * H = y := Nat.succ.inj ey
      rw [← h1] at hy
      exact Nat.lt_irrefl _ (hb _ hy)

theorem ndp_sp : ∀ H : Nat, ndp (ends (sp H))
  | 0 => trivial
  | 1 => trivial
  | H + 2 => by
    have hb : ∀ x, x ∈ ends (sp (H + 1)) → 0 < x ∧ x < 2 * (H + 1) := fun x hx => by
      obtain ⟨p, hp, hx'⟩ := ends_mem (sp (H + 1)) x hx
      have q := sp_mem (H + 1) p hp
      cases hx' with
      | inl h => rw [h]; exact ⟨q.1, Nat.lt_of_lt_of_le q.2.1 (le_two (H + 1))⟩
      | inr h => rw [h]; exact ⟨Nat.lt_trans q.1 (Nat.lt_trans q.2.1 q.2.2.1), q.2.2.2.1⟩
    show ¬ 1 ∈ (2 * H + 3) :: ends ((sp (H + 1)).map (fun p => (p.1 + 1, p.2 + 1))) ∧
      (¬ (2 * H + 3) ∈ ends ((sp (H + 1)).map (fun p => (p.1 + 1, p.2 + 1))) ∧
        ndp (ends ((sp (H + 1)).map (fun p => (p.1 + 1, p.2 + 1)))))
    rw [ends_shift]
    refine ⟨fun hm => ?_, fun hm => ?_, ndp_shift _ (ndp_sp (H + 1))⟩
    · cases mem_cons_inv hm with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e)
      | inr hm' =>
        obtain ⟨y, hy, ey⟩ := mem_map_inv _ 1 _ hm'
        have h1 : 0 = y := Nat.succ.inj ey
        rw [← h1] at hy
        exact Nat.lt_irrefl _ (hb _ hy).1
    · obtain ⟨y, hy, ey⟩ := mem_map_inv _ (2 * H + 3) _ hm
      have h1 : 2 * H + 2 = y := Nat.succ.inj ey
      rw [← h1] at hy
      have h2 := (hb _ hy).2
      rw [show 2 * (H + 1) = 2 * H + 2 by lib_nat] at h2
      exact Nat.lt_irrefl _ h2

theorem ndp_tpairs (H μ : Nat) : ndp (ends (tpairs H μ)) := by
  unfold tpairs
  cases Nat.beq μ 0 with
  | true => exact ndp_tp H
  | false => exact ndp_sp H

theorem tpairs_lt (H μ x : Nat) (hx : x ∈ ends (tpairs H μ)) : x < 2 * H := by
  obtain ⟨q, hq, e⟩ := ends_mem _ x hx
  have h := tpairs_mem H μ q hq
  cases e with
  | inl e => rw [e]; exact Nat.lt_trans h.1 h.2
  | inr e => rw [e]; exact h.2

/-! ## the levels of mirrorPairs -/

theorem mem_ends_flat (f : Nat → List (Nat × Nat)) (e : Nat) : ∀ L : List Nat, e ∈ ends (flatL (L.map f)) →
    ∃ y, y ∈ L ∧ e ∈ ends (f y)
  | [], h => nomatch h
  | x :: L, h => by
    have h' : e ∈ ends (f x ++ flatL (L.map f)) := h
    rw [ends_app] at h'
    cases mem_app_or e _ _ h' with
    | inl h1 => exact ⟨x, List.Mem.head _, h1⟩
    | inr h2 =>
      obtain ⟨y, hy, he⟩ := mem_ends_flat f e L h2
      exact ⟨y, List.Mem.tail _ hy, he⟩

/-- **the pair version of ndp_flat** -/
theorem ndp_flatP (f : Nat → List (Nat × Nat)) : ∀ L : List Nat, ndp L → (∀ x, x ∈ L → ndp (ends (f x))) →
    (∀ x y e, x ∈ L → y ∈ L → e ∈ ends (f x) → e ∈ ends (f y) → x = y) → ndp (ends (flatL (L.map f)))
  | [], _, _, _ => trivial
  | x :: L, hL, hf, hd => by
    have hL' : ¬ x ∈ L ∧ ndp L := hL
    show ndp (ends (f x ++ flatL (L.map f)))
    rw [ends_app]
    refine ndp_app _ _ (hf x (List.Mem.head _))
      (ndp_flatP f L hL'.2 (fun y hy => hf y (List.Mem.tail _ hy))
        (fun a b e ha hb => hd a b e (List.Mem.tail _ ha) (List.Mem.tail _ hb))) (fun e he he' => ?_)
    obtain ⟨y, hy, hey⟩ := mem_ends_flat f e L he'
    have exy := hd x y e (List.Mem.head _) (List.Mem.tail _ hy) he hey
    rw [← exy] at hy
    exact hL'.1 hy

/-- the block of one (c₁, c₂, c₃, μ) -/
def blk (H c1 c2 c3 μ : Nat) : List (Nat × Nat) :=
  (tpairs H μ).map fun q => (idxL H q.1 c1 c2 c3 μ, idxL H q.2 c1 c2 c3 μ)

def lev3 (H c1 c2 c3 : Nat) : List (Nat × Nat) := flatL ((List.range 4).map fun μ => blk H c1 c2 c3 μ)
def lev2 (H c1 c2 : Nat) : List (Nat × Nat) := flatL ((List.range (2 * H)).map fun c3 => lev3 H c1 c2 c3)
def lev1 (H c1 : Nat) : List (Nat × Nat) := flatL ((List.range (2 * H)).map fun c2 => lev2 H c1 c2)

theorem mirror_eq (H : Nat) : mirrorPairs H = flatL ((List.range (2 * H)).map fun c1 => lev1 H c1) := rfl

theorem blk_rep (H c1 c2 c3 μ e : Nat) (he : e ∈ ends (blk H c1 c2 c3 μ)) : ∃ t, t < 2 * H ∧ e = idxL H t c1 c2 c3 μ := by
  unfold blk at he
  rw [ends_map (fun t => idxL H t c1 c2 c3 μ)] at he
  obtain ⟨t, ht, et⟩ := mem_map_inv _ e _ he
  exact ⟨t, tpairs_lt H μ t ht, et⟩

theorem lev3_rep (H c1 c2 c3 e : Nat) (he : e ∈ ends (lev3 H c1 c2 c3)) :
    ∃ μ t, μ < 4 ∧ t < 2 * H ∧ e = idxL H t c1 c2 c3 μ := by
  obtain ⟨μ, hμ, he'⟩ := mem_ends_flat _ e _ he
  obtain ⟨t, ht, et⟩ := blk_rep H c1 c2 c3 μ e he'
  exact ⟨μ, t, mem_range' hμ, ht, et⟩

theorem lev2_rep (H c1 c2 e : Nat) (he : e ∈ ends (lev2 H c1 c2)) :
    ∃ c3 μ t, c3 < 2 * H ∧ μ < 4 ∧ t < 2 * H ∧ e = idxL H t c1 c2 c3 μ := by
  obtain ⟨c3, h3, he'⟩ := mem_ends_flat _ e _ he
  obtain ⟨μ, t, hμ, ht, et⟩ := lev3_rep H c1 c2 c3 e he'
  exact ⟨c3, μ, t, mem_range' h3, hμ, ht, et⟩

theorem lev1_rep (H c1 e : Nat) (he : e ∈ ends (lev1 H c1)) :
    ∃ c2 c3 μ t, c2 < 2 * H ∧ c3 < 2 * H ∧ μ < 4 ∧ t < 2 * H ∧ e = idxL H t c1 c2 c3 μ := by
  obtain ⟨c2, h2, he'⟩ := mem_ends_flat _ e _ he
  obtain ⟨c3, μ, t, h3, hμ, ht, et⟩ := lev2_rep H c1 c2 e he'
  exact ⟨c2, c3, μ, t, mem_range' h2, h3, hμ, ht, et⟩

theorem ndp_blk (H c1 c2 c3 μ : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (hμ : μ < 4) :
    ndp (ends (blk H c1 c2 c3 μ)) := by
  unfold blk
  rw [ends_map (fun t => idxL H t c1 c2 c3 μ)]
  exact ndp_map_inj _ _ (fun x y _ _ e => (idxL_inj H x c1 c2 c3 μ y c1 c2 c3 μ h1 h2 h3 hμ h1 h2 h3 hμ e).1)
    (ndp_tpairs H μ)

theorem ndp_lev3 (H c1 c2 c3 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) :
    ndp (ends (lev3 H c1 c2 c3)) :=
  ndp_flatP _ _ (ndp_range 4) (fun μ hμ => ndp_blk H c1 c2 c3 μ h1 h2 h3 (mem_range' hμ))
    (fun μ ν e hμ hν he he' => by
      obtain ⟨t, _, et⟩ := blk_rep H c1 c2 c3 μ e he
      obtain ⟨t', _, et'⟩ := blk_rep H c1 c2 c3 ν e he'
      exact (idxL_inj H t c1 c2 c3 μ t' c1 c2 c3 ν h1 h2 h3 (mem_range' hμ) h1 h2 h3 (mem_range' hν)
        (et.symm.trans et')).2.2.2.2)

theorem ndp_lev2 (H c1 c2 : Nat) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) : ndp (ends (lev2 H c1 c2)) :=
  ndp_flatP _ _ (ndp_range _) (fun c3 h3 => ndp_lev3 H c1 c2 c3 h1 h2 (mem_range' h3))
    (fun a b e ha hb he he' => by
      obtain ⟨μ, t, hμ, _, et⟩ := lev3_rep H c1 c2 a e he
      obtain ⟨ν, t', hν, _, et'⟩ := lev3_rep H c1 c2 b e he'
      exact (idxL_inj H t c1 c2 a μ t' c1 c2 b ν h1 h2 (mem_range' ha) hμ h1 h2 (mem_range' hb) hν
        (et.symm.trans et')).2.2.2.1)

theorem ndp_lev1 (H c1 : Nat) (h1 : c1 < 2 * H) : ndp (ends (lev1 H c1)) :=
  ndp_flatP _ _ (ndp_range _) (fun c2 h2 => ndp_lev2 H c1 c2 h1 (mem_range' h2))
    (fun a b e ha hb he he' => by
      obtain ⟨c3, μ, t, h3, hμ, _, et⟩ := lev2_rep H c1 a e he
      obtain ⟨c3', ν, t', h3', hν, _, et'⟩ := lev2_rep H c1 b e he'
      exact (idxL_inj H t c1 a c3 μ t' c1 b c3' ν h1 (mem_range' ha) h3 hμ h1 (mem_range' hb) h3' hν
        (et.symm.trans et')).2.2.1)

/-- **the end points of the mirror pairs are without repetition** -/
theorem mirror_ndp (H : Nat) : ndp (ends (mirrorPairs H)) := by
  rw [mirror_eq]
  exact ndp_flatP _ _ (ndp_range _) (fun c1 h1 => ndp_lev1 H c1 (mem_range' h1))
    (fun a b e ha hb he he' => by
      obtain ⟨c2, c3, μ, t, h2, h3, hμ, _, et⟩ := lev1_rep H a e he
      obtain ⟨c2', c3', ν, t', h2', h3', hν, _, et'⟩ := lev1_rep H b e he'
      exact (idxL_inj H t a c2 c3 μ t' b c2' c3' ν (mem_range' ha) h2 h3 hμ (mem_range' hb) h2' h3' hν
        (et.symm.trans et')).2.1)

/-- **every mirror pair splits the pair list, the other pairs avoiding its links** -/
theorem mirror_split (H a b : Nat) (h : (a, b) ∈ mirrorPairs H) :
    a ≠ b ∧ ∃ l₁ l₂, mirrorPairs H = l₁ ++ (a, b) :: l₂ ∧
      (∀ p, p ∈ l₁ → (p.1 ≠ a ∧ p.2 ≠ a) ∧ (p.1 ≠ b ∧ p.2 ≠ b)) ∧
      (∀ p, p ∈ l₂ → (p.1 ≠ a ∧ p.2 ≠ a) ∧ (p.1 ≠ b ∧ p.2 ≠ b)) :=
  pair_split a b (mirrorPairs H) h (mirror_ndp H)

end MirrorNd

#print axioms MirrorNd.idxL_inj
#print axioms MirrorNd.ndp_app
#print axioms MirrorNd.ends_app
#print axioms MirrorNd.ends_map
#print axioms MirrorNd.ndp_map_inj
#print axioms MirrorNd.ndp_range
#print axioms MirrorNd.ndp_tp
#print axioms MirrorNd.ndp_sp
#print axioms MirrorNd.ndp_flatP
#print axioms MirrorNd.ndp_blk
#print axioms MirrorNd.mirror_ndp
#print axioms MirrorNd.mirror_split
