/-
  ym/TorusDeg — T45C-g1 step 43 (periodic box geometry, part 4): the degree hypothesis of ym/GapHE.gap_HE for the
  plaquettes of the periodic box of stmt/clay/WilsonG.
    vecT L q        link-incidence vector (length L) of a plaquette given by its four link indices q
    PL H            the plaquettes (site, plane) of the box, in the order of the site list
    quadOf H        the four link indices of a plaquette (as in stmt/clay/WilsonG.plaqM)
    supp_le4        a plaquette vector has at most 4 nonzero entries
    linkdeg_le24    every link lies in at most 24 plaquettes (key: slot of the link in the plaquette, plane)
    deg_T           every plaquette touches at most 4 · 24 plaquettes (with itself)
  Lean 4 core only, no axioms.
-/
import ym.TorusSites
import ym.Degree

namespace TorusDeg

open YMChain hiding Site sites up planes tsh
open Closure Factor Count Seeds Degree InjCount Open.YangMills Open.YangMillsC TorusIdx TorusSh TorusSites

/-! ## incidence vectors -/

/-- [g k, g (k+1), ..., g (k+n−1)] as 0/1 entries -/
def vfrom (g : Nat → Bool) : Nat → Nat → List Nat
  | _, 0 => []
  | k, n + 1 => cond (g k) 1 0 :: vfrom g (k + 1) n

/-- [k, k+1, ..., k+n−1] -/
def rng : Nat → Nat → List Nat
  | _, 0 => []
  | k, n + 1 => k :: rng (k + 1) n

theorem vfrom_len (g : Nat → Bool) : ∀ k n, (vfrom g k n).length = n
  | _, 0 => rfl
  | k, n + 1 => congrArg Nat.succ (vfrom_len g (k + 1) n)

theorem nth_vfrom (g : Nat → Bool) : ∀ k n i, i < n → nthN (vfrom g k n) i = cond (g (k + i)) 1 0
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _, _ + 1, 0, _ => rfl
  | k, n + 1, i + 1, h => by
    show nthN (vfrom g (k + 1) n) i = _
    rw [nth_vfrom g (k + 1) n i (Nat.lt_of_succ_lt_succ h), Nat.add_assoc, Nat.add_comm 1 i]

theorem nth_vfrom_ge (g : Nat → Bool) : ∀ k n i, n ≤ i → nthN (vfrom g k n) i = 0
  | _, 0, _, _ => rfl
  | _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | k, n + 1, i + 1, h => nth_vfrom_ge g (k + 1) n i (Nat.le_of_succ_le_succ h)

theorem nzb_cond (b : Bool) : nzb (cond b 1 0) = b := by cases b <;> rfl

theorem map_vfrom (g : Nat → Bool) : ∀ k n, (vfrom g k n).map nzb = (rng k n).map g
  | _, 0 => rfl
  | k, n + 1 => by
    show nzb (cond (g k) 1 0) :: (vfrom g (k + 1) n).map nzb = g k :: (rng (k + 1) n).map g
    rw [nzb_cond, map_vfrom g (k + 1) n]

theorem mem_rng : ∀ k n x, memL x (rng k n) → k ≤ x
  | _, 0, _, h => False.elim h
  | k, n + 1, x, h => h.elim (fun e => by rw [e]; exact Nat.le_refl k)
      (fun h => Nat.le_of_succ_le (mem_rng (k + 1) n x h))

theorem nodup_rng : ∀ k n, nodupL (rng k n)
  | _, 0 => trivial
  | k, n + 1 => ⟨fun h => Nat.not_succ_le_self k (mem_rng (k + 1) n k h), nodup_rng (k + 1) n⟩

/-! ## plaquettes as link quadruples -/

abbrev Quad := Nat × Nat × Nat × Nat

def inQ (l : Nat) (q : Quad) : Bool := Nat.beq l q.1 || (Nat.beq l q.2.1 || (Nat.beq l q.2.2.1 || Nat.beq l q.2.2.2))

def vecT (L : Nat) (q : Quad) : List Nat := vfrom (fun l => inQ l q) 0 L

theorem or_true' {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

theorem inQ_mem (l : Nat) (q : Quad) (h : inQ l q = true) : memL l [q.1, q.2.1, q.2.2.1, q.2.2.2] := by
  rcases or_true' h with h | h
  · exact Or.inl (Nat.eq_of_beq_eq_true h)
  rcases or_true' h with h | h
  · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))
  rcases or_true' h with h | h
  · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))))

/-- **a plaquette vector has at most four nonzero entries** -/
theorem supp_le4 (L : Nat) (q : Quad) : cnt ((vecT L q).map nzb) ≤ 4 := by
  unfold vecT
  rw [map_vfrom]
  exact count_inj (fun l => inQ l q) (fun l => l) (rng 0 L) [q.1, q.2.1, q.2.2.1, q.2.2.2] (nodup_rng 0 L)
    (fun l _ h => inQ_mem l q h) (fun _ _ _ _ _ _ e => e)

theorem vecT_len (L : Nat) (q : Quad) : (vecT L q).length = L := vfrom_len _ 0 L

theorem nzb_nth_vecT (L : Nat) (q : Quad) (l : Nat) (h : nzb (nthN (vecT L q) l) = true) : inQ l q = true := by
  unfold vecT at h
  cases Nat.lt_or_ge l L with
  | inl hl =>
    rw [nth_vfrom _ 0 L l hl, nzb_cond, Nat.zero_add] at h
    exact h
  | inr hl =>
    rw [nth_vfrom_ge _ 0 L l hl] at h
    exact Bool.noConfusion h

/-! ## the slot of a link in a plaquette -/

def comp : Nat → Quad → Nat
  | 0, q => q.1
  | 1, q => q.2.1
  | 2, q => q.2.2.1
  | _ + 3, q => q.2.2.2

def slotQ (l : Nat) (q : Quad) : Nat :=
  cond (Nat.beq l q.1) 0 (cond (Nat.beq l q.2.1) 1 (cond (Nat.beq l q.2.2.1) 2 3))

theorem slot_spec (l : Nat) (q : Quad) (h : inQ l q = true) : comp (slotQ l q) q = l ∧ memL (slotQ l q) [0, 1, 2, 3] := by
  unfold slotQ
  cases e1 : Nat.beq l q.1
  · cases e2 : Nat.beq l q.2.1
    · cases e3 : Nat.beq l q.2.2.1
      · have h' : Nat.beq l q.2.2.2 = true := by
          unfold inQ at h; rw [e1, e2, e3] at h; exact h
        exact ⟨(Nat.eq_of_beq_eq_true h').symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨(Nat.eq_of_beq_eq_true e3).symm, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨(Nat.eq_of_beq_eq_true e2).symm, Or.inr (Or.inl rfl)⟩
  · exact ⟨(Nat.eq_of_beq_eq_true e1).symm, Or.inl rfl⟩

/-! ## the plaquettes of the box -/

def quadOf (H : Nat) (p : Site × (Dir × Dir)) : Quad :=
  (linkIdx H p.1 p.2.1, linkIdx H (p.1.sh H p.2.1) p.2.2, linkIdx H (p.1.sh H p.2.2) p.2.1, linkIdx H p.1 p.2.2)

def blkP (z : Site) : List (Site × (Dir × Dir)) := planes.map (fun pl => (z, pl))

def PL (H : Nat) : List (Site × (Dir × Dir)) := catL ((sites H).map blkP)

theorem nodup_planes : nodupL planes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro h <;> rcases h with h | h | h | h | h | h <;> cases h

theorem mem_PL (H : Nat) (p : Site × (Dir × Dir)) (h : memL p (PL H)) : memL p.1 (sites H) ∧ memL p.2 planes := by
  obtain ⟨z, hz, hp⟩ := mem_cat blkP p (sites H) h
  obtain ⟨pl, hpl, e⟩ := mem_map' _ p planes hp
  rw [e]; exact ⟨hz, hpl⟩

theorem nodup_PL (H : Nat) : nodupL (PL H) :=
  nodup_cat_key blkP Prod.fst (fun z p hp => by
      obtain ⟨pl, _, e⟩ := mem_map' _ p planes hp
      rw [e])
    (sites H) (nodup_sites H)
    (fun z _ => nodup_map_inj _ (fun a b e => congrArg Prod.snd e) planes nodup_planes)

/-- a link slot determines the base site, for a fixed plane -/
theorem quad_inj (H : Nat) (z z' : Site) (pl : Dir × Dir) (hz : InBoxB H z) (hz' : InBoxB H z') :
    ∀ s, memL s [0, 1, 2, 3] → comp s (quadOf H (z, pl)) = comp s (quadOf H (z', pl)) → z = z' := by
  intro s hs e
  rcases hs with hs | hs | hs | hs | hs
  · rw [hs] at e
    exact (linkIdx_injB H z z' _ _ hz hz' e).1
  · rw [hs] at e
    exact sh_inj H z z' hz hz' pl.1
      (linkIdx_injB H _ _ _ _ (sh_in H z hz pl.1) (sh_in H z' hz' pl.1) e).1
  · rw [hs] at e
    exact sh_inj H z z' hz hz' pl.2
      (linkIdx_injB H _ _ _ _ (sh_in H z hz pl.2) (sh_in H z' hz' pl.2) e).1
  · rw [hs] at e
    exact (linkIdx_injB H z z' _ _ hz hz' e).1
  · exact False.elim hs

theorem map_map' {A B C : Type} (f : A → B) (g : B → C) : ∀ l : List A, (l.map f).map g = l.map (fun a => g (f a))
  | [] => rfl
  | a :: l => by
    show g (f a) :: (l.map f).map g = g (f a) :: l.map (fun a => g (f a))
    rw [map_map' f g l]

theorem mem_app_l {A : Type} : ∀ (l m : List A) (a : A), memL a l → memL a (l ++ m)
  | [], _, _, h => False.elim h
  | _ :: l, m, a, h => h.elim Or.inl (fun h => Or.inr (mem_app_l l m a h))

theorem mem_app_r {A : Type} : ∀ (l m : List A) (a : A), memL a m → memL a (l ++ m)
  | [], _, _, h => h
  | _ :: l, m, a, h => Or.inr (mem_app_r l m a h)

theorem mem_map_of {A B : Type} (f : A → B) (a : A) : ∀ l : List A, memL a l → memL (f a) (l.map f)
  | [], h => False.elim h
  | b :: l, h => h.elim (fun e => Or.inl (by rw [e])) (fun h => Or.inr (mem_map_of f a l h))

theorem mem_cat_of {A B : Type} (f : A → List B) (x : A) (e : B) : ∀ l : List A, memL x l → memL e (f x) → memL e (catL (l.map f))
  | [], h, _ => False.elim h
  | y :: l, h, he => h.elim (fun ex => by rw [← ex]; exact mem_app_l _ _ _ he)
      (fun h => mem_app_r _ _ _ (mem_cat_of f x e l h he))
/-- **every link lies in at most 24 plaquettes of the box** -/
theorem linkdeg_le24 (H L l : Nat) : linkdeg ((PL H).map (fun p => vecT L (quadOf H p))) l ≤ 24 := by
  unfold linkdeg
  rw [map_map']
  have hk : (catL ([0, 1, 2, 3].map (fun s => planes.map (fun pl => (s, pl))))).length = 24 := rfl
  rw [← hk]
  refine count_inj (fun p => nzb (nthN (vecT L (quadOf H p)) l)) (fun p => (slotQ l (quadOf H p), p.2)) (PL H) _
    (nodup_PL H) ?_ ?_
  · intro p hp hφ
    have hs := (slot_spec l _ (nzb_nth_vecT L _ l hφ)).2
    have hpl := (mem_PL H p hp).2
    exact mem_cat_of (fun s => planes.map (fun pl => (s, pl))) _ _ [0, 1, 2, 3] hs
      (mem_map_of (fun pl => (slotQ l (quadOf H p), pl)) p.2 planes hpl)
  · intro p p' hp hp' hφ hφ' e
    have s1 := slot_spec l _ (nzb_nth_vecT L _ l hφ)
    have s2 := slot_spec l _ (nzb_nth_vecT L _ l hφ')
    have es : slotQ l (quadOf H p) = slotQ l (quadOf H p') := congrArg (fun t => t.1) e
    have epl : p.2 = p'.2 := congrArg (fun t => t.2) e
    obtain ⟨z, pl⟩ := p
    obtain ⟨z', pl'⟩ := p'
    change pl = pl' at epl
    rw [← epl] at s2 es hp'
    have hc : comp (slotQ l (quadOf H (z, pl))) (quadOf H (z, pl)) = comp (slotQ l (quadOf H (z, pl))) (quadOf H (z', pl)) := by
      rw [s1.1]; rw [es]; exact s2.1.symm
    rw [quad_inj H z z' pl (mem_sites H z (mem_PL H _ hp).1) (mem_sites H z' (mem_PL H _ hp').1) _ s1.2 hc, epl]

/-- **the degree hypothesis of gap_HE on the periodic box** (Dg = 4 · 24) -/
theorem deg_T (H L : Nat) : ∀ r, memL r ((PL H).map (fun p => vecT L (quadOf H p))) →
    cnt (((PL H).map (fun p => vecT L (quadOf H p))).map (fun q' => touch q' r)) ≤ 4 * 24 := by
  intro r hr
  obtain ⟨p, _, e⟩ := mem_map' _ r _ hr
  refine Nat.le_trans (deg_bound _ _) (Nat.le_trans (deg_uniform _ 24 (linkdeg_le24 H L) 0 _) ?_)
  rw [e]
  exact Nat.mul_le_mul_right 24 (supp_le4 L _)

end TorusDeg

#print axioms TorusDeg.supp_le4
#print axioms TorusDeg.slot_spec
#print axioms TorusDeg.nodup_PL
#print axioms TorusDeg.quad_inj
#print axioms TorusDeg.linkdeg_le24
#print axioms TorusDeg.deg_T
