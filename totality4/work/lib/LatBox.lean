/-
  lib/LatBox.lean — T46 shared library: links and plaquettes of the cubic lattice in any dimension, with free boundary.
    A site is a list of d coordinates; inc μ x raises the coordinate μ by one, dec μ x lowers it.
    (x, μ)       the link from x to inc μ x
    (x, μ, ν)    the plaquette with corner x in the directions μ < ν < d; its links are (x, μ), (inc μ x, ν), (inc ν x, μ), (x, ν)
    uniq         two different links lie in at most one common plaquette, in every dimension
    star         every plaquette that contains the link (y, σ) is in the explicit list Qs y σ m of 2 (d - 1) members,
                 where d = σ + 1 + m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PlqCount

namespace LibLatBox

/-! ## Sites -/

def inc : Nat → List Nat → List Nat
  | _, [] => []
  | 0, a :: x => (a + 1) :: x
  | μ + 1, a :: x => a :: inc μ x

def dec : Nat → List Nat → List Nat
  | _, [] => []
  | 0, a :: x => (a - 1) :: x
  | μ + 1, a :: x => a :: dec μ x

def tot : List Nat → Nat
  | [] => 0
  | a :: x => a + tot x

theorem dec_inc : ∀ (x : List Nat) (μ : Nat), dec μ (inc μ x) = x
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | a :: x, μ + 1 => congrArg (a :: ·) (dec_inc x μ)

theorem inc_inj (μ : Nat) {x y : List Nat} (h : inc μ x = inc μ y) : x = y := by
  rw [← dec_inc x μ, h, dec_inc]

theorem inc_len : ∀ (x : List Nat) (μ : Nat), (inc μ x).length = x.length
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: x, μ + 1 => congrArg (· + 1) (inc_len x μ)

theorem tot_inc : ∀ (x : List Nat) (μ : Nat), μ < x.length → tot (inc μ x) = tot x + 1
  | [], _, h => absurd h (Nat.not_succ_le_zero _)
  | a :: x, 0, _ => by show a + 1 + tot x = a + tot x + 1; generalize tot x = t; lib_nat
  | a :: x, μ + 1, h => by show a + tot (inc μ x) = a + tot x + 1; rw [tot_inc x μ (Nat.le_of_succ_le_succ h)]; rfl

theorem ne_succ (n : Nat) : n ≠ n + 1 := fun h => Nat.not_succ_le_self n (Nat.le_of_eq h.symm)

theorem ne_succ2 (n : Nat) : n ≠ n + 1 + 1 := fun h => Nat.not_succ_le_self n (Nat.le_trans (Nat.le_succ (n + 1)) (Nat.le_of_eq h.symm))

theorem inc_ne (x : List Nat) (μ : Nat) (h : μ < x.length) : x ≠ inc μ x := fun e =>
  ne_succ (tot x) ((congrArg tot e).trans (tot_inc x μ h))

theorem inc2_ne (x : List Nat) (μ ν : Nat) (h : μ < x.length) (k : ν < x.length) : x ≠ inc ν (inc μ x) := fun e =>
  ne_succ2 (tot x) ((congrArg tot e).trans ((tot_inc _ ν (by rw [inc_len]; exact k)).trans (congrArg (· + 1) (tot_inc x μ h))))

theorem inc_dir : ∀ (x : List Nat) (μ ν : Nat), μ < x.length → inc μ x = inc ν x → μ = ν
  | [], _, _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, 0, 0, _, _ => rfl
  | a :: _, 0, _ + 1, _, e => absurd (List.cons.inj e).1.symm (ne_succ a)
  | a :: _, _ + 1, 0, _, e => absurd (List.cons.inj e).1 (ne_succ a)
  | _ :: x, μ + 1, ν + 1, h, e => congrArg (· + 1) (inc_dir x μ ν (Nat.le_of_succ_le_succ h) (List.cons.inj e).2)

/-! ## Plaquettes -/

/-- The plaquette (x, μ, ν) contains the link (y, σ). -/
def On (y : List Nat) (σ : Nat) (p : List Nat × Nat × Nat) : Prop :=
  (σ = p.2.1 ∧ (y = p.1 ∨ y = inc p.2.2 p.1)) ∨ (σ = p.2.2 ∧ (y = p.1 ∨ y = inc p.2.1 p.1))

/-- Conditions on a plaquette in dimension d. -/
def Pl (d : Nat) (p : List Nat × Nat × Nat) : Prop := p.1.length = d ∧ p.2.1 < p.2.2 ∧ p.2.2 < d

theorem lt_ne {a b : Nat} (h : a < b) : a ≠ b := fun e => Nat.not_succ_le_self b (by rw [e] at h; exact h)

/-- Two links in different directions fix the corner. -/
theorem corner (d : Nat) (x x' y z : List Nat) (μ ν : Nat) (hx' : x'.length = d) (hx : x.length = d) (hμ : μ < d) (hν : ν < d) (hne : μ ≠ ν)
    (h1 : y = x ∨ y = inc ν x) (h2 : z = x ∨ z = inc μ x) (h1' : y = x' ∨ y = inc ν x') (h2' : z = x' ∨ z = inc μ x') : x = x' := by
  rw [← hx'] at hμ hν
  cases h1 with
  | inl a => cases h1' with
    | inl b => exact a.symm.trans b
    | inr b =>
      have e : x = inc ν x' := a.symm.trans b
      cases h2 with
      | inl c => cases h2' with
        | inl k => exact c.symm.trans k
        | inr k => exact absurd (inc_dir x' μ ν hμ (k.symm.trans (c.trans e))) hne
      | inr c => cases h2' with
        | inl k => exact absurd (k.symm.trans (c.trans (congrArg (inc μ) e))) (inc2_ne x' ν μ hν hμ)
        | inr k => exact inc_inj μ (c.symm.trans k)
  | inr a => cases h1' with
    | inr b => exact inc_inj ν (a.symm.trans b)
    | inl b =>
      have e : x' = inc ν x := b.symm.trans a
      rw [hx', ← hx] at hμ hν
      cases h2 with
      | inl c => cases h2' with
        | inl k => exact c.symm.trans k
        | inr k => exact absurd (c.symm.trans (k.trans (congrArg (inc μ) e))) (inc2_ne x ν μ hν hμ)
      | inr c => cases h2' with
        | inl k => exact absurd (inc_dir x μ ν hμ (c.symm.trans (k.trans e))) hne
        | inr k => exact inc_inj μ (c.symm.trans k)

/-- Two parallel links (x, σ), (inc ρ x, σ) in either order. -/
theorem parallel (d : Nat) (x x' y z : List Nat) (ρ ρ' : Nat) (hx : x.length = d) (hρ : ρ < d) (hρ' : ρ' < d) (hyz : y ≠ z)
    (h1 : y = x ∨ y = inc ρ x) (h2 : z = x ∨ z = inc ρ x) (h1' : y = x' ∨ y = inc ρ' x') (h2' : z = x' ∨ z = inc ρ' x') : x = x' ∧ ρ = ρ' := by
  have hρx : ρ < x.length := by rw [hx]; exact hρ
  have hρx' : ρ' < x.length := by rw [hx]; exact hρ'
  cases h1 with
  | inl a => cases h2 with
    | inl b => exact absurd (a.trans b.symm) hyz
    | inr b => cases h1' with
      | inl c => cases h2' with
        | inl k => exact absurd (c.trans k.symm) hyz
        | inr k =>
          have e : x = x' := a.symm.trans c
          exact ⟨e, inc_dir x ρ ρ' hρx (b.symm.trans (k.trans (congrArg (inc ρ') e.symm)))⟩
      | inr c => cases h2' with
        | inr k => exact absurd (c.trans k.symm) hyz
        | inl k =>
          have e : x' = inc ρ x := k.symm.trans b
          exact absurd (a.symm.trans (c.trans (congrArg (inc ρ') e))) (inc2_ne x ρ ρ' hρx hρx')
  | inr a => cases h2 with
    | inr b => exact absurd (a.trans b.symm) hyz
    | inl b => cases h1' with
      | inl c => cases h2' with
        | inl k => exact absurd (c.trans k.symm) hyz
        | inr k =>
          have e : x' = inc ρ x := c.symm.trans a
          exact absurd (b.symm.trans (k.trans (congrArg (inc ρ') e))) (inc2_ne x ρ ρ' hρx hρx')
      | inr c => cases h2' with
        | inr k => exact absurd (c.trans k.symm) hyz
        | inl k =>
          have e : x = x' := b.symm.trans k
          exact ⟨e, inc_dir x ρ ρ' hρx (a.symm.trans (c.trans (congrArg (inc ρ') e.symm)))⟩

/-- **Two different links lie in at most one common plaquette.** -/
theorem uniq (d : Nat) (p q : List Nat × Nat × Nat) (hp : Pl d p) (hq : Pl d q) (y z : List Nat) (σ τ : Nat) (hne : ¬ (y = z ∧ σ = τ))
    (h1 : On y σ p) (h2 : On z τ p) (h1' : On y σ q) (h2' : On z τ q) : p = q := by
  obtain ⟨x, μ, ν⟩ := p
  obtain ⟨x', μ', ν'⟩ := q
  have hμ : μ < ν := hp.2.1
  have hν : ν < d := hp.2.2
  have hμ' : μ' < ν' := hq.2.1
  have hν' : ν' < d := hq.2.2
  have hμd := Nat.lt_trans hμ hν
  have hμd' := Nat.lt_trans hμ' hν'
  have fin : x = x' → μ = μ' → ν = ν' → (x, μ, ν) = (x', μ', ν') := fun a b c => by rw [a, b, c]
  rcases h1 with ⟨a, u⟩ | ⟨a, u⟩ <;> rcases h2 with ⟨b, v⟩ | ⟨b, v⟩ <;> rcases h1' with ⟨a', u'⟩ | ⟨a', u'⟩ <;> rcases h2' with ⟨b', v'⟩ | ⟨b', v'⟩
  -- parallel in direction μ
  · have r := parallel d x x' y z ν ν' hp.1 hν hν' (fun e => hne ⟨e, a.trans b.symm⟩) u v u' v'
    exact fin r.1 (a.symm.trans a') r.2
  · exact absurd (a'.symm.trans (a.trans (b.symm.trans b'))) (lt_ne hμ')
  · exact absurd (b'.symm.trans (b.trans (a.symm.trans a'))) (lt_ne hμ')
  · have r := parallel d x x' y z ν μ' hp.1 hν hμd' (fun e => hne ⟨e, a.trans b.symm⟩) u v u' v'
    exact absurd (Nat.lt_trans (show ν' < ν by rw [show ν' = μ from a'.symm.trans a]; exact hμ) (show ν < ν' by rw [r.2]; exact hμ')) (Nat.lt_irrefl _)
  -- corner, σ = μ, τ = ν
  · exact absurd (a.symm.trans (a'.trans (b'.symm.trans b))) (lt_ne hμ)
  · have m : μ = μ' := a.symm.trans a'
    have n : ν = ν' := b.symm.trans b'
    rw [← m] at v'; rw [← n] at u'
    exact fin (corner d x x' y z μ ν hq.1 hp.1 hμd hν (lt_ne hμ) u v u' v') m n
  · have m : μ = ν' := a.symm.trans a'
    have n : ν = μ' := b.symm.trans b'
    exact absurd (Nat.lt_trans (show μ < μ' by rw [← n]; exact hμ) (show μ' < μ by rw [m]; exact hμ')) (Nat.lt_irrefl _)
  · exact absurd (a.symm.trans (a'.trans (b'.symm.trans b))) (lt_ne hμ)
  -- corner, σ = ν, τ = μ
  · exact absurd (b.symm.trans (b'.trans (a'.symm.trans a))) (lt_ne hμ)
  · have m : μ = ν' := b.symm.trans b'
    have n : ν = μ' := a.symm.trans a'
    exact absurd (Nat.lt_trans (show μ < μ' by rw [← n]; exact hμ) (show μ' < μ by rw [m]; exact hμ')) (Nat.lt_irrefl _)
  · have m : μ = μ' := b.symm.trans b'
    have n : ν = ν' := a.symm.trans a'
    rw [← m] at u'; rw [← n] at v'
    exact fin (corner d x x' z y μ ν hq.1 hp.1 hμd hν (lt_ne hμ) v u v' u') m n
  · exact absurd (b.symm.trans (b'.trans (a'.symm.trans a))) (lt_ne hμ)
  -- parallel in direction ν
  · have r := parallel d x x' y z μ ν' hp.1 hμd hν' (fun e => hne ⟨e, a.trans b.symm⟩) u v u' v'
    exact absurd (Nat.lt_trans (show ν < μ by rw [show ν = μ' from a.symm.trans a', r.2]; exact hμ') hμ) (Nat.lt_irrefl _)
  · exact absurd (a'.symm.trans (a.trans (b.symm.trans b'))) (lt_ne hμ')
  · exact absurd (b'.symm.trans (b.trans (a.symm.trans a'))) (lt_ne hμ')
  · have r := parallel d x x' y z μ μ' hp.1 hμd hμd' (fun e => hne ⟨e, a.trans b.symm⟩) u v u' v'
    exact fin r.1 r.2 (a.symm.trans a')

/-! ## The plaquettes around a link -/

/-- Second direction below σ. -/
def lo (y : List Nat) (σ : Nat) : Nat → List (List Nat × Nat × Nat)
  | 0 => []
  | k + 1 => (y, k, σ) :: (dec k y, k, σ) :: lo y σ k

/-- Second direction above σ, in front of a given list. -/
def hi (y : List Nat) (σ : Nat) (B : List (List Nat × Nat × Nat)) : Nat → List (List Nat × Nat × Nat)
  | 0 => B
  | k + 1 => (y, σ, σ + 1 + k) :: (dec (σ + 1 + k) y, σ, σ + 1 + k) :: hi y σ B k

/-- The plaquettes around the link (y, σ) in dimension σ + 1 + m. -/
def Qs (y : List Nat) (σ m : Nat) : List (List Nat × Nat × Nat) := hi y σ (lo y σ σ) m

theorem lo_len (y : List Nat) (σ : Nat) : ∀ k, (lo y σ k).length = 2 * k
  | 0 => rfl
  | k + 1 => by show (lo y σ k).length + 1 + 1 = 2 * (k + 1); rw [lo_len y σ k]; rfl

theorem Qs_len (y : List Nat) (σ : Nat) : ∀ m, (Qs y σ m).length = 2 * (σ + m)
  | 0 => lo_len y σ σ
  | m + 1 => by show (Qs y σ m).length + 1 + 1 = 2 * (σ + m + 1); rw [Qs_len y σ m]; rfl

theorem lt_or {a k : Nat} (h : a < k + 1) : a = k ∨ a < k := by
  obtain ⟨r, hr⟩ := Nat.le.dest h
  cases r with
  | zero => exact Or.inl (Nat.succ.inj hr)
  | succ r => exact Or.inr (Nat.le.intro (Nat.succ.inj hr))

theorem lo_mem (y : List Nat) (σ ρ : Nat) : ∀ k, ρ < k → (y, ρ, σ) ∈ lo y σ k ∧ (dec ρ y, ρ, σ) ∈ lo y σ k
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, h => by
    cases lt_or h with
    | inl e => rw [e]; exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
    | inr l => exact ⟨List.Mem.tail _ (List.Mem.tail _ (lo_mem y σ ρ k l).1), List.Mem.tail _ (List.Mem.tail _ (lo_mem y σ ρ k l).2)⟩

theorem hi_base (y : List Nat) (σ : Nat) (B : List (List Nat × Nat × Nat)) (p : List Nat × Nat × Nat) (h : p ∈ B) : ∀ m, p ∈ hi y σ B m
  | 0 => h
  | m + 1 => List.Mem.tail _ (List.Mem.tail _ (hi_base y σ B p h m))

theorem hi_mem (y : List Nat) (σ : Nat) (B : List (List Nat × Nat × Nat)) (r : Nat) : ∀ m, r < m →
    (y, σ, σ + 1 + r) ∈ hi y σ B m ∧ (dec (σ + 1 + r) y, σ, σ + 1 + r) ∈ hi y σ B m
  | 0, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, h => by
    cases lt_or h with
    | inl e => rw [e]; exact ⟨List.Mem.head _, List.Mem.tail _ (List.Mem.head _)⟩
    | inr l => exact ⟨List.Mem.tail _ (List.Mem.tail _ (hi_mem y σ B r k l).1), List.Mem.tail _ (List.Mem.tail _ (hi_mem y σ B r k l).2)⟩

/-- **Every plaquette around a link is in the list of 2 (d - 1) members.** -/
theorem star (y : List Nat) (σ m : Nat) (p : List Nat × Nat × Nat) (hp : Pl (σ + 1 + m) p) (h : On y σ p) : p ∈ Qs y σ m := by
  obtain ⟨x, μ, ν⟩ := p
  have hμ : μ < ν := hp.2.1
  have hν : ν < σ + 1 + m := hp.2.2
  rcases h with ⟨a, u⟩ | ⟨a, u⟩
  · have a' : σ = μ := a
    rw [← a'] at hμ ⊢
    obtain ⟨r, hr⟩ := Nat.le.dest hμ
    have hr' : σ + 1 + r = ν := hr
    have hm : r < m := by
      rw [← hr'] at hν
      refine LibDobRatio.le_cancel (σ + 1) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hν (Nat.le_of_eq (Nat.add_comm _ _))))
      show r + 1 + (σ + 1) = σ + 1 + r + 1
      lib_nat
    have k := hi_mem y σ (lo y σ σ) r m hm
    rw [hr'] at k
    rcases u with u | u
    · rw [← show y = x from u]; exact k.1
    · have e : dec ν y = x := (congrArg (dec ν) u).trans (dec_inc x ν)
      rw [← e]; exact k.2
  · have a' : σ = ν := a
    rw [← a'] at hμ ⊢
    have k := lo_mem y σ μ σ hμ
    rcases u with u | u
    · rw [← show y = x from u]; exact hi_base y σ _ _ k.1 m
    · have e : dec μ y = x := (congrArg (dec μ) u).trans (dec_inc x μ)
      rw [← e]; exact hi_base y σ _ _ k.2 m

end LibLatBox

#print axioms LibLatBox.dec_inc
#print axioms LibLatBox.inc_inj
#print axioms LibLatBox.inc_len
#print axioms LibLatBox.tot_inc
#print axioms LibLatBox.ne_succ
#print axioms LibLatBox.ne_succ2
#print axioms LibLatBox.inc_ne
#print axioms LibLatBox.inc2_ne
#print axioms LibLatBox.inc_dir
#print axioms LibLatBox.lt_ne
#print axioms LibLatBox.corner
#print axioms LibLatBox.parallel
#print axioms LibLatBox.uniq
#print axioms LibLatBox.lo_len
#print axioms LibLatBox.Qs_len
#print axioms LibLatBox.lt_or
#print axioms LibLatBox.lo_mem
#print axioms LibLatBox.hi_base
#print axioms LibLatBox.hi_mem
#print axioms LibLatBox.star
