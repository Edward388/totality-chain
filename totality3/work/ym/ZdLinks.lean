/-
  ym/ZdLinks — T45, cycle 78 (Lad4 step 2): on Z^d each link lies in at most 2d plaquettes (2(d−1) in fact).

  Points are coordinate lists of length d; shf y ν adds 1 to coordinate ν. A plaquette is (y, a, b) with a < b < d;
  its links are (y, a), (y + e_a, b), (y + e_b, a), (y, b). For a link l = (x, μ):
    key l p = (other direction, side)    side = false iff x is the base point y
    keysAll d       the 2d keys (ν, s), ν < d
    key_inj         two plaquettes containing l with the same key are equal
    linkdeg_Zd      for any duplicate-free list of plaquettes in dimension d, |{p : l ∈ p}| ≤ 2d

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.InjCount

namespace ZdLinks

open YMChain Closure InjCount

def shf : List Nat → Nat → List Nat
  | [], _ => []
  | a :: x, 0 => (a + 1) :: x
  | a :: x, ν + 1 => a :: shf x ν

abbrev Lk := List Nat × Nat
abbrev Pq := List Nat × Nat × Nat

def linkIn (l : Lk) (p : Pq) : Bool :=
  decide (l = (p.1, p.2.1) ∨ l = (shf p.1 p.2.1, p.2.2) ∨ l = (shf p.1 p.2.2, p.2.1) ∨ l = (p.1, p.2.2))

def key (l : Lk) (p : Pq) : Nat × Bool :=
  (if l.2 = p.2.1 then p.2.2 else p.2.1, if l.1 = p.1 then false else true)

def keysAll : Nat → List (Nat × Bool)
  | 0 => []
  | d + 1 => (d, false) :: (d, true) :: keysAll d

theorem len_keysAll : ∀ d, (keysAll d).length = 2 * d
  | 0 => rfl
  | d + 1 => by show (keysAll d).length + 1 + 1 = 2 * (d + 1); rw [len_keysAll d, Nat.mul_succ]

theorem mem_keysAll (ν : Nat) (s : Bool) : ∀ d, ν < d → memL (ν, s) (keysAll d)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | d + 1, h => by
    cases Nat.lt_or_ge ν d with
    | inl hl => exact Or.inr (Or.inr (mem_keysAll ν s d hl))
    | inr hg =>
      have e : ν = d := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]
      cases s
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)

theorem shf_ne : ∀ (y : List Nat) (ν : Nat), ν < y.length → shf y ν ≠ y
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: y, 0, _ => fun e => by
    have := List.head_eq_of_cons_eq e
    exact Nat.succ_ne_self a this
  | a :: y, ν + 1, h => fun e => shf_ne y ν (Nat.lt_of_succ_lt_succ h) (List.tail_eq_of_cons_eq e)

theorem shf_inj : ∀ (y y' : List Nat) (ν : Nat), shf y ν = shf y' ν → y = y'
  | [], [], _, _ => rfl
  | [], _ :: _, 0, h => by cases h
  | [], _ :: _, _ + 1, h => by cases h
  | _ :: _, [], 0, h => by cases h
  | _ :: _, [], _ + 1, h => by cases h
  | a :: y, a' :: y', 0, h => by
    have e1 := List.head_eq_of_cons_eq h
    have e2 := List.tail_eq_of_cons_eq h
    rw [Nat.succ.inj e1, e2]
  | a :: y, a' :: y', ν + 1, h => by
    have e1 := List.head_eq_of_cons_eq h
    rw [e1, shf_inj y y' ν (List.tail_eq_of_cons_eq h)]

theorem len_shf : ∀ (y : List Nat) (ν : Nat), (shf y ν).length = y.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: y, ν + 1 => congrArg Nat.succ (len_shf y ν)

def valid (d : Nat) (p : Pq) : Prop := p.1.length = d ∧ p.2.1 < p.2.2 ∧ p.2.2 < d

theorem linkIn_cases (x : List Nat) (μ : Nat) (y : List Nat) (a b : Nat) (h : linkIn (x, μ) (y, a, b) = true) :
    (μ = a ∧ (x = y ∨ x = shf y b)) ∨ (μ = b ∧ (x = y ∨ x = shf y a)) := by
  have h' := of_decide_eq_true h
  rcases h' with e | e | e | e
  · cases e; exact Or.inl ⟨rfl, Or.inl rfl⟩
  · cases e; exact Or.inr ⟨rfl, Or.inr rfl⟩
  · cases e; exact Or.inl ⟨rfl, Or.inr rfl⟩
  · cases e; exact Or.inr ⟨rfl, Or.inl rfl⟩

theorem side_eq (x y : List Nat) (ν : Nat) (hν : ν < y.length) (h : x = y ∨ x = shf y ν) (y' : List Nat)
    (hν' : ν < y'.length) (h' : x = y' ∨ x = shf y' ν)
    (hs : (if x = y then false else true) = (if x = y' then false else true)) : y = y' := by
  by_cases e : x = y
  · by_cases e' : x = y'
    · exact e.symm.trans e'
    · rw [MaskSum.ip e, MaskSum.ineg e'] at hs; exact absurd hs Bool.noConfusion
  · by_cases e' : x = y'
    · rw [MaskSum.ineg e, MaskSum.ip e'] at hs; exact absurd hs Bool.noConfusion
    · have h1 : x = shf y ν := h.resolve_left e
      have h2 : x = shf y' ν := h'.resolve_left e'
      exact shf_inj y y' ν (h1.symm.trans h2)

/-- **Injectivity of the key.** -/
theorem key_inj (d : Nat) (l : Lk) (p p' : Pq) (hp : valid d p) (hp' : valid d p')
    (h1 : linkIn l p = true) (h2 : linkIn l p' = true) (hk : key l p = key l p') : p = p' := by
  obtain ⟨y, a, b⟩ := p
  obtain ⟨y', a', b'⟩ := p'
  obtain ⟨x, μ⟩ := l
  obtain ⟨hy, hab, hb⟩ := hp
  obtain ⟨hy', hab', hb'⟩ := hp'
  simp only at hy hab hb hy' hab' hb'
  have k1 : (if μ = a then b else a) = (if μ = a' then b' else a') := congrArg Prod.fst hk
  have k2 : (if x = y then false else true) = (if x = y' then false else true) := congrArg Prod.snd hk
  have hbl : b < y.length := by rw [hy]; exact hb
  have hal : a < y.length := Nat.lt_trans hab hbl
  have hbl' : b' < y'.length := by rw [hy']; exact hb'
  have hal' : a' < y'.length := Nat.lt_trans hab' hbl'
  rcases linkIn_cases x μ y a b h1 with ⟨ea, ex⟩ | ⟨eb, ex⟩ <;>
    rcases linkIn_cases x μ y' a' b' h2 with ⟨ea', ex'⟩ | ⟨eb', ex'⟩
  · -- μ = a = a'
    rw [MaskSum.ip ea, MaskSum.ip ea'] at k1
    have eaa : a = a' := ea.symm.trans ea'
    rw [← k1] at ex'
    have hyy := side_eq x y b hbl ex y' (by rw [k1]; exact hbl') ex' k2
    rw [hyy, eaa, k1]
  · -- μ = a, μ = b'
    have hμa' : ¬ μ = a' := fun h => by rw [eb'] at h; rw [h] at hab'; exact Nat.lt_irrefl _ hab'
    rw [MaskSum.ip ea, MaskSum.ineg hμa'] at k1
    have c1 : a < b' := Nat.lt_trans hab (by rw [k1]; exact hab')
    rw [← ea, ← eb'] at c1
    exact absurd c1 (Nat.lt_irrefl μ)
  · -- μ = b, μ = a'
    have hμa : ¬ μ = a := fun h => by rw [eb] at h; rw [h] at hab; exact Nat.lt_irrefl _ hab
    rw [MaskSum.ineg hμa, MaskSum.ip ea'] at k1
    have c1 : a' < b := Nat.lt_trans hab' (by rw [← k1]; exact hab)
    rw [← ea', ← eb] at c1
    exact absurd c1 (Nat.lt_irrefl μ)
  · -- μ = b = b'
    have hμa : ¬ μ = a := fun h => by rw [eb] at h; rw [h] at hab; exact Nat.lt_irrefl _ hab
    have hμa' : ¬ μ = a' := fun h => by rw [eb'] at h; rw [h] at hab'; exact Nat.lt_irrefl _ hab'
    rw [MaskSum.ineg hμa, MaskSum.ineg hμa'] at k1
    have ebb : b = b' := eb.symm.trans eb'
    rw [← k1] at ex'
    have hyy := side_eq x y a hal ex y' (by rw [k1]; exact hal') ex' k2
    rw [hyy, ebb, k1]

theorem key_mem (d : Nat) (l : Lk) (p : Pq) (hp : valid d p) : memL (key l p) (keysAll d) := by
  obtain ⟨y, a, b⟩ := p
  obtain ⟨_, hab, hb⟩ := hp
  show memL (if l.2 = a then b else a, if l.1 = y then false else true) (keysAll d)
  apply mem_keysAll
  by_cases e : l.2 = a
  · rw [MaskSum.ip e]; exact hb
  · rw [MaskSum.ineg e]; exact Nat.lt_trans hab hb

/-- **Each link lies in at most 2d plaquettes.** -/
theorem linkdeg_Zd (d : Nat) (l : Lk) (P : List Pq) (hnd : nodupL P) (hv : ∀ p, memL p P → valid d p) :
    cnt (P.map (linkIn l)) ≤ 2 * d := by
  rw [← len_keysAll d]
  exact count_inj (linkIn l) (key l) P (keysAll d) hnd (fun p hp _ => key_mem d l p (hv p hp))
    (fun p p' hp hp' h1 h2 hk => key_inj d l p p' (hv p hp) (hv p' hp') h1 h2 hk)

end ZdLinks

#print axioms ZdLinks.key_inj
#print axioms ZdLinks.linkdeg_Zd
