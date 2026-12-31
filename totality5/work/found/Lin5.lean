/-
  T190 (Lindström), part 5. found/Lin5 — blocks of quantifiers in
  de Bruijn form: extending a valuation by a list of values, ∀ over m
  variables, the list of the m newest variables, and the pairing formula
  "G p x_i y_i for all i < m" used to say that a coded partial map preserves
  a relation of arity m.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Lin4

namespace Found

namespace Lind

open FO FOCT

section T

variable {D : Type}

def extL (v : Nat → D) : List D → Nat → D
  | [] => v
  | d :: ds => extL (ext v d) ds

def allN : Nat → Fm → Fm
  | 0, φ => φ
  | m + 1, φ => .all (allN m φ)

def idxL : Nat → List Nat
  | 0 => []
  | m + 1 => m :: idxL m

def shiftL (j : Nat) : List Nat → List Nat
  | [] => []
  | i :: l => (i + j) :: shiftL j l

theorem sat_allN (R : Nat → List D → Prop) (φ : Fm) : (m : Nat) → (v : Nat → D) →
    (Sat R (allN m φ) v ↔ ∀ ds : List D, lenB ds = m → Sat R φ (extL v ds))
  | 0, _ => ⟨fun h ds e => match ds, e with
      | [], _ => h,
    fun h => h [] rfl⟩
  | m + 1, v => ⟨fun h ds e => match ds, e with
      | d :: ds, e => (sat_allN R φ m (ext v d)).1 (h d) ds (Nat.succ.inj e),
    fun h d => (sat_allN R φ m (ext v d)).2 (fun ds e => h (d :: ds) (congrArg (· + 1) e))⟩

theorem extL_off (v : Nat → D) : (ds : List D) → (i : Nat) → extL v ds (i + lenB ds) = v i
  | [], _ => rfl
  | d :: ds, i => by
    show extL (ext v d) ds ((i + lenB ds) + 1) = v i
    have h := extL_off (ext v d) ds (i + 1)
    rw [Nat.succ_add] at h
    exact h

theorem map_idx (v : Nat → D) : (ds : List D) → mapD (extL v ds) (idxL (lenB ds)) = ds
  | [] => rfl
  | d :: ds => by
    show extL (ext v d) ds (lenB ds) :: mapD (extL (ext v d) ds) (idxL (lenB ds)) = d :: ds
    have h0 : extL (ext v d) ds (lenB ds) = d := by
      have := extL_off (ext v d) ds 0
      rw [Nat.zero_add] at this
      exact this
    rw [h0, map_idx (ext v d) ds]

theorem map_shift (u : Nat → D) (ys : List D) : (l : List Nat) → mapD (extL u ys) (shiftL (lenB ys) l) = mapD u l
  | [] => rfl
  | i :: l => by
    show extL u ys (i + lenB ys) :: mapD (extL u ys) (shiftL (lenB ys) l) = u i :: mapD u l
    rw [extL_off, map_shift u ys l]

/-- the newest m variables in order, and the m before them -/
def ysL (m : Nat) : List Nat := idxL m
def xsL (m : Nat) : List Nat := shiftL m (idxL m)

theorem map_ys (u : Nat → D) (ys : List D) : mapD (extL u ys) (ysL (lenB ys)) = ys := map_idx u ys

theorem map_xs (v : Nat → D) (xs ys : List D) (e : lenB xs = lenB ys) :
    mapD (extL (extL v xs) ys) (xsL (lenB ys)) = xs := by
  show mapD (extL (extL v xs) ys) (shiftL (lenB ys) (idxL (lenB ys))) = xs
  rw [map_shift, ← e, map_idx]

theorem extL_lt (u u' : Nat → D) : (ds : List D) → ∀ i, i < lenB ds → extL u ds i = extL u' ds i
  | [], _, h => (Nat.not_lt_zero _ h).elim
  | d :: ds, i, h => match Nat.decEq i (lenB ds) with
    | isTrue e => by
      show extL (ext u d) ds i = extL (ext u' d) ds i
      have h1 := extL_off (ext u d) ds 0
      have h2 := extL_off (ext u' d) ds 0
      rw [Nat.zero_add] at h1 h2
      rw [e, h1, h2]; rfl
    | isFalse ne => extL_lt (ext u d) (ext u' d) ds i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne)

theorem len_fst {X Y : Type} : (l : List (X × Y)) → lenB (fstL l) = lenB l
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_fst l)

theorem len_snd {X Y : Type} : (l : List (X × Y)) → lenB (sndL l) = lenB l
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_snd l)

/-- the i-th newest values of the two lists come from one pair -/
theorem pair_ix {X Y : Type} (u : Nat → X) (w : Nat → Y) : (l : List (X × Y)) → ∀ i, i < lenB l →
    (extL u (fstL l) i, extL w (sndL l) i) ∈ l
  | [], _, h => (Nat.not_lt_zero _ h).elim
  | p :: l, i, h => match Nat.decEq i (lenB l) with
    | isTrue e => by
      show (extL (ext u p.1) (fstL l) i, extL (ext w p.2) (sndL l) i) ∈ p :: l
      have h1 := extL_off (ext u p.1) (fstL l) 0
      have h2 := extL_off (ext w p.2) (sndL l) 0
      rw [Nat.zero_add, len_fst] at h1
      rw [Nat.zero_add, len_snd] at h2
      rw [e, h1, h2]
      exact .head _
    | isFalse ne => .tail _ (pair_ix (ext u p.1) (ext w p.2) l i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) ne))

/-- "G p x_i y_i for all i < m" with p the variable 2m -/
def pairsF (gS m : Nat) : Fm := conjL (lmap (fun i => Fm.atom gS [m + m, i + m, i]) (rangeL m))

/-- the coded partial map p preserves the relation (symbol cA on the left, cB on the right) of arity m -/
def presF (gS cA cB m : Nat) : Fm :=
  .all (allN m (allN m (.imp (pairsF gS m) (NBGc.iffF (.atom cA (xsL m)) (.atom cB (ysL m))))))

theorem mem_range : (m : Nat) → ∀ i, i ∈ rangeL m → i < m
  | 0, _, h => nomatch h
  | m + 1, i, h => by
    cases h with
    | head => exact Nat.lt_succ_self m
    | tail _ h' => exact Nat.lt_succ_of_lt (mem_range m i h')

theorem sat_pairsF (R : Nat → List D → Prop) (gS m : Nat) (v : Nat → D) :
    Sat R (pairsF gS m) v ↔ ∀ i, i < m → R gS [v (m + m), v (i + m), v i] :=
  (sat_conjL R _ v).trans ⟨fun h i hi => h _ (lmap_mem _ _ (range_mem m i hi)),
    fun h x hx => match mem_lmap _ hx with
      | ⟨i, hi, e⟩ => by rw [e]; exact h i (mem_range m i hi)⟩

end T

/-- the semantic content of presF -/
theorem sat_presF {D : Type} (R : Nat → List D → Prop) (gS cA cB m : Nat) (v : Nat → D) :
    Sat R (presF gS cA cB m) v ↔ ∀ (p : D) (xs ys : List D), lenB xs = m → lenB ys = m →
      (∀ i, i < m → R gS [p, extL (ext v p) xs i, extL (ext v p) ys i]) → (R cA xs ↔ R cB ys) := by
  constructor
  · intro h p xs ys ex ey hp
    have h1 := (sat_allN R _ m _).1 (h p) xs ex
    have h2 := (sat_allN R _ m _).1 h1 ys ey
    have hpv : extL (extL (ext v p) xs) ys (m + m) = p := by
      have a1 := extL_off (extL (ext v p) xs) ys m
      have a2 := extL_off (ext v p) xs 0
      rw [ey] at a1
      rw [Nat.zero_add, ex] at a2
      rw [a1, a2]; rfl
    have hg := h2 ((sat_pairsF R gS m _).2 (fun i hi => by
      have a1 := extL_off (extL (ext v p) xs) ys i
      rw [ey] at a1
      rw [hpv, a1, extL_lt (extL (ext v p) xs) (ext v p) ys i (by rw [ey]; exact hi)]
      exact hp i hi))
    have mx := map_xs (ext v p) xs ys (ex.trans ey.symm)
    have my := map_ys (extL (ext v p) xs) ys
    rw [ey] at mx my
    have hx : Sat R (Fm.atom cA (xsL m)) (extL (extL (ext v p) xs) ys) ↔ R cA xs := by
      show R cA (mapD _ (xsL m)) ↔ _
      rw [mx]
    have hy : Sat R (Fm.atom cB (ysL m)) (extL (extL (ext v p) xs) ys) ↔ R cB ys := by
      show R cB (mapD _ (ysL m)) ↔ _
      rw [my]
    exact ⟨fun a => hy.1 (hg.1 (hx.2 a)), fun b => hx.1 (hg.2 (hy.2 b))⟩
  · intro h p
    refine (sat_allN R _ m _).2 (fun xs ex => (sat_allN R _ m _).2 (fun ys ey hg => ?_))
    have hpv : extL (extL (ext v p) xs) ys (m + m) = p := by
      have a1 := extL_off (extL (ext v p) xs) ys m
      have a2 := extL_off (ext v p) xs 0
      rw [ey] at a1
      rw [Nat.zero_add, ex] at a2
      rw [a1, a2]; rfl
    have pr := (sat_pairsF R gS m _).1 hg
    have e := h p xs ys ex ey (fun i hi => by
      have q := pr i hi
      have a1 := extL_off (extL (ext v p) xs) ys i
      rw [ey] at a1
      rw [hpv, a1, extL_lt (extL (ext v p) xs) (ext v p) ys i (by rw [ey]; exact hi)] at q
      exact q)
    have mx := map_xs (ext v p) xs ys (ex.trans ey.symm)
    have my := map_ys (extL (ext v p) xs) ys
    rw [ey] at mx my
    show (R cA (mapD _ (xsL m)) → R cB (mapD _ (ysL m))) ∧ (R cB (mapD _ (ysL m)) → R cA (mapD _ (xsL m)))
    rw [mx, my]
    exact ⟨e.1, e.2⟩


end Lind

end Found

#print axioms Found.Lind.sat_allN
#print axioms Found.Lind.extL_off
#print axioms Found.Lind.map_idx
#print axioms Found.Lind.map_shift
#print axioms Found.Lind.map_xs
#print axioms Found.Lind.extL_lt
#print axioms Found.Lind.pair_ix
#print axioms Found.Lind.sat_pairsF
#print axioms Found.Lind.sat_presF
#print axioms Found.Lind.map_ys
#print axioms Found.Lind.len_fst
#print axioms Found.Lind.len_snd
#print axioms Found.Lind.mem_range
