/-
  hodge/EvenThird.lean — T41 cycle 928 (goal G620): for every even q ≥ 4 and a > 0 the μ_q-orbit character at
  k = 3a,
    QFam(q, 3a, a) = [a + i·3a (i < q)] ⊔ [3qa − qa]   at m = 3qa,
  contains Triple(a) = {a, m/2 + a, m − 2a} (the members i = 0, q/2, q − 1) and therefore decomposes
  (the rest is balanced by BalAppend.bal_cancel). Computation: q = 4, 6, 8 (k < 25) — k = 3a is always decomposable
  for even q; for q = 5 it is not (k = 6, a = 2).

  Lean 4 core plus hodge/HalfKDec (gl_snoc, app_assoc', mem_all_right), hodge/SplitFalse (split_false, mem_left,
  rev3), hodge/IndecPerm (bal_perm, indec_perm), hodge/Triple (triple_bal), hodge/QFam (qfam_bal).
-/
import hodge.HalfKDec

namespace EvenThird
open Indecomp PermSum QFam SplitFalse BalAppend HalfKDec

theorem gl_add (g : Nat → Nat) (m : Nat) : ∀ n, gl g (n + m) = gl (fun i => g (i + m)) n ++ gl g m
  | 0 => by rw [Nat.zero_add]; rfl
  | n + 1 => by
    rw [show n + 1 + m = (n + m) + 1 by lib_nat]
    show g (n + m) :: gl g (n + m) = g (n + m) :: (gl (fun i => g (i + m)) n ++ gl g m)
    rw [gl_add g m n]

theorem triple_bal' (h a : Nat) (hh : 0 < h) (ha0 : 0 < a) (hah : a < h) :
    bal (h + h) [a, h + a, (h + h) - (a + a)] = true := by
  cases h with
  | zero => exact absurd hh (Nat.lt_irrefl 0)
  | succ h0 => exact Triple.triple_bal h0 a ha0 hah

theorem not_indec_of_perm (m : Nat) {c c' : List Nat} (hp : c.Perm c') (h : indec m c' = false) : indec m c = false := by
  cases hc : indec m c with
  | false => rfl
  | true => rw [IndecPerm.indec_perm m hp hc] at h; exact nomatch h

/-- **Even q ≥ 4, k = 3a: the orbit character decomposes.** q = 2r + 4. -/
theorem even_third (r a : Nat) (ha : 0 < a) :
    indec ((2 * r + 4) * (3 * a)) (gl (fun i => a + i * (3 * a)) (2 * r + 4) ++ [(2 * r + 4) * (3 * a) - (2 * r + 4) * a]) = false := by
  have hak : a < 3 * a := by
    rw [show 3 * a = a + (a + a) by lib_nat]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le ha (Nat.le_add_right a a))
  have hc := qfam_bal (2 * r + 4) (3 * a) a (Nat.succ_pos _) ha hak
  generalize hL : (2 * r + 4) * (3 * a) - (2 * r + 4) * a = L at hc ⊢
  let g : Nat → Nat := fun i => a + i * (3 * a)
  have e : gl g (2 * r + 4) ++ [L]
      = g (2 * r + 3) :: (gl (fun i => g (i + (r + 3))) r ++ g (r + 2) :: (gl (fun i => g (i + 1)) (r + 1) ++ g 0 :: [L])) := by
    show g (2 * r + 3) :: gl g (2 * r + 3) ++ [L] = _
    rw [show 2 * r + 3 = r + (r + 3) by lib_nat, gl_add g (r + 3) r]
    show g (r + (r + 3)) :: ((gl (fun i => g (i + (r + 3))) r ++ (g (r + 2) :: gl g (r + 2))) ++ [L]) = _
    rw [gl_snoc g (r + 1), show r + (r + 3) = 2 * r + 3 by lib_nat, app_assoc']
    show g (2 * r + 3) :: (gl (fun i => g (i + (r + 3))) r ++ g (r + 2) :: ((gl (fun i => g (i + 1)) (r + 1) ++ [g 0]) ++ [L])) = _
    rw [app_assoc']; rfl
  have hc' : bal ((2 * r + 4) * (3 * a)) (gl g (2 * r + 4) ++ [L]) = true := hc
  show indec ((2 * r + 4) * (3 * a)) (gl g (2 * r + 4) ++ [L]) = false
  rw [e] at hc' ⊢
  generalize gl (fun i => g (i + (r + 3))) r = X at hc' ⊢
  generalize gl (fun i => g (i + 1)) (r + 1) = Y at hc' ⊢
  -- permute the three Triple members to the front
  have p1 : List.Perm (X ++ g (r + 2) :: (Y ++ g 0 :: [L])) (g (r + 2) :: g 0 :: ((X ++ Y) ++ [L])) := by
    refine List.Perm.trans List.perm_middle (List.Perm.cons _ ?_)
    rw [← app_assoc']
    exact List.perm_middle
  have pc : List.Perm (g (2 * r + 3) :: (X ++ g (r + 2) :: (Y ++ g 0 :: [L])))
      ([g (2 * r + 3), g (r + 2), g 0] ++ ((X ++ Y) ++ [L])) := List.Perm.cons _ p1
  have hm : (2 * r + 4) * (3 * a) = (r + 2) * (3 * a) + (r + 2) * (3 * a) := by lib_nat
  have hpos : 0 < (r + 2) * (3 * a) := Nat.mul_pos (Nat.succ_pos _) (Nat.lt_of_lt_of_le ha (Nat.le_of_lt hak))
  have hlt : a < (r + 2) * (3 * a) := Nat.lt_of_lt_of_le hak (by
    have := Nat.mul_le_mul_right (3 * a) (show 1 ≤ r + 2 from Nat.succ_le_succ (Nat.zero_le _))
    rw [Nat.one_mul] at this; exact this)
  have tb := triple_bal' _ a hpos ha hlt
  have e1 : (r + 2) * (3 * a) + a = g (r + 2) := by show _ = a + (r + 2) * (3 * a); lib_nat
  have e2 : (r + 2) * (3 * a) + (r + 2) * (3 * a) - (a + a) = g (2 * r + 3) := by
    show _ = a + (2 * r + 3) * (3 * a)
    rw [show (r + 2) * (3 * a) + (r + 2) * (3 * a) = (a + (2 * r + 3) * (3 * a)) + (a + a) by lib_nat]
    exact ModHand.add_sub' _ _
  have e0 : g 0 = a := by show a + 0 * (3 * a) = a; lib_nat
  rw [e1, e2, ← hm] at tb
  have tb' : bal ((2 * r + 4) * (3 * a)) [g 0, g (r + 2), g (2 * r + 3)] = true := by rw [e0]; exact tb
  have hA : bal ((2 * r + 4) * (3 * a)) [g (2 * r + 3), g (r + 2), g 0] = true := by
    rw [← tb']; exact IndecPerm.bal_perm _ (rev3 _ _ _)
  have hAB : bal ((2 * r + 4) * (3 * a)) ([g (2 * r + 3), g (r + 2), g 0] ++ ((X ++ Y) ++ [L])) = true := by
    rw [← IndecPerm.bal_perm _ pc]; exact hc'
  have hB := bal_cancel _ _ _ hA hAB
  apply not_indec_of_perm _ pc
  exact split_false _ _ _ _ (mem_left _ _ _ _ (mem_left _ _ _ _ (mem_left _ _ _ _ (mem_all_right _))))
    (fun h => nomatch h) (fun h => by
      cases X with
      | nil => cases Y with
        | nil => exact nomatch h
        | cons _ _ => exact nomatch h
      | cons _ _ => exact nomatch h) hA hB

/-- **Even q ≥ 6, 2k = 3a (k = 3b, a = 2b): the orbit character decomposes.** q = 2r + 6; the Triple members are
    i = 0, q/2, q − 2. (For q = 4 the members q/2 and q − 2 coincide; that case is SplitFalse.q4_twothird.) -/
theorem even_twothird (r b : Nat) (hb : 0 < b) :
    indec ((2 * r + 6) * (3 * b)) (gl (fun i => 2 * b + i * (3 * b)) (2 * r + 6) ++ [(2 * r + 6) * (3 * b) - (2 * r + 6) * (2 * b)]) = false := by
  have hak : 2 * b < 3 * b := by
    rw [show 3 * b = 2 * b + b by lib_nat]; exact Nat.lt_add_of_pos_right hb
  have ha : 0 < 2 * b := Nat.mul_pos (Nat.succ_pos 1) hb
  have hc := qfam_bal (2 * r + 6) (3 * b) (2 * b) (Nat.succ_pos _) ha hak
  generalize hL : (2 * r + 6) * (3 * b) - (2 * r + 6) * (2 * b) = L at hc ⊢
  let g : Nat → Nat := fun i => 2 * b + i * (3 * b)
  have e : gl g (2 * r + 6) ++ [L]
      = g (2 * r + 5) :: g (2 * r + 4) :: (gl (fun i => g (i + (r + 4))) r ++ g (r + 3) :: (gl (fun i => g (i + 1)) (r + 2) ++ g 0 :: [L])) := by
    show g (2 * r + 5) :: g (2 * r + 4) :: gl g (2 * r + 4) ++ [L] = _
    rw [show 2 * r + 4 = r + (r + 4) by lib_nat, gl_add g (r + 4) r]
    show g (2 * r + 5) :: g (r + (r + 4)) :: ((gl (fun i => g (i + (r + 4))) r ++ (g (r + 3) :: gl g (r + 3))) ++ [L]) = _
    rw [gl_snoc g (r + 2), show r + (r + 4) = 2 * r + 4 by lib_nat, app_assoc']
    show g (2 * r + 5) :: g (2 * r + 4) :: (gl (fun i => g (i + (r + 4))) r ++ g (r + 3) :: ((gl (fun i => g (i + 1)) (r + 2) ++ [g 0]) ++ [L])) = _
    rw [app_assoc']; rfl
  have hc' : bal ((2 * r + 6) * (3 * b)) (gl g (2 * r + 6) ++ [L]) = true := hc
  show indec ((2 * r + 6) * (3 * b)) (gl g (2 * r + 6) ++ [L]) = false
  rw [e] at hc' ⊢
  generalize gl (fun i => g (i + (r + 4))) r = X at hc' ⊢
  generalize gl (fun i => g (i + 1)) (r + 2) = Y at hc' ⊢
  have p1 : List.Perm (X ++ g (r + 3) :: (Y ++ g 0 :: [L])) (g (r + 3) :: g 0 :: ((X ++ Y) ++ [L])) := by
    refine List.Perm.trans List.perm_middle (List.Perm.cons _ ?_)
    rw [← app_assoc']
    exact List.perm_middle
  have p2 : List.Perm (g (2 * r + 5) :: g (r + 3) :: g 0 :: ((X ++ Y) ++ [L]))
      (g (r + 3) :: g 0 :: g (2 * r + 5) :: ((X ++ Y) ++ [L])) :=
    (List.perm_middle (a := g (2 * r + 5)) (l₁ := [g (r + 3), g 0]) (l₂ := (X ++ Y) ++ [L])).symm
  have pc : List.Perm (g (2 * r + 5) :: g (2 * r + 4) :: (X ++ g (r + 3) :: (Y ++ g 0 :: [L])))
      ([g (2 * r + 4), g (r + 3), g 0] ++ (g (2 * r + 5) :: ((X ++ Y) ++ [L]))) :=
    List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.trans (List.Perm.cons _ p1) p2))
  have hm : (2 * r + 6) * (3 * b) = (r + 3) * (3 * b) + (r + 3) * (3 * b) := by lib_nat
  have hpos : 0 < (r + 3) * (3 * b) := Nat.mul_pos (Nat.succ_pos _) (Nat.lt_of_lt_of_le ha (Nat.le_of_lt hak))
  have hlt : 2 * b < (r + 3) * (3 * b) := Nat.lt_of_lt_of_le hak (by
    have := Nat.mul_le_mul_right (3 * b) (show 1 ≤ r + 3 from Nat.succ_le_succ (Nat.zero_le _))
    rw [Nat.one_mul] at this; exact this)
  have tb := triple_bal' _ (2 * b) hpos ha hlt
  have e1 : (r + 3) * (3 * b) + 2 * b = g (r + 3) := by show _ = 2 * b + (r + 3) * (3 * b); lib_nat
  have e2 : (r + 3) * (3 * b) + (r + 3) * (3 * b) - (2 * b + 2 * b) = g (2 * r + 4) := by
    show _ = 2 * b + (2 * r + 4) * (3 * b)
    rw [show (r + 3) * (3 * b) + (r + 3) * (3 * b) = (2 * b + (2 * r + 4) * (3 * b)) + (2 * b + 2 * b) by lib_nat]
    exact ModHand.add_sub' _ _
  have e0 : g 0 = 2 * b := by show 2 * b + 0 * (3 * b) = 2 * b; lib_nat
  rw [e1, e2, ← hm] at tb
  have tb' : bal ((2 * r + 6) * (3 * b)) [g 0, g (r + 3), g (2 * r + 4)] = true := by rw [e0]; exact tb
  have hA : bal ((2 * r + 6) * (3 * b)) [g (2 * r + 4), g (r + 3), g 0] = true := by
    rw [← tb']; exact IndecPerm.bal_perm _ (rev3 _ _ _)
  have hAB : bal ((2 * r + 6) * (3 * b)) ([g (2 * r + 4), g (r + 3), g 0] ++ (g (2 * r + 5) :: ((X ++ Y) ++ [L]))) = true := by
    rw [← IndecPerm.bal_perm _ pc]; exact hc'
  have hB := bal_cancel _ _ _ hA hAB
  apply not_indec_of_perm _ pc
  exact split_false _ _ _ _ (mem_left _ _ _ _ (mem_left _ _ _ _ (mem_left _ _ _ _ (mem_all_right _))))
    (fun h => nomatch h) (fun h => nomatch h) hA hB

end EvenThird

#print axioms EvenThird.gl_add
#print axioms EvenThird.not_indec_of_perm
#print axioms EvenThird.even_third
#print axioms EvenThird.even_twothird
