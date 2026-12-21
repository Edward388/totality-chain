/-
  lib/acc/AccShiftPoly.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (B), shifts):
  (1) the shifted polynomial shiftP e p with ev (shiftP e p) a = ev p (a + e) and at most |p| coefficients
  (ev_shiftP, len_shiftP; Horner with the linear factor X + e). (2) Sums are invariant under bijections: two
  duplicate-free lists with the same elements have the same sum of any function (sumN_same), so over the field
  elements a sum of f (s + e) over s equals the sum of f (sumN_shift).
    shiftP, ev_shiftP, len_shiftP, sum_eraseD, sumN_same, sumN_map, sumN_shift
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLineGlue

namespace LibAccShiftPoly
open DetChain LibRing LibPoly LibKumTower LibInterp LibAccMajVote LibAccCntPerm LibAccAffBij

section
variable {R : Type} (K : CRing R)

/-- The polynomial a ↦ p (a + e). -/
def shiftP (e : R) : List R → List R
  | [] => []
  | c :: p => addP K [c] (mulLin K (K.neg e) (shiftP e p))

theorem ev_shiftP (e a : R) : ∀ p : List R, ev K (shiftP K e p) a = ev K p (K.add a e)
  | [] => rfl
  | c :: p => by
    show ev K (addP K [c] (mulLin K (K.neg e) (shiftP K e p))) a = K.add c (K.mul (K.add a e) (ev K p (K.add a e)))
    rw [ev_addP, ev_mulLin, ev_shiftP e a p]
    show K.add (K.add c (K.mul a K.zero)) (K.mul (sub K a (K.neg e)) (ev K p (K.add a e))) = _
    unfold sub
    generalize ev K p (K.add a e) = v
    lib_ring

theorem len_shiftP (e : R) : ∀ p : List R, (shiftP K e p).length ≤ p.length
  | [] => Nat.le_refl 0
  | _ :: p => len_addP_le K _ _ _ (Nat.succ_le_succ (Nat.zero_le _))
      (Nat.le_trans (len_mulLin K _ _) (Nat.succ_le_succ (len_shiftP e p)))

end

section
variable {X : Type} [DecidableEq X]

theorem sum_eraseD (f : X → Nat) (a : X) : ∀ l : List X, a ∈ l → sumN f l = f a + sumN f (eraseD a l)
  | [], h => nomatch h
  | b :: l, h => by
    show f b + sumN f l = f a + sumN f (match decEq b a with | isTrue _ => l | isFalse _ => b :: eraseD a l)
    cases decEq b a with
    | isTrue e => subst e; rfl
    | isFalse hb =>
      cases h with
      | head => exact absurd rfl hb
      | tail _ h2 =>
        show _ = _ + (f b + sumN f (eraseD a l))
        rw [sum_eraseD f a l h2]
        exact Nat.add_left_comm _ _ _

/-- **Two duplicate-free lists with the same elements have the same sum.** -/
theorem sumN_same (f : X → Nat) : ∀ l1 l2 : List X, Dist l1 → Dist l2 →
    (∀ x, x ∈ l1 → x ∈ l2) → (∀ x, x ∈ l2 → x ∈ l1) → sumN f l1 = sumN f l2
  | [], [], _, _, _, _ => rfl
  | [], y :: _, _, _, _, h21 => nomatch h21 y (List.Mem.head _)
  | a :: l1, l2, ⟨h1, hd1⟩, hd2, h12, h21 => by
    rw [sum_eraseD f a l2 (h12 a (List.Mem.head _))]
    show f a + sumN f l1 = _
    rw [sumN_same f l1 (eraseD a l2) hd1 (dist_eraseD a l2 hd2)
      (fun x hx => mem_eraseD a x (h1 x hx) l2 (h12 x (List.Mem.tail _ hx)))
      (fun x hx => by
        have hm := h21 x (mem_eraseD_inv a x l2 hx)
        cases hm with
        | head => exact absurd rfl (eraseD_ne a a l2 hd2 hx)
        | tail _ h3 => exact h3)]

omit [DecidableEq X] in
theorem sumN_map {Y : Type} (f : Y → Nat) (φ : X → Y) : ∀ l : List X, sumN (fun x => f (φ x)) l = sumN f (l.map φ)
  | [] => rfl
  | x :: l => congrArg (f (φ x) + ·) (sumN_map f φ l)

end

variable {R : Type} (F : FFData R)

/-- **Shifting the summation variable over the field.** -/
theorem sumN_shift (f : R → Nat) (e : R) : sumN (fun s => f (F.K.add s e)) F.els = sumN f F.els := by
  letI : DecidableEq R := F.dec
  rw [sumN_map]
  refine sumN_same f _ F.els (dist_map _ (fun x y h => by
      have q1 : x = F.K.add (F.K.add x e) (F.K.neg e) := by lib_ring
      have q2 : y = F.K.add (F.K.add y e) (F.K.neg e) := by lib_ring
      rw [q1, q2, h]) F.els F.dist) F.dist (fun _ _ => F.comp _) (fun y _ => ?_)
  have q : y = F.K.add (F.K.add y (F.K.neg e)) e := by lib_ring
  rw [q]
  exact mem_map_of _ _ F.els (F.comp _)

end LibAccShiftPoly

#print axioms LibAccShiftPoly.ev_shiftP
#print axioms LibAccShiftPoly.len_shiftP
#print axioms LibAccShiftPoly.sum_eraseD
#print axioms LibAccShiftPoly.sumN_same
#print axioms LibAccShiftPoly.sumN_map
#print axioms LibAccShiftPoly.sumN_shift
