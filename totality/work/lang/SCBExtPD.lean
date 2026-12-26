/-
  lang/SCBExtPD — SC_MAP step S4d on the exterior model (Poincaré duality of Λ^*(R^(2g))). With top = e_(3…3) the
  top class and σ the digit involution 0 ↔ 3, 1 ↔ 2 of lang/SCBExtStar, the cup product pairs e_s with e_(σ s) to
  ±e_top and kills every other pairing into the top degree:
      bmL s (σ s) = top,   bmS s (σ s)^2 = 1                                                    (pd_list, pd_unit)
      bmL s t = top  ⇒  t = σ s  or  bmS s t = 0                                                    (pd_other)
  so the pairing matrix in the basis e_s is a signed permutation matrix (perfect pairing).
    top, n03, n13, n23, pr_sd, pm_sd_sq, pr3, pd_list, pd_unit, pd_other
  Lean 4 core plus lang/SCBExtStar and lang/SCBExtMul; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtStar
import lang.SCBExtMul

namespace SCBExtPD

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtStar

/-- the top digit list (3, …, 3). -/
def top : Nat → List Nat
  | 0 => []
  | g + 1 => 3 :: top g

theorem n03 (h : (0 : Nat) = 3) : False := Nat.noConfusion h
theorem n13 (h : (1 : Nat) = 3) : False := Nat.noConfusion h (fun h1 => Nat.noConfusion h1)
theorem n23 (h : (2 : Nat) = 3) : False := Nat.noConfusion h (fun h1 => Nat.noConfusion h1 (fun h2 => Nat.noConfusion h2))

theorem pr_sd : ∀ a : Nat, a < 4 → pr a (sd a) = 3
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | a + 4, h => (lt4_absurd a h).elim

theorem pd_list : ∀ g s, Valid g s → bmL s (sig s) = top g
  | 0, [], _ => rfl
  | 0, _ :: _, h => False.elim h
  | _ + 1, [], h => False.elim h
  | g + 1, a :: s, h => by
    have h' : a < 4 ∧ Valid g s := h
    show pr a (sd a) :: bmL s (sig s) = 3 :: top g
    rw [pr_sd a h'.1, pd_list g s h'.2]

section
variable {R : Type} (K : CRing R)

theorem pm_sd_sq : ∀ a : Nat, a < 4 → K.mul (pm K a (sd a)) (pm K a (sd a)) = K.one
  | 0, _ => by
    show K.mul (K.one) (K.one) = K.one
    lib_ring
  | 1, _ => by
    show K.mul (K.one) (K.one) = K.one
    lib_ring
  | 2, _ => by
    show K.mul (K.neg K.one) (K.neg K.one) = K.one
    lib_ring
  | 3, _ => by
    show K.mul (K.one) (K.one) = K.one
    lib_ring
  | a + 4, h => (lt4_absurd a h).elim

/-- **e_s and e_(σ s) pair to a unit.** -/
theorem pd_unit : ∀ g s, Valid g s → K.mul (bmS K s (sig s)) (bmS K s (sig s)) = K.one
  | 0, [], _ => by
    show K.mul K.one K.one = K.one
    lib_ring
  | 0, _ :: _, h => False.elim h
  | _ + 1, [], h => False.elim h
  | g + 1, a :: s, h => by
    have h' : a < 4 ∧ Valid g s := h
    show K.mul (K.mul (K.mul (pm K a (sd a)) (par K (D s * dgd (sd a)))) (bmS K s (sig s)))
      (K.mul (K.mul (pm K a (sd a)) (par K (D s * dgd (sd a)))) (bmS K s (sig s))) = K.one
    have e : K.mul (K.mul (K.mul (pm K a (sd a)) (par K (D s * dgd (sd a)))) (bmS K s (sig s)))
        (K.mul (K.mul (pm K a (sd a)) (par K (D s * dgd (sd a)))) (bmS K s (sig s)))
        = K.mul (K.mul (K.mul (pm K a (sd a)) (pm K a (sd a))) (K.mul (par K (D s * dgd (sd a))) (par K (D s * dgd (sd a)))))
            (K.mul (bmS K s (sig s)) (bmS K s (sig s))) := by
      lib_ring
    rw [e, pm_sd_sq K a h'.1, par_sq K (D s * dgd (sd a)), pd_unit g s h'.2]
    lib_ring

/-- one digit: a product of digits that is the top digit is the dual pair or has sign 0. -/
theorem pr3 : ∀ a b : Nat, a < 4 → b < 4 → pr a b = 3 → b = sd a ∨ pm K a b = K.zero
  | 0, 0, _, _, h => (n03 h).elim
  | 0, 1, _, _, h => (n13 h).elim
  | 0, 2, _, _, h => (n23 h).elim
  | 0, 3, _, _, _ => Or.inl rfl
  | 0, b + 4, _, hb, _ => (lt4_absurd b hb).elim
  | 1, 0, _, _, h => (n13 h).elim
  | 1, 1, _, _, h => (n13 h).elim
  | 1, 2, _, _, _ => Or.inl rfl
  | 1, 3, _, _, _ => Or.inr rfl
  | 1, b + 4, _, hb, _ => (lt4_absurd b hb).elim
  | 2, 0, _, _, h => (n23 h).elim
  | 2, 1, _, _, _ => Or.inl rfl
  | 2, 2, _, _, h => (n23 h).elim
  | 2, 3, _, _, _ => Or.inr rfl
  | 2, b + 4, _, hb, _ => (lt4_absurd b hb).elim
  | 3, 0, _, _, _ => Or.inl rfl
  | 3, 1, _, _, _ => Or.inr rfl
  | 3, 2, _, _, _ => Or.inr rfl
  | 3, 3, _, _, _ => Or.inr rfl
  | 3, b + 4, _, hb, _ => (lt4_absurd b hb).elim
  | a + 4, 0, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 1, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 2, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 3, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, ha, _, _ => (lt4_absurd a ha).elim

/-- **any other pairing into the top degree vanishes.** -/
theorem pd_other : ∀ g s t, Valid g s → Valid g t → bmL s t = top g → t = sig s ∨ bmS K s t = K.zero
  | 0, [], [], _, _, _ => Or.inl rfl
  | 0, [], _ :: _, _, ht, _ => False.elim ht
  | 0, _ :: _, _, hs, _, _ => False.elim hs
  | _ + 1, [], _, hs, _, _ => False.elim hs
  | _ + 1, _ :: _, [], _, ht, _ => False.elim ht
  | g + 1, a :: s, b :: t, hs, ht, h => by
    have hs' : a < 4 ∧ Valid g s := hs
    have ht' : b < 4 ∧ Valid g t := ht
    have h0 : pr a b :: bmL s t = 3 :: top g := h
    injection h0 with h1 h2
    cases pr3 K a b hs'.1 ht'.1 h1 with
    | inr hz =>
      refine Or.inr ?_
      show K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t) = K.zero
      rw [hz]
      lib_ring
    | inl hb =>
      cases pd_other g s t hs'.2 ht'.2 h2 with
      | inl htt =>
        refine Or.inl ?_
        show b :: t = sd a :: sig s
        rw [hb, htt]
      | inr hz =>
        refine Or.inr ?_
        show K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t) = K.zero
        rw [hz]
        lib_ring

end

end SCBExtPD

#print axioms SCBExtPD.top
#print axioms SCBExtPD.n03
#print axioms SCBExtPD.n13
#print axioms SCBExtPD.n23
#print axioms SCBExtPD.pr_sd
#print axioms SCBExtPD.pd_list
#print axioms SCBExtPD.pm_sd_sq
#print axioms SCBExtPD.pd_unit
#print axioms SCBExtPD.pr3
#print axioms SCBExtPD.pd_other
