/-
  lang/SCBExtFin — SC_MAP step S4g route G5, bookkeeping (4): the exterior algebra Λ^*(Q^(2g)) is the finite block of
  indices below 4^g in the coding of lang/SCBExtEnc (tail 0), and the operators of lang/SCBExtNat and lang/SCBExtStar
  are local to it:
      Valid g s  ⇒  enc s 0 < 4^g,  enc s t = enc s 0 + 4^g t                    (enc_lt, enc_tail)
      i < 4^g  ⇒  tl g i = 0                                                      (tl_small)
      i < 4^g and v = w below 4^g  ⇒  L v i = L w i, Λ v i = Λ w i, σ v i = σ w i   (LN_loc, ΛN_loc, starN_loc)
  the input for viewing L, Λ, σ as matrices of size 4^g (CorrData of lang/SCBDef), next.
    p4, mul4_le, add_le_r, enc_lt, enc_tail, tl_small, LN_loc, ΛN_loc, starN_loc
  Lean 4 core plus lang/SCBExtStar3; proofs by hand (lib_nat), no axioms.
-/
import lang.SCBExtStar3

namespace SCBExtFin

open DetChain LibRing SCBExtSl2 SCBExtEnc SCBExtNat SCBExtStar

/-- 4^g. -/
def p4 : Nat → Nat
  | 0 => 1
  | g + 1 => 4 * p4 g

theorem mul4_le {a b : Nat} (h : a ≤ b) : 4 * a ≤ 4 * b := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step ih)))

theorem add_le_r {a b : Nat} (h : a ≤ b) : ∀ c, a + c ≤ b + c
  | 0 => h
  | c + 1 => Nat.succ_le_succ (add_le_r h c)

theorem enc_lt : ∀ g s, Valid g s → enc s 0 < p4 g
  | 0, [], _ => Nat.le.refl
  | 0, _ :: _, h => False.elim h
  | _ + 1, [], h => False.elim h
  | g + 1, d :: s, h => by
    have h' : d < 4 ∧ Valid g s := h
    have ih := enc_lt g s h'.2
    show d + 4 * enc s 0 + 1 ≤ 4 * p4 g
    have a1 : d + 4 * enc s 0 + 1 = (d + 1) + 4 * enc s 0 := by lib_nat
    have a2 : 4 + 4 * enc s 0 = 4 * (enc s 0 + 1) := by lib_nat
    have b1 : (d + 1) + 4 * enc s 0 ≤ 4 + 4 * enc s 0 := add_le_r h'.1 (4 * enc s 0)
    rw [a1]
    rw [a2] at b1
    exact Nat.le_trans b1 (mul4_le ih)

theorem enc_tail : ∀ g s t, Valid g s → enc s t = enc s 0 + p4 g * t
  | 0, [], t, _ => by
    show t = 0 + 1 * t
    lib_nat
  | 0, _ :: _, _, h => False.elim h
  | _ + 1, [], _, h => False.elim h
  | g + 1, d :: s, t, h => by
    have h' : d < 4 ∧ Valid g s := h
    show d + 4 * enc s t = d + 4 * enc s 0 + 4 * p4 g * t
    rw [enc_tail g s t h'.2]
    lib_nat

/-- **below 4^g the tail is 0.** -/
theorem tl_small (g i : Nat) (hi : i < p4 g) : tl g i = 0 := by
  have e := enc_tail g (dec g i) (tl g i) (dec_valid g i)
  rw [enc_dec g i] at e
  revert e
  generalize tl g i = t
  intro e
  cases t with
  | zero => rfl
  | succ t =>
    have e2 : i = enc (dec g i) 0 + p4 g * t + p4 g := e.trans (by lib_nat)
    have hle : p4 g ≤ i :=
      Nat.le_trans (Nat.le_add_left (p4 g) (enc (dec g i) 0 + p4 g * t)) (Nat.le_of_eq e2.symm)
    exact (Nat.lt_irrefl i (Nat.lt_of_lt_of_le hi hle)).elim

section
variable {R : Type} (K : CRing R)

theorem LN_loc (g : Nat) (v w : Nat → R) (h : ∀ j, j < p4 g → v j = w j) (i : Nat) (hi : i < p4 g) :
    LN K g v i = LN K g w i := by
  show Lg K g (fun s => v (enc s (tl g i))) (dec g i) = Lg K g (fun s => w (enc s (tl g i))) (dec g i)
  rw [tl_small g i hi]
  exact Lg_extV K g _ _ (fun u hu => h (enc u 0) (enc_lt g u hu)) (dec g i) (dec_valid g i)

theorem ΛN_loc (g : Nat) (v w : Nat → R) (h : ∀ j, j < p4 g → v j = w j) (i : Nat) (hi : i < p4 g) :
    ΛN K g v i = ΛN K g w i := by
  show Λg K g (fun s => v (enc s (tl g i))) (dec g i) = Λg K g (fun s => w (enc s (tl g i))) (dec g i)
  rw [tl_small g i hi]
  exact Λg_extV K g _ _ (fun u hu => h (enc u 0) (enc_lt g u hu)) (dec g i) (dec_valid g i)

theorem starN_loc (g : Nat) (v w : Nat → R) (h : ∀ j, j < p4 g → v j = w j) (i : Nat) (hi : i < p4 g) :
    starN g v i = starN g w i := by
  show v (enc (sig (dec g i)) (tl g i)) = w (enc (sig (dec g i)) (tl g i))
  rw [tl_small g i hi]
  exact h _ (enc_lt g _ (sig_valid g (dec g i) (dec_valid g i)))

end

end SCBExtFin

#print axioms SCBExtFin.p4
#print axioms SCBExtFin.mul4_le
#print axioms SCBExtFin.add_le_r
#print axioms SCBExtFin.enc_lt
#print axioms SCBExtFin.enc_tail
#print axioms SCBExtFin.tl_small
#print axioms SCBExtFin.LN_loc
#print axioms SCBExtFin.ΛN_loc
#print axioms SCBExtFin.starN_loc
