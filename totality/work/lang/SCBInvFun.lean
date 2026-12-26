/-
  lang/SCBInvFun — SC_MAP step S11-B5x: explicit inverse functions for the string scalars (no choice). The hstr
  clause of lang/SCBSepGen.lefB_of_eig asks for a function u with u t · c t = 1, so the inverses must be written down
  rather than taken from an existence statement. Given inverses inv n of the positive integers n + 1 (hinv),
      (n + 1) − (m + 1) = n − m,  (a + j) − a = j                         (succ_sub, add_sub_l: by hand, no core lemma)
      prodShInv k t s = Π_(r<s) inv(t + r) · inv(k − (t + r) − 1)          (prodShInv)
      t + s ≤ k  ⇒  prodShInv k t s · prodSh k t s = 1                     (prodShInv_spec)
  where prodSh k t s = c_(t+s−1) ⋯ c_t is the scalar of lang/SCBLamShift.lam_shift.
    succ_sub, add_sub_l, prodShInv, prodShInv_spec
  Lean 4 core plus lang/SCBLamShift; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBLamShift

namespace SCBInvFun

open DetChain LibRing SCBLag SCBStringR SCBMuInv SCBLamShift
open SCBStrEig (succ_add2)
open SCBEig (ofN ofN_add)

theorem succ_sub (n : Nat) : ∀ m, (n + 1) - (m + 1) = n - m
  | 0 => rfl
  | m + 1 => congrArg Nat.pred (succ_sub n m)

theorem add_sub_l : ∀ a j : Nat, (a + j) - a = j
  | 0, j => Nat.zero_add j
  | a + 1, j => by
    rw [succ_add2 a j, succ_sub (a + j) a]
    exact add_sub_l a j

section
variable {R : Type} (K : CRing R)

/-- Π_(r<s) inv(t + r) inv(k − (t + r) − 1). -/
def prodShInv (inv : Nat → R) (k t : Nat) : Nat → R
  | 0 => K.one
  | s + 1 => K.mul (K.mul (inv (t + s)) (inv (k - (t + s) - 1))) (prodShInv inv k t s)

/-- **prodShInv k t s · prodSh k t s = 1 for t + s ≤ k.** -/
theorem prodShInv_spec (inv : Nat → R) (hinv : ∀ n, K.mul (inv n) (ofN K (n + 1)) = K.one) (k t : Nat) :
    ∀ s, t + s ≤ k → K.mul (prodShInv K inv k t s) (prodSh K k t s) = K.one
  | 0, _ => by
    show K.mul K.one K.one = K.one
    lib_ring
  | s + 1, h => by
    obtain ⟨j, hj⟩ := le_split h
    have hj' : k = (t + s) + (j + 1) := hj.trans (add_succ_swap (t + s) j)
    have h1 : k - (t + s) = j + 1 := by
      rw [hj']
      exact add_sub_l (t + s) (j + 1)
    have hk : k - (t + s) - 1 = j := (congrArg (fun x => x - 1) h1).trans rfl
    have hdiff : K.add (ofN K k) (K.neg (ofN K (t + s))) = ofN K (j + 1) := by
      rw [hj', ofN_add K (t + s) (j + 1)]
      lib_ring
    have hc : cS K k (t + s) = K.mul (ofN K (t + s + 1)) (ofN K (j + 1)) := by
      show K.mul (ofN K (t + s + 1)) (K.add (ofN K k) (K.neg (ofN K (t + s)))) = _
      rw [hdiff]
    show K.mul (K.mul (K.mul (inv (t + s)) (inv (k - (t + s) - 1))) (prodShInv K inv k t s))
      (K.mul (cS K k (t + s)) (prodSh K k t s)) = K.one
    rw [hc, hk]
    have e : K.mul (K.mul (K.mul (inv (t + s)) (inv j)) (prodShInv K inv k t s))
        (K.mul (K.mul (ofN K (t + s + 1)) (ofN K (j + 1))) (prodSh K k t s))
        = K.mul (K.mul (K.mul (inv (t + s)) (ofN K (t + s + 1))) (K.mul (inv j) (ofN K (j + 1))))
            (K.mul (prodShInv K inv k t s) (prodSh K k t s)) := by lib_ring
    rw [e, hinv (t + s), hinv j, prodShInv_spec inv hinv k t s (Nat.le_of_succ_le h)]
    lib_ring

end

end SCBInvFun

#print axioms SCBInvFun.succ_sub
#print axioms SCBInvFun.add_sub_l
#print axioms SCBInvFun.prodShInv
#print axioms SCBInvFun.prodShInv_spec
