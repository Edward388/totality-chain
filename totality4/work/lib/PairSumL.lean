/-
  lib/PairSumL.lean — T46 shared library: pair sums Σ_{i<j} (x_i − x_j)² Φ(x without x_i, x_j) for any Φ on lists.

    SS Φ t l   = Σ_i (t − x_i)² Φ(l without x_i)            (list recursion; Φ is shifted by the passed head)
    PS Φ l     = Σ_{i<j} (x_i − x_j)² Φ(l without x_i, x_j)
    SS_congr, SS_add, SS_smul, PS_congr, PS_add, PS_smul     (congruence and linearity in Φ; no funext)
    SS_nonneg, PS_nonneg      Φ ≥ 0 on the lists of the right length ⇒ the sum is ≥ 0   (ordered ring)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymTP2

namespace LibPairSumL
open DetChain LibRing YMChain LibPascalLC LibEsymTP2

variable {R : Type} (K : CRing R)

def SS : (List R → R) → R → List R → R
  | _, _, [] => K.zero
  | Φ, t, b :: l => K.add (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (Φ l)) (SS (fun o => Φ (b :: o)) t l)

def PS : (List R → R) → List R → R
  | _, [] => K.zero
  | Φ, t :: l => K.add (SS K Φ t l) (PS (fun o => Φ (t :: o)) l)

theorem SS_congr (t : R) : ∀ (l : List R) (Φ Ψ : List R → R), (∀ o, Φ o = Ψ o) → SS K Φ t l = SS K Ψ t l
  | [], _, _, _ => rfl
  | b :: l, Φ, Ψ, h => by
    show K.add _ (SS K (fun o => Φ (b :: o)) t l) = K.add _ (SS K (fun o => Ψ (b :: o)) t l)
    rw [h l, SS_congr t l _ _ (fun o => h (b :: o))]

theorem SS_add (t : R) : ∀ (l : List R) (Φ Ψ : List R → R),
    SS K (fun o => K.add (Φ o) (Ψ o)) t l = K.add (SS K Φ t l) (SS K Ψ t l)
  | [], _, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | b :: l, Φ, Ψ => by
    show K.add (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (K.add (Φ l) (Ψ l))) (SS K (fun o => K.add (Φ (b :: o)) (Ψ (b :: o))) t l)
      = K.add (K.add (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (Φ l)) (SS K (fun o => Φ (b :: o)) t l))
          (K.add (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (Ψ l)) (SS K (fun o => Ψ (b :: o)) t l))
    rw [SS_add t l (fun o => Φ (b :: o)) (fun o => Ψ (b :: o))]; lib_ring

theorem SS_smul (t c : R) : ∀ (l : List R) (Φ : List R → R), SS K (fun o => K.mul c (Φ o)) t l = K.mul c (SS K Φ t l)
  | [], _ => by show K.zero = K.mul c K.zero; lib_ring
  | b :: l, Φ => by
    show K.add (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (K.mul c (Φ l))) (SS K (fun o => K.mul c (Φ (b :: o))) t l)
      = K.mul c (K.add (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (Φ l)) (SS K (fun o => Φ (b :: o)) t l))
    rw [SS_smul t c l (fun o => Φ (b :: o))]; lib_ring

theorem PS_congr : ∀ (l : List R) (Φ Ψ : List R → R), (∀ o, Φ o = Ψ o) → PS K Φ l = PS K Ψ l
  | [], _, _, _ => rfl
  | t :: l, Φ, Ψ, h => by
    show K.add (SS K Φ t l) (PS K (fun o => Φ (t :: o)) l) = K.add (SS K Ψ t l) (PS K (fun o => Ψ (t :: o)) l)
    rw [SS_congr K t l Φ Ψ h, PS_congr l _ _ (fun o => h (t :: o))]

theorem PS_add : ∀ (l : List R) (Φ Ψ : List R → R), PS K (fun o => K.add (Φ o) (Ψ o)) l = K.add (PS K Φ l) (PS K Ψ l)
  | [], _, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | t :: l, Φ, Ψ => by
    show K.add (SS K (fun o => K.add (Φ o) (Ψ o)) t l) (PS K (fun o => K.add (Φ (t :: o)) (Ψ (t :: o))) l)
      = K.add (K.add (SS K Φ t l) (PS K (fun o => Φ (t :: o)) l)) (K.add (SS K Ψ t l) (PS K (fun o => Ψ (t :: o)) l))
    rw [SS_add, PS_add l (fun o => Φ (t :: o)) (fun o => Ψ (t :: o))]; lib_ring

theorem PS_smul (c : R) : ∀ (l : List R) (Φ : List R → R), PS K (fun o => K.mul c (Φ o)) l = K.mul c (PS K Φ l)
  | [], _ => by show K.zero = K.mul c K.zero; lib_ring
  | t :: l, Φ => by
    show K.add (SS K (fun o => K.mul c (Φ o)) t l) (PS K (fun o => K.mul c (Φ (t :: o))) l)
      = K.mul c (K.add (SS K Φ t l) (PS K (fun o => Φ (t :: o)) l))
    rw [SS_smul, PS_smul c l (fun o => Φ (t :: o))]; lib_ring

variable (O : ORing K)

theorem SS_nonneg (t : R) : ∀ (l : List R) (Φ : List R → R), (∀ o : List R, o.length + 1 = l.length → O.le K.zero (Φ o)) →
    O.le K.zero (SS K Φ t l)
  | [], _, _ => O.le_refl _
  | b :: l, Φ, h => by
    show O.le K.zero (K.add (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (Φ l)) (SS K (fun o => Φ (b :: o)) t l))
    exact nn_add K O (O.mul_nonneg _ _ (LibNewtonK2.sq_nn K O _) (h l rfl))
      (SS_nonneg t l _ (fun o ho => h (b :: o) (congrArg Nat.succ ho)))

theorem PS_nonneg : ∀ (l : List R) (Φ : List R → R), (∀ o : List R, o.length + 2 = l.length → O.le K.zero (Φ o)) →
    O.le K.zero (PS K Φ l)
  | [], _, _ => O.le_refl _
  | t :: l, Φ, h => by
    show O.le K.zero (K.add (SS K Φ t l) (PS K (fun o => Φ (t :: o)) l))
    exact nn_add K O (SS_nonneg K O t l Φ (fun o ho => h o (congrArg Nat.succ ho)))
      (PS_nonneg l _ (fun o ho => h (t :: o) (congrArg Nat.succ ho)))

end LibPairSumL

#print axioms LibPairSumL.SS_add
#print axioms LibPairSumL.PS_smul
#print axioms LibPairSumL.PS_nonneg

#print axioms LibPairSumL.SS_congr
#print axioms LibPairSumL.SS_smul
#print axioms LibPairSumL.PS_congr
#print axioms LibPairSumL.PS_add
#print axioms LibPairSumL.SS_nonneg
