/-
  ym/GBounds — T27, cycle 86 (correlation decay, step 7): bounds on surface sums.
    G_le        G_n(P) ≤ G_0(P)  (|⟨W⟩| ≤ 1; vectors of length L, 0 ≤ t ≤ 1)
    G_grow      G_n(P) ≤ G_n(Q ++ P)
    G0_sub      G_0(selP P A) ≤ G_0(P)
    len_offv    |offv s q| = |q|
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.OffPart

namespace GBounds

open YMChain LinkIntegral GKS StrongZ2 MaskRestr MonoSub PermTools OffPart S2cFinal

theorem len_offv : ∀ (s q : List Nat), (offv s q).length = q.length
  | _, [] => by cases ‹List Nat› <;> rfl
  | [], _ :: q => congrArg Nat.succ (len_offv [] q)
  | _ :: s, _ :: q => congrArg Nat.succ (len_offv s q)

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem G_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (L : Nat)
    (n : List Nat) (hn : n.length = L) (P : List (List Nat)) (hP : ∀ q, memL q P → q.length = L) :
    O.le (G K t n P) (G K t (zl L) P) := by
  have w := WilsonBound.wilson_le_one K O h1 t ht0 ht1 L n P
  have e1 := N_eq K t P n (fun q hq => (hP q hq).trans hn.symm)
  have e2 := N_eq K t P (zl L) (fun q hq => (hP q hq).trans (len_zl L).symm)
  rw [hn] at e1
  rw [len_zl] at e2
  rw [e1, e2, K.mul_comm _ (G K t n P), K.mul_comm _ (G K t (zl L) P)] at w
  exact O.pos_cancel _ _ _ (two_pow_nn K O h1 L) (two_pow_ne K O h1 h10 L) w

theorem G_grow (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (P : List (List Nat)) :
    ∀ (Q : List (List Nat)) (n : List Nat), O.le (G K t n P) (G K t n (Q ++ P))
  | [], _ => O.le_refl _
  | q :: Q, n => by
    show O.le (G K t n P) (K.add (G K t n (Q ++ P)) (K.mul t (G K t (zadd n q) (Q ++ P))))
    have a := G_grow h1 t ht P Q n
    have b := O.mul_nonneg _ _ ht (G_nn K O h1 t ht (Q ++ P) (zadd n q))
    have c := O.add_le_add _ _ _ _ a b
    rw [DetChain.add_zero' K] at c
    exact c

theorem G0_sub (h1 : O.le K.zero K.one) (t : R) (ht : O.le K.zero t) (P : List (List Nat)) (A : List Bool)
    (hA : P.length = A.length) (n : List Nat) : O.le (G K t n (selP P A)) (G K t n P) := by
  rw [GPerm.G_perm K t P _ (perm_sel P A hA) n]
  exact G_grow K O h1 t ht _ _ n

end Main

end GBounds

#print axioms GBounds.len_offv
#print axioms GBounds.G_le
#print axioms GBounds.G_grow
#print axioms GBounds.G0_sub
