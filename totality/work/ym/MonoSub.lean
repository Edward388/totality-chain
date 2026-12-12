/-
  ym/MonoSub — T27, cycle 84 (correlation decay, step 5): ⟨U_q⟩ on a sub-lattice is at most ⟨U_q⟩ on the lattice.
    perm_sel     P ~ selP P (¬A) ++ selP P A
    two_pow_ne   2^L ≠ 0 (1 ≠ 0 in the ordered ring)
    mono_G       G_q(selP P A) · G_0(P) ≤ G_0(selP P A) · G_q(P)   (0 ≤ t ≤ 1, all vectors of length L)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.RevInj
import ym.VolumeMono

namespace MonoSub

open YMChain LinkIntegral GKS StrongZ2 MaskRestr PermTools S2cFinal

def notB : List Bool → List Bool
  | [] => []
  | a :: A => (!a) :: notB A

theorem perm_sel : ∀ (P : List (List Nat)) (A : List Bool), P.length = A.length → P.Perm (selP P (notB A) ++ selP P A)
  | [], [], _ => List.Perm.nil
  | q :: P, a :: A, h => by
    have ih := perm_sel P A (Nat.succ.inj h)
    cases a with
    | false =>
      show (q :: P).Perm ((q :: selP P (notB A)) ++ selP P A)
      exact List.Perm.cons q ih
    | true =>
      show (q :: P).Perm (selP P (notB A) ++ (q :: selP P A))
      exact (List.Perm.cons q ih).trans (perm_middle q _ _).symm

theorem mem_selP : ∀ (P : List (List Nat)) (A : List Bool) (x : List Nat), memL x (selP P A) → memL x P
  | [], _, _, h => absurd h id
  | _ :: _, [], _, h => absurd h id
  | q :: P, a :: A, x, h => by
    cases a with
    | false => exact Or.inr (mem_selP P A x h)
    | true =>
      rcases h with e | e
      · exact Or.inl e
      · exact Or.inr (mem_selP P A x e)

section Main
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem two_pow_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (L : Nat) : pwR K (two K) L ≠ K.zero := by
  intro e
  have := PlaqLower.one_le_two_pow K O h1 L
  rw [e] at this
  exact h10 (O.le_antisymm _ _ this h1)

/-- **⟨U_q⟩ on the sub-lattice selP P A ≤ ⟨U_q⟩ on P, in cross-multiplied form.** -/
theorem mono_G (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (L : Nat)
    (q : List Nat) (hq : q.length = L) (P : List (List Nat)) (hP : ∀ r, memL r P → r.length = L) (A : List Bool)
    (hA : P.length = A.length) :
    O.le (K.mul (G K t q (selP P A)) (G K t (zl L) P)) (K.mul (G K t (zl L) (selP P A)) (G K t q P)) := by
  have hS : ∀ r, memL r (selP P A) → r.length = L := fun r hr => hP r (mem_selP P A r hr)
  have hN : ∀ r, memL r (selP P (notB A)) → r.length = L := fun r hr => hP r (mem_selP P (notB A) r hr)
  have vm := VolumeMono.volume_mono K O h1 h10 t ht0 ht1 L q hq (selP P A) hS (selP P (notB A)) hN
  have hp := perm_sel P A hA
  have hQS : ∀ r, memL r (selP P (notB A) ++ selP P A) → r.length = L := fun r hr => hP r (perm_mem _ _ hp.symm r hr)
  rw [← N_perm K t L q hq _ _ hp hP, ← N_perm K t L (zl L) (len_zl L) _ _ hp hP] at vm
  have e1 := N_eq K t (selP P A) q (fun r hr => (hS r hr).trans hq.symm)
  have e2 := N_eq K t P (zl L) (fun r hr => (hP r hr).trans (len_zl L).symm)
  have e3 := N_eq K t P q (fun r hr => (hP r hr).trans hq.symm)
  have e4 := N_eq K t (selP P A) (zl L) (fun r hr => (hS r hr).trans (len_zl L).symm)
  rw [hq] at e1 e3
  rw [len_zl] at e2 e4
  rw [e1, e2, e3, e4] at vm
  have hc0 := two_pow_nn K O h1 L
  have hcn := two_pow_ne K O h1 h10 L
  generalize pwR K (two K) L = c at vm hc0 hcn
  generalize G K t q (selP P A) = a at vm ⊢
  generalize G K t (zl L) P = b at vm ⊢
  generalize G K t q P = x at vm ⊢
  generalize G K t (zl L) (selP P A) = y at vm ⊢
  have l : K.mul (K.mul c a) (K.mul c b) = K.mul (K.mul a b) (K.mul c c) := by
    rw [K.mul_assoc, ← K.mul_assoc a, K.mul_comm a c, K.mul_assoc c a b, ← K.mul_assoc c c, K.mul_comm (K.mul c c)]
  have r : K.mul (K.mul c x) (K.mul c y) = K.mul (K.mul y x) (K.mul c c) := by
    rw [K.mul_assoc, ← K.mul_assoc x, K.mul_comm x c, K.mul_assoc c x y, ← K.mul_assoc c c, K.mul_comm (K.mul c c), K.mul_comm x y]
  rw [l, r] at vm
  have hcc0 : O.le K.zero (K.mul c c) := O.mul_nonneg _ _ hc0 hc0
  have hccn : K.mul c c ≠ K.zero := fun e => hcn (O.pos_mul_eq_zero c c hc0 hcn e)
  exact O.pos_cancel _ _ _ hcc0 hccn vm

end Main

end MonoSub

#print axioms MonoSub.notB
#print axioms MonoSub.perm_sel
#print axioms MonoSub.mem_selP
#print axioms MonoSub.two_pow_ne
#print axioms MonoSub.mono_G
