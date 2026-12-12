/-
  lib/MaclaurinN.lean — T46 shared library: Maclaurin's inequalities from Newton's (ordered ring, no division).

    fct            k! in the ring
    esym_pos       positive entries ⇒ e_k > 0 for k ≤ n
    maclaurin_of_newton   Newton for all k (list of positive numbers, length n)
                   ⇒ n!·(k+1)!^k (n−k−1)!^k e_{k+1}^k ≤ (k!(n−k)! e_k)^{k+1}
                   (Maclaurin: E_k^{1/k} ≥ E_{k+1}^{1/(k+1)}, E_k = e_k / C(n,k))
    maclaurin_le11 the same for every list of positive numbers of length n ≤ 11
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCPow
import lib.NewtonSmall
import lib.NatSub

namespace LibMaclaurinN
open DetChain LibRing YMChain LibPascalLC LibNewton LibNewtonB LibNewtonRev LibNewtonRevZ LibEsymRev LibChebPow LibLCPow

variable {R : Type} (K : CRing R) (O : ORing K)

def fct : Nat → R
  | 0 => K.one
  | i + 1 => K.mul (fct i) (castN K (i + 1))

theorem fct_pos (h10 : K.one ≠ K.zero) : ∀ i, O.le K.zero (fct K i) ∧ fct K i ≠ K.zero
  | 0 => ⟨LibLCHeat.zero_le_one K O, h10⟩
  | i + 1 => ⟨O.mul_nonneg _ _ (fct_pos h10 i).1 (LibLCHeat.castN_nonneg K O (i + 1)),
      mul_ne K O _ _ (fct_pos h10 i).2 (LibNewtonK2.castN_succ_ne_zero K O h10 i)⟩

/-- Positive entries give positive elementary symmetric sums up to the length. -/
theorem esym_pos (h10 : K.one ≠ K.zero) : ∀ (l : List R), (∀ x, List.Mem x l → O.le K.zero x ∧ x ≠ K.zero) →
    ∀ k, k ≤ l.length → O.le K.zero (esym K l k) ∧ esym K l k ≠ K.zero
  | [], _, 0, _ => ⟨LibLCHeat.zero_le_one K O, h10⟩
  | [], _, _ + 1, hk => absurd hk (Nat.not_succ_le_zero _)
  | _ :: _, _, 0, _ => ⟨LibLCHeat.zero_le_one K O, h10⟩
  | x :: l, hx, k + 1, hk => by
    rw [esym_cons']
    have hx0 := hx x (List.Mem.head l)
    have hl : ∀ y, List.Mem y l → O.le K.zero y ∧ y ≠ K.zero := fun y hy => hx y (List.Mem.tail x hy)
    have hk' : k ≤ l.length := Nat.le_of_succ_le_succ hk
    have ih2 := esym_pos h10 l hl k hk'
    have hprod : O.le K.zero (K.mul x (esym K l k)) ∧ K.mul x (esym K l k) ≠ K.zero :=
      ⟨O.mul_nonneg _ _ hx0.1 ih2.1, mul_ne K O _ _ hx0.2 ih2.2⟩
    have hfirst : O.le K.zero (esym K l (k + 1)) := by
      rcases Nat.lt_or_ge l.length (k + 1) with hlt | hge
      · rw [esym_big K l (k + 1) hlt]; exact O.le_refl _
      · exact (esym_pos h10 l hl (k + 1) hge).1
    refine ⟨congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ hfirst hprod.1), ?_⟩
    have := add_ne_zero_nn K O _ _ hprod.1 hfirst hprod.2
    intro e; exact this (by rw [show K.add (K.mul x (esym K l k)) (esym K l (k + 1)) = K.add (esym K l (k + 1)) (K.mul x (esym K l k)) by lib_ring]; exact e)

/-- The normalized sequence a_k = k!(n−k)! e_k. -/
def aseq (l : List R) (k : Nat) : R := K.mul (K.mul (fct K k) (fct K (l.length - k))) (esym K l k)

/-- Newton (at k + 1, with n = k + 2 + c) gives a_k a_{k+2} ≤ a_{k+1}². -/
theorem lc_step (l : List R) (k c : Nat) (hc : l.length = k + 2 + c) (h : NI K O k (c + 1) l) :
    O.le (K.mul (aseq K l k) (aseq K l (k + 2))) (K.mul (aseq K l (k + 1)) (aseq K l (k + 1))) := by
  have e1 : l.length - k = c + 2 := by rw [hc, Nat.add_assoc, LibNatSub.add_sub_l, Nat.add_comm]
  have e2 : l.length - (k + 1) = c + 1 := by
    rw [hc, show k + 2 + c = (k + 1) + (c + 1) from (Nat.succ_add (k + 1) c).trans (Nat.add_succ (k + 1) c).symm, LibNatSub.add_sub_l]
  have e3 : l.length - (k + 2) = c := by rw [hc, LibNatSub.add_sub_l]
  unfold aseq
  rw [e1, e2, e3]
  unfold NI at h
  change O.le (K.mul (K.mul (K.mul (castN K (k + 1)) (castN K (k + 2))) (castN K (c + 2))) (K.mul (esym K l k) (esym K l (k + 2))))
    (K.mul (K.mul (K.mul (castN K (k + 1)) (castN K (k + 1))) (castN K (c + 1))) (K.mul (esym K l (k + 1)) (esym K l (k + 1)))) at h
  have hC : O.le K.zero (K.mul (K.mul (K.mul (fct K k) (fct K k)) (K.mul (fct K c) (fct K c))) (castN K (c + 1))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (LibNewtonK2.sq_nn K O _) (LibNewtonK2.sq_nn K O _)) (LibLCHeat.castN_nonneg K O _)
  have h' := O.mul_le_mul_right _ _ _ h hC
  change O.le (K.mul (K.mul (K.mul (fct K k) (K.mul (K.mul (fct K c) (castN K (c + 1))) (castN K (c + 2)))) (esym K l k))
      (K.mul (K.mul (K.mul (K.mul (fct K k) (castN K (k + 1))) (castN K (k + 2))) (fct K c)) (esym K l (k + 2))))
    (K.mul (K.mul (K.mul (K.mul (fct K k) (castN K (k + 1))) (K.mul (fct K c) (castN K (c + 1)))) (esym K l (k + 1)))
      (K.mul (K.mul (K.mul (fct K k) (castN K (k + 1))) (K.mul (fct K c) (castN K (c + 1)))) (esym K l (k + 1))))
  exact congr_le K O (by lib_ring) (by lib_ring) h'

/-- **Maclaurin from Newton**: with a_k = k!(n−k)! e_k,  a_0 a_{k+1}^k ≤ a_k^{k+1}  (a_0 = n!). -/
theorem maclaurin_of_newton (h10 : K.one ≠ K.zero) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ x ≠ K.zero)
    (hN : ∀ a b, l.length = a + 1 + b → NI K O a b l) :
    ∀ k, k + 1 ≤ l.length → O.le (K.mul (aseq K l 0) (pw K (aseq K l (k + 1)) k)) (pw K (aseq K l k) (k + 1)) := by
  apply lc_pow K O h10 (aseq K l) l.length
  · intro k hk
    have f1 := fct_pos K O h10 k
    have f2 := fct_pos K O h10 (l.length - k)
    have f3 := esym_pos K O h10 l hx k hk
    exact ⟨O.mul_nonneg _ _ (O.mul_nonneg _ _ f1.1 f2.1) f3.1, mul_ne K O _ _ (mul_ne K O _ _ f1.2 f2.2) f3.2⟩
  · intro k hk
    obtain ⟨c, hc⟩ := LibNatSub.le_ex hk
    exact lc_step K O l k c hc (hN k (c + 1) (hc.trans (Nat.succ_add (k + 1) c)))

/-- **Maclaurin's inequalities for n ≤ 11** (positive entries). -/
theorem maclaurin_le11 (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (l : List R) (hn : l.length ≤ 11)
    (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ x ≠ K.zero) :
    ∀ k, k + 1 ≤ l.length → O.le (K.mul (aseq K l 0) (pw K (aseq K l (k + 1)) k)) (pw K (aseq K l k) (k + 1)) :=
  maclaurin_of_newton K O h10 l hx (fun a b hab => LibNewtonSmall.newton_le11 K O hdec h10 a b (hab ▸ hn) l hab)

end LibMaclaurinN

#print axioms LibMaclaurinN.fct_pos
#print axioms LibMaclaurinN.esym_pos
#print axioms LibMaclaurinN.lc_step
#print axioms LibMaclaurinN.maclaurin_of_newton
#print axioms LibMaclaurinN.maclaurin_le11
