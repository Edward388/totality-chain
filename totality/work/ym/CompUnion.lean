/-
  ym/CompUnion — T27, cycle 82 (correlation decay, step 3): adding untouching plaquettes does not change a component.
    avT P R sp        every plaquette selected by R misses the support sp
    sweep_or          (covers sp s, C-plaquettes covered by sp, R-plaquettes miss sp) ⇒ sweep of C ∪ R = sweep of C
    sup_chain         the support of iterate k is covered by every later support
    comp_union        C connected from p (comp C = C), R missing its support ⇒ iter (C ∪ R) = iter C (component and support)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.MaskRestr

namespace CompUnion

open YMChain GKS S2cComp S2cIter S2cCov S2cDec S2cIdem S2cFinal AnimalRec AnimalTouch

def avT : List (List Nat) → List Bool → List Nat → Prop
  | [], _, _ => True
  | _ :: _, [], _ => True
  | q :: P, r :: R, sp => (r = true → touch q sp = false) ∧ avT P R sp

theorem len_orB : ∀ (a b : List Bool), a.length = b.length → (orB a b).length = a.length
  | [], [], _ => rfl
  | _ :: a, _ :: b, h => congrArg Nat.succ (len_orB a b (Nat.succ.inj h))

theorem sweep_or : ∀ (P : List (List Nat)) (m R c : List Bool) (s sp : List Nat),
    P.length = m.length → m.length = R.length → R.length = c.length →
    covers sp s → allCov P m sp → avT P R sp → sweep P (orB m R) c s = sweep P m c s
  | [], [], [], [], _, _, _, _, _, _, _, _ => rfl
  | q :: P, b :: m, r :: R, x :: c, s, sp, h1, h2, h3, hs, hm, hR => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = R.length := Nat.succ.inj h2
    have h3' : R.length = c.length := Nat.succ.inj h3
    show sweep (q :: P) ((b || r) :: orB m R) (x :: c) s = sweep (q :: P) (b :: m) (x :: c) s
    cases b with
    | true =>
      have e : (true || r) = true := rfl
      rw [e]
      by_cases hd : (true && !x && touch q s) = true
      · rw [sw_add q P true x (orB m R) c s hd, sw_add q P true x m c s hd,
          sweep_or P m R c (zadd s q) sp h1' h2' h3' (cov_add sp s q hs (hm.1 rfl)) hm.2 hR.2]
      · rw [sw_skip q P true x (orB m R) c s hd, sw_skip q P true x m c s hd, sweep_or P m R c s sp h1' h2' h3' hs hm.2 hR.2]
    | false =>
      have hd0 : ¬ (false && !x && touch q s) = true := fun c => Bool.noConfusion c
      have hd1 : ¬ ((false || r) && !x && touch q s) = true := by
        cases r with
        | false => exact fun c => Bool.noConfusion c
        | true =>
          have ht : touch q s = false := by
            cases h : touch q s with
            | false => rfl
            | true =>
              have h2 : touch q sp = false := hR.1 rfl
              rw [touch_cov q s sp hs h] at h2; exact absurd h2 (fun c => Bool.noConfusion c)
          rw [ht]; cases x <;> exact fun c => Bool.noConfusion c
      rw [sw_skip q P (false || r) x (orB m R) c s hd1, sw_skip q P false x m c s hd0, sweep_or P m R c s sp h1' h2' h3' hs hm.2 hR.2]

theorem sup_chain (P : List (List Nat)) (m : List Bool) (n : List Nat) (k : Nat) : ∀ j, covers (iter P m n (k + j)).2 (iter P m n k).2
  | 0 => cov_refl _
  | j + 1 => cov_trans _ _ _ (sweep_grow P m _ _) (sup_chain P m n k j)

/-- **Adding plaquettes that miss the swept support leaves the component and its support unchanged.** -/
theorem comp_union (P : List (List Nat)) (C R : List Bool) (p : List Nat) (hC : P.length = C.length) (hR : C.length = R.length)
    (hc : (iter P C p P.length).1 = C) (hav : avT P R (iter P C p P.length).2) :
    ∀ k, k ≤ P.length → iter P (orB C R) p k = iter P C p k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := comp_union P C R p hC hR hc hav k (Nat.le_of_succ_le hk)
    show sweep P (orB C R) (iter P (orB C R) p k).1 (iter P (orB C R) p k).2 = sweep P C (iter P C p k).1 (iter P C p k).2
    rw [ih]
    obtain ⟨j, hj⟩ := le_dest _ _ hk
    have hcov : covers (iter P C p P.length).2 (iter P C p k).2 := by
      have := sup_chain P C p k (j + 1)
      rw [show k + (j + 1) = P.length by rw [← hj]; lib_nat] at this
      exact this
    have hall : allCov P C (iter P C p P.length).2 := by
      have := (iter_cov P C p P.length).2
      rw [hc] at this; exact this
    exact sweep_or P C R _ _ _ hC hR (by rw [← hR, ← hC, iter_len P C p hC k]) hcov hall hav

end CompUnion

#print axioms CompUnion.avT
#print axioms CompUnion.len_orB
#print axioms CompUnion.sweep_or
#print axioms CompUnion.sup_chain
#print axioms CompUnion.comp_union
