/-
  ym/S2cIdem — T27, cycle 37 (S2c, step 8): the swept component is idempotent.
    leB_trans                                     ≤ on masks is transitive
    sweep_agree     C ≤ S and the S-sweep adds only plaquettes of C ⇒ the C-sweep and the S-sweep coincide
    iter_chain      iterates grow:  iter k ≤ iter (k + j)
    iter_agree      for k ≤ |P| the iterates for the mask C = comp S equal those for S
    comp_idem       comp (comp S) = comp S
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.S2cDec

namespace S2cIdem

open YMChain GKS S2cComp S2cIter

theorem le_dest (a b : Nat) (h : a ≤ b) : ∃ c, c + a = b := by
  induction h with
  | refl => exact ⟨0, Nat.zero_add a⟩
  | step _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 1, by rw [← hc]; lib_nat⟩

theorem leB_trans : ∀ a b c : List Bool, leB a b → leB b c → leB a c
  | [], [], [], _, _ => trivial
  | _ :: a, _ :: b, _ :: c, h1, h2 => ⟨fun h => h2.1 (h1.1 h), leB_trans a b c h1.2 h2.2⟩

theorem sweep_agree : ∀ (P : List (List Nat)) (S C c : List Bool) (s : List Nat), P.length = S.length → S.length = C.length →
    C.length = c.length → leB C S → leB (sweep P S c s).1 C → sweep P C c s = sweep P S c s
  | [], [], [], [], _, _, _, _, _, _ => rfl
  | q :: P, b :: S, d :: C, x :: c, s, h1, h2, h3, hCS, hres => by
    have h1' : P.length = S.length := Nat.succ.inj h1
    have h2' : S.length = C.length := Nat.succ.inj h2
    have h3' : C.length = c.length := Nat.succ.inj h3
    by_cases ha : (b && !x && touch q s) = true
    · have eS : sweep (q :: P) (b :: S) (x :: c) s = ((true :: (sweep P S c (zadd s q)).1), (sweep P S c (zadd s q)).2) := by
        show (if (b && !x && touch q s) = true then ((true :: (sweep P S c (zadd s q)).1), (sweep P S c (zadd s q)).2)
          else ((x :: (sweep P S c s).1), (sweep P S c s).2)) = _
        rw [FiniteRecChain.ite_pos' _ _ ha]
      rw [eS] at hres ⊢
      have hd : d = true := hres.1 rfl
      have haC : (d && !x && touch q s) = true := by rw [hd]; exact (by rcases and3 b x _ ha with ⟨_, hx, ht⟩; rw [hx, ht]; rfl)
      show (if (d && !x && touch q s) = true then ((true :: (sweep P C c (zadd s q)).1), (sweep P C c (zadd s q)).2)
        else ((x :: (sweep P C c s).1), (sweep P C c s).2)) = _
      rw [FiniteRecChain.ite_pos' _ _ haC, sweep_agree P S C c (zadd s q) h1' h2' h3' hCS.2 hres.2]
    · have eS : sweep (q :: P) (b :: S) (x :: c) s = ((x :: (sweep P S c s).1), (sweep P S c s).2) := by
        show (if (b && !x && touch q s) = true then ((true :: (sweep P S c (zadd s q)).1), (sweep P S c (zadd s q)).2)
          else ((x :: (sweep P S c s).1), (sweep P S c s).2)) = _
        rw [FiniteRecChain.ite_neg' _ _ ha]
      rw [eS] at hres ⊢
      have haC : ¬ (d && !x && touch q s) = true := fun h => ha (by
        rcases and3 d x _ h with ⟨hd, hx, ht⟩; rw [hCS.1 hd, hx, ht]; rfl)
      show (if (d && !x && touch q s) = true then ((true :: (sweep P C c (zadd s q)).1), (sweep P C c (zadd s q)).2)
        else ((x :: (sweep P C c s).1), (sweep P C c s).2)) = _
      rw [FiniteRecChain.ite_neg' _ _ haC, sweep_agree P S C c s h1' h2' h3' hCS.2 hres.2]

theorem iter_chain (P : List (List Nat)) (S : List Bool) (n : List Nat) (hm : P.length = S.length) (k : Nat) :
    ∀ j, leB (iter P S n k).1 (iter P S n (k + j)).1
  | 0 => leB_refl _
  | j + 1 => leB_trans _ _ _ (iter_chain P S n hm k j)
      (sweep_infl P S _ _ hm (by rw [← hm, iter_len P S n hm (k + j)]))

theorem iter_agree (P : List (List Nat)) (S : List Bool) (n : List Nat) (hm : P.length = S.length) :
    ∀ k, k ≤ P.length → iter P (iter P S n P.length).1 n k = iter P S n k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := iter_agree P S n hm k (Nat.le_of_succ_le hk)
    have hC : (iter P S n P.length).1.length = P.length := iter_len P S n hm _
    show sweep P (iter P S n P.length).1 (iter P (iter P S n P.length).1 n k).1 (iter P (iter P S n P.length).1 n k).2 =
      sweep P S (iter P S n k).1 (iter P S n k).2
    rw [ih]
    obtain ⟨j, hj⟩ := le_dest _ _ hk
    have hres : leB (sweep P S (iter P S n k).1 (iter P S n k).2).1 (iter P S n P.length).1 := by
      have := iter_chain P S n hm (k + 1) j
      rw [show k + 1 + j = P.length by rw [← hj]; lib_nat] at this
      exact this
    exact sweep_agree P S _ _ _ hm (by rw [hC, hm]) (by rw [hC, iter_len P S n hm k]) (S2cDec.iter_le P S n hm _) hres

/-- **comp (comp S) = comp S.** -/
theorem comp_idem (P : List (List Nat)) (S : List Bool) (n : List Nat) (hm : P.length = S.length) :
    (iter P (iter P S n P.length).1 n P.length).1 = (iter P S n P.length).1 := by
  rw [iter_agree P S n hm P.length (Nat.le_refl _)]

end S2cIdem

#print axioms S2cIdem.le_dest
#print axioms S2cIdem.leB_trans
#print axioms S2cIdem.sweep_agree
#print axioms S2cIdem.iter_chain
#print axioms S2cIdem.iter_agree
#print axioms S2cIdem.comp_idem
