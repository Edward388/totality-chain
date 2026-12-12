/-
  ym/S2cCov — T27, cycle 34 (S2c, step 5): the support built by the sweeps covers the loop and every selected plaquette.
    covers s q         every link of q is a link of s
    cov_zadd_l/r       s and q are covered by s + q;  cov_mono  covered by s ⇒ covered by s + r
    allCov P c s       every selected plaquette is covered by s
    sweep_cov          the sweep keeps s ⊇ n and allCov (the support only grows, and an added plaquette is added to s)
    iter_cov           after any number of sweeps: s ⊇ n and every selected plaquette ⊆ s
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.S2cIter

namespace S2cCov

open YMChain GKS S2cComp S2cIter

def covers : List Nat → List Nat → Prop
  | _, [] => True
  | [], b :: q => b = 0 ∧ covers [] q
  | a :: s, b :: q => (b ≠ 0 → a ≠ 0) ∧ covers s q

theorem z_r (a b : Nat) (h : a + b = 0) : b = 0 := by
  cases b with
  | zero => rfl
  | succ b => exact Nat.noConfusion h

theorem z_l (a b : Nat) (h : a + b = 0) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a => exact Nat.noConfusion (show (a + b).succ = 0 by rw [← h, Nat.succ_add])

theorem cov_zadd_r : ∀ s q : List Nat, covers (zadd s q) q
  | [], [] => trivial
  | [], b :: q => by
    show covers (b :: q) (b :: q)
    exact ⟨id, (cov_zadd_r [] q)⟩
  | _ :: _, [] => trivial
  | a :: s, b :: q => ⟨fun hb e => hb (z_r a b e), cov_zadd_r s q⟩

theorem cov_mono : ∀ (s r q : List Nat), covers s q → covers (zadd s r) q
  | _, _, [], _ => trivial
  | [], [], b :: q, h => h
  | [], c :: r, b :: q, h => ⟨fun hb e => hb (by rw [h.1]), cov_mono [] r q h.2⟩
  | a :: s, [], b :: q, h => h
  | a :: s, c :: r, b :: q, h => ⟨fun hb e => h.1 hb (z_l a c e), cov_mono s r q h.2⟩

theorem cov_refl : ∀ s : List Nat, covers s s
  | [] => trivial
  | _ :: s => ⟨id, cov_refl s⟩

theorem cov_nil : ∀ q : List Nat, covers [] q → ∀ s, covers s q
  | [], _, _ => trivial
  | _ :: _, h, [] => h
  | _ :: q, h, _ :: s => ⟨fun hb => absurd h.1 hb, cov_nil q h.2 s⟩

theorem cov_trans : ∀ (a b c : List Nat), covers a b → covers b c → covers a c
  | _, _, [], _, _ => trivial
  | a, [], z :: c, _, h2 => cov_nil (z :: c) h2 a
  | [], y :: b, z :: c, h1, h2 => ⟨by
      cases z with
      | zero => rfl
      | succ z => exact absurd h1.1 (h2.1 (fun e => Nat.noConfusion e)), cov_trans [] b c h1.2 h2.2⟩
  | _ :: a, _ :: b, _ :: c, h1, h2 => ⟨fun hz => h1.1 (h2.1 hz), cov_trans a b c h1.2 h2.2⟩

def allCov : List (List Nat) → List Bool → List Nat → Prop
  | [], _, _ => True
  | _ :: _, [], _ => True
  | q :: P, x :: c, s => (x = true → covers s q) ∧ allCov P c s

theorem allCov_mono : ∀ (P : List (List Nat)) (c : List Bool) (s r : List Nat), allCov P c s → allCov P c (zadd s r)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial
  | q :: P, _ :: c, s, r, h => ⟨fun hx => cov_mono s r q (h.1 hx), allCov_mono P c s r h.2⟩

theorem allCov_trans : ∀ (P : List (List Nat)) (c : List Bool) (s s' : List Nat), covers s' s → allCov P c s → allCov P c s'
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _ => trivial
  | q :: P, _ :: c, s, s', hs, h => ⟨fun hx => cov_trans s' s q hs (h.1 hx), allCov_trans P c s s' hs h.2⟩

theorem sweep_grow : ∀ (P : List (List Nat)) (m c : List Bool) (s : List Nat), covers (sweep P m c s).2 s
  | [], _, _, s => cov_refl s
  | _ :: _, [], _, s => cov_refl s
  | _ :: _, _ :: _, [], s => cov_refl s
  | q :: P, b :: m, x :: c, s => by
    show covers (if (b && !x && touch q s) = true then ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
      else ((x :: (sweep P m c s).1), (sweep P m c s).2)).2 s
    by_cases ha : (b && !x && touch q s) = true
    · rw [FiniteRecChain.ite_pos' _ _ ha]
      exact cov_trans _ (zadd s q) s (sweep_grow P m c (zadd s q)) (cov_mono s q s (cov_refl s))
    · rw [FiniteRecChain.ite_neg' _ _ ha]; exact sweep_grow P m c s

/-- **The sweep keeps the support covering the loop and every selected plaquette.** -/
theorem sweep_cov : ∀ (P : List (List Nat)) (m c : List Bool) (s n : List Nat), covers s n → allCov P c s →
    covers (sweep P m c s).2 n ∧ allCov P (sweep P m c s).1 (sweep P m c s).2
  | [], _, _, s, n, hn, _ => ⟨hn, trivial⟩
  | _ :: _, [], _, s, n, hn, _ => ⟨hn, trivial⟩
  | _ :: _, _ :: _, [], s, n, hn, _ => ⟨hn, trivial⟩
  | q :: P, b :: m, x :: c, s, n, hn, hc => by
    by_cases ha : (b && !x && touch q s) = true
    · have e : sweep (q :: P) (b :: m) (x :: c) s = ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2) := by
        show (if (b && !x && touch q s) = true then ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
          else ((x :: (sweep P m c s).1), (sweep P m c s).2)) = _
        rw [FiniteRecChain.ite_pos' _ _ ha]
      rw [e]
      have ih := sweep_cov P m c (zadd s q) n (cov_mono s q n hn) (allCov_mono P c s q hc.2)
      exact ⟨ih.1, fun _ => cov_trans _ (zadd s q) q (sweep_grow P m c (zadd s q)) (cov_zadd_r s q), ih.2⟩
    · have e : sweep (q :: P) (b :: m) (x :: c) s = ((x :: (sweep P m c s).1), (sweep P m c s).2) := by
        show (if (b && !x && touch q s) = true then ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
          else ((x :: (sweep P m c s).1), (sweep P m c s).2)) = _
        rw [FiniteRecChain.ite_neg' _ _ ha]
      rw [e]
      have ih := sweep_cov P m c s n hn hc.2
      exact ⟨ih.1, fun hx => cov_trans _ s q (sweep_grow P m c s) (hc.1 hx), ih.2⟩

theorem allCov_falses : ∀ (P : List (List Nat)) (s : List Nat), allCov P (falses P.length) s
  | [], _ => trivial
  | _ :: P, s => ⟨fun h => Bool.noConfusion h, allCov_falses P s⟩

/-- **After any number of sweeps the support covers the loop and every selected plaquette.** -/
theorem iter_cov (P : List (List Nat)) (m : List Bool) (n : List Nat) : ∀ k,
    covers (iter P m n k).2 n ∧ allCov P (iter P m n k).1 (iter P m n k).2
  | 0 => ⟨cov_refl n, allCov_falses P n⟩
  | k + 1 => sweep_cov P m _ _ n (iter_cov P m n k).1 (iter_cov P m n k).2

end S2cCov

#print axioms S2cCov.covers
#print axioms S2cCov.z_r
#print axioms S2cCov.z_l
#print axioms S2cCov.cov_zadd_r
#print axioms S2cCov.cov_mono
#print axioms S2cCov.cov_refl
#print axioms S2cCov.cov_nil
#print axioms S2cCov.cov_trans
#print axioms S2cCov.allCov
#print axioms S2cCov.allCov_mono
#print axioms S2cCov.allCov_trans
#print axioms S2cCov.sweep_grow
#print axioms S2cCov.sweep_cov
#print axioms S2cCov.allCov_falses
#print axioms S2cCov.iter_cov
