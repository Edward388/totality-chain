/-
  ym/AnimalTouch — T27, cycle 44 (area law, lattice-animal count, step 5): every examined plaquette touches the final support.
    touch_nil, touch_cov    touching is monotone in the support (covers)
    rs_grow                 the recording sweep's support covers its input support
    exT                     every examined plaquette touches S
    rs_exT, riter_exT       exT is kept by the recording sweeps
    examined_touch          after |P| sweeps every examined plaquette touches the final support (iter P C n |P|).2
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AnimalLen

namespace AnimalTouch

open YMChain GKS S2cComp S2cIter S2cCov AnimalRec AnimalInj

theorem touch_nil : ∀ q : List Nat, touch q [] = false
  | [] => rfl
  | _ :: _ => rfl

theorem bne_ne : ∀ b : Nat, (b != 0) = true → b ≠ 0
  | 0, h => absurd h (fun e => Bool.noConfusion e)
  | _ + 1, _ => fun e => Nat.noConfusion e

theorem ne_bne : ∀ b : Nat, b ≠ 0 → (b != 0) = true
  | 0, h => absurd rfl h
  | _ + 1, _ => rfl

theorem or_cases (u v : Bool) (h : (u || v) = true) : u = true ∨ v = true := by
  cases u
  · exact Or.inr h
  · exact Or.inl rfl

theorem and_l (u v : Bool) (h : (u && v) = true) : u = true := by
  cases u
  · exact absurd h (fun e => Bool.noConfusion e)
  · rfl

theorem and_r (u v : Bool) (h : (u && v) = true) : v = true := by
  cases u
  · exact absurd h (fun e => Bool.noConfusion e)
  · exact h

theorem touch_cov : ∀ (q s S : List Nat), covers S s → touch q s = true → touch q S = true
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => absurd h (fun e => Bool.noConfusion e)
  | a :: q, b :: s, [], hc, h => by
    rcases or_cases _ _ h with h' | h'
    · exact absurd hc.1 (bne_ne b (and_r _ _ h'))
    · have := touch_cov q s [] hc.2 h'
      rw [touch_nil] at this
      exact absurd this (fun e => Bool.noConfusion e)
  | a :: q, b :: s, c :: S, hc, h => by
    show (((a != 0) && (c != 0)) || touch q S) = true
    rcases or_cases _ _ h with h' | h'
    · rw [and_l _ _ h', ne_bne c (hc.1 (bne_ne b (and_r _ _ h')))]; rfl
    · rw [touch_cov q s S hc.2 h']; cases ((a != 0) && (c != 0)) <;> rfl

theorem cov_step (s q : List Nat) : covers (zadd s q) s := cov_mono s q s (cov_refl s)

theorem rs_grow : ∀ (P : List (List Nat)) (m c e : List Bool) (s : List Nat) (out : List Bool),
    covers (rsweep P m c e s out).2.2.1 s
  | [], _, _, _, s, _ => cov_refl s
  | _ :: _, [], _, _, s, _ => cov_refl s
  | _ :: _, _ :: _, [], _, s, _ => cov_refl s
  | _ :: _, _ :: _, _ :: _, [], s, _ => cov_refl s
  | q :: P, b :: m, x :: c, y :: e, s, out => by
    by_cases ht : (!y && touch q s) = true
    · by_cases hb : b = true
      · rw [rs_add q P b x y m c e s out ht hb]
        exact cov_trans _ _ _ (rs_grow P m c e (zadd s q) (out ++ [true])) (cov_step s q)
      · rw [rs_rej q P b x y m c e s out ht hb]
        exact rs_grow P m c e s (out ++ [false])
    · rw [rs_skip q P b x y m c e s out ht]
      exact rs_grow P m c e s out

def exT : List (List Nat) → List Bool → List Nat → Prop
  | [], _, _ => True
  | _ :: _, [], _ => True
  | q :: P, y :: e, S => (y = true → touch q S = true) ∧ exT P e S

theorem rs_exT : ∀ (P : List (List Nat)) (m c e : List Bool) (s : List Nat) (out : List Bool) (S : List Nat),
    covers S (rsweep P m c e s out).2.2.1 → exT P e S → exT P (rsweep P m c e s out).2.1 S
  | [], _, _, _, _, _, _, _, h => h
  | _ :: _, [], _, _, _, _, _, _, h => h
  | _ :: _, _ :: _, [], _, _, _, _, _, h => h
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _ => trivial
  | q :: P, b :: m, x :: c, y :: e, s, out, S, hS, hE => by
    by_cases ht : (!y && touch q s) = true
    · have hq : touch q s = true := and_r _ _ ht
      by_cases hb : b = true
      · rw [rs_add q P b x y m c e s out ht hb] at hS ⊢
        have hSs : covers S s := cov_trans _ _ _ hS (cov_trans _ _ _ (rs_grow P m c e (zadd s q) (out ++ [true])) (cov_step s q))
        exact ⟨fun _ => touch_cov q s S hSs hq, rs_exT P m c e (zadd s q) (out ++ [true]) S hS hE.2⟩
      · rw [rs_rej q P b x y m c e s out ht hb] at hS ⊢
        have hSs : covers S s := cov_trans _ _ _ hS (rs_grow P m c e s (out ++ [false]))
        exact ⟨fun _ => touch_cov q s S hSs hq, rs_exT P m c e s (out ++ [false]) S hS hE.2⟩
    · rw [rs_skip q P b x y m c e s out ht] at hS ⊢
      exact ⟨hE.1, rs_exT P m c e s out S hS hE.2⟩

theorem exT_falses : ∀ (P : List (List Nat)) (S : List Nat), exT P (falses P.length) S
  | [], _ => trivial
  | _ :: P, S => ⟨fun h => Bool.noConfusion h, exT_falses P S⟩

theorem riter_exT (P : List (List Nat)) (m : List Bool) (n S : List Nat) :
    ∀ k, covers S (riter P m n k).2.2 → exT P (riter P m n k).2.1 S
  | 0, _ => exT_falses P S
  | k + 1, h => by
    have hS : covers S (rsweep P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2 []).2.2.1 := h
    exact rs_exT P m _ _ _ [] S hS (riter_exT P m n S k (cov_trans _ _ _ hS (rs_grow P m _ _ _ [])))

/-- **After |P| sweeps every examined plaquette touches the final support.** -/
theorem examined_touch (P : List (List Nat)) (m : List Bool) (n : List Nat) (hm : P.length = m.length) :
    exT P (riter P m n P.length).2.1 (iter P m n P.length).2 := by
  rw [← (riter_ok P m n hm P.length).2.1]
  exact riter_exT P m n _ P.length (cov_refl _)

end AnimalTouch

#print axioms AnimalTouch.touch_nil
#print axioms AnimalTouch.bne_ne
#print axioms AnimalTouch.ne_bne
#print axioms AnimalTouch.or_cases
#print axioms AnimalTouch.and_l
#print axioms AnimalTouch.and_r
#print axioms AnimalTouch.touch_cov
#print axioms AnimalTouch.cov_step
#print axioms AnimalTouch.rs_grow
#print axioms AnimalTouch.exT
#print axioms AnimalTouch.rs_exT
#print axioms AnimalTouch.exT_falses
#print axioms AnimalTouch.riter_exT
#print axioms AnimalTouch.examined_touch
