/-
  ym/AnimalRec — T27, cycle 40 (area law, lattice-animal count, step 1): the recording sweep.
  As S2cComp.sweep, but with a mask e of examined plaquettes: a plaquette not yet examined whose links meet the support is
  examined once, its mask bit b is written out, and it is added when b = true.
    rsweep P m c e s        → (c', e', s', bits written)
    rsweep_agree            (c', s') are those of sweep P m c s, provided every selected plaquette is examined (c ≤ e) and
                            every examined unselected plaquette has b = false (consistency)
  Decoding (next cycle) replays the same sweep reading the bits instead of the mask, so the mask restricted to the examined
  plaquettes — the whole connected component — is recovered from the bit string.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.S2cFinal

namespace AnimalRec

open YMChain GKS S2cComp

def rsweep : List (List Nat) → List Bool → List Bool → List Bool → List Nat → List Bool → List Bool × List Bool × List Nat × List Bool
  | [], _, c, e, s, out => (c, e, s, out)
  | _ :: _, [], c, e, s, out => (c, e, s, out)
  | _ :: _, _ :: _, [], e, s, out => ([], e, s, out)
  | _ :: _, _ :: _, _ :: _, [], s, out => ([], [], s, out)
  | q :: P, b :: m, x :: c, y :: e, s, out =>
    if (!y && touch q s) = true then
      if b = true then
        ((true :: (rsweep P m c e (zadd s q) (out ++ [true])).1), (true :: (rsweep P m c e (zadd s q) (out ++ [true])).2.1),
          (rsweep P m c e (zadd s q) (out ++ [true])).2.2.1, (rsweep P m c e (zadd s q) (out ++ [true])).2.2.2)
      else
        ((x :: (rsweep P m c e s (out ++ [false])).1), (true :: (rsweep P m c e s (out ++ [false])).2.1),
          (rsweep P m c e s (out ++ [false])).2.2.1, (rsweep P m c e s (out ++ [false])).2.2.2)
    else
      ((x :: (rsweep P m c e s out).1), (y :: (rsweep P m c e s out).2.1), (rsweep P m c e s out).2.2.1, (rsweep P m c e s out).2.2.2)

/-- Consistency of (c, e) with the mask m: selected ⇒ examined, examined and unselected ⇒ not in m. -/
def Inv : List Bool → List Bool → List Bool → Prop
  | [], _, _ => True
  | _ :: _, [], _ => True
  | _ :: _, _ :: _, [] => True
  | b :: m, x :: c, y :: e => (x = true → y = true) ∧ (y = true → x = false → b = false) ∧ Inv m c e

theorem dec_cases (b x y t : Bool) (h1 : x = true → y = true) (h2 : y = true → x = false → b = false) :
    ((!y && t) = true ∧ b = true) ∨ ((!y && t) = true ∧ b = false ∧ x = false) ∨ ((!y && t) = false ∧ (b && !x && t) = false) := by
  cases b <;> cases x <;> cases y <;> cases t <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | exact absurd (h1 rfl) (fun e => Bool.noConfusion e)
    | exact absurd (h2 rfl rfl) (fun e => Bool.noConfusion e)


theorem rs_add (q : List Nat) (P : List (List Nat)) (b x y : Bool) (m c e : List Bool) (s : List Nat) (out : List Bool)
    (ht : (!y && touch q s) = true) (hb : b = true) : rsweep (q :: P) (b :: m) (x :: c) (y :: e) s out = ((true :: (rsweep P m c e (zadd s q) (out ++ [true])).1), (true :: (rsweep P m c e (zadd s q) (out ++ [true])).2.1), (rsweep P m c e (zadd s q) (out ++ [true])).2.2.1, (rsweep P m c e (zadd s q) (out ++ [true])).2.2.2) := by
  show (if (!y && touch q s) = true then (if b = true then ((true :: (rsweep P m c e (zadd s q) (out ++ [true])).1), (true :: (rsweep P m c e (zadd s q) (out ++ [true])).2.1), (rsweep P m c e (zadd s q) (out ++ [true])).2.2.1, (rsweep P m c e (zadd s q) (out ++ [true])).2.2.2) else ((x :: (rsweep P m c e s (out ++ [false])).1), (true :: (rsweep P m c e s (out ++ [false])).2.1), (rsweep P m c e s (out ++ [false])).2.2.1, (rsweep P m c e s (out ++ [false])).2.2.2)) else ((x :: (rsweep P m c e s out).1), (y :: (rsweep P m c e s out).2.1), (rsweep P m c e s out).2.2.1, (rsweep P m c e s out).2.2.2)) = _
  rw [FiniteRecChain.ite_pos' _ _ ht, FiniteRecChain.ite_pos' _ _ hb]

theorem rs_rej (q : List Nat) (P : List (List Nat)) (b x y : Bool) (m c e : List Bool) (s : List Nat) (out : List Bool)
    (ht : (!y && touch q s) = true) (hb : ¬ b = true) : rsweep (q :: P) (b :: m) (x :: c) (y :: e) s out = ((x :: (rsweep P m c e s (out ++ [false])).1), (true :: (rsweep P m c e s (out ++ [false])).2.1), (rsweep P m c e s (out ++ [false])).2.2.1, (rsweep P m c e s (out ++ [false])).2.2.2) := by
  show (if (!y && touch q s) = true then (if b = true then ((true :: (rsweep P m c e (zadd s q) (out ++ [true])).1), (true :: (rsweep P m c e (zadd s q) (out ++ [true])).2.1), (rsweep P m c e (zadd s q) (out ++ [true])).2.2.1, (rsweep P m c e (zadd s q) (out ++ [true])).2.2.2) else ((x :: (rsweep P m c e s (out ++ [false])).1), (true :: (rsweep P m c e s (out ++ [false])).2.1), (rsweep P m c e s (out ++ [false])).2.2.1, (rsweep P m c e s (out ++ [false])).2.2.2)) else ((x :: (rsweep P m c e s out).1), (y :: (rsweep P m c e s out).2.1), (rsweep P m c e s out).2.2.1, (rsweep P m c e s out).2.2.2)) = _
  rw [FiniteRecChain.ite_pos' _ _ ht, FiniteRecChain.ite_neg' _ _ hb]

theorem rs_skip (q : List Nat) (P : List (List Nat)) (b x y : Bool) (m c e : List Bool) (s : List Nat) (out : List Bool)
    (ht : ¬ (!y && touch q s) = true) : rsweep (q :: P) (b :: m) (x :: c) (y :: e) s out = ((x :: (rsweep P m c e s out).1), (y :: (rsweep P m c e s out).2.1), (rsweep P m c e s out).2.2.1, (rsweep P m c e s out).2.2.2) := by
  show (if (!y && touch q s) = true then (if b = true then ((true :: (rsweep P m c e (zadd s q) (out ++ [true])).1), (true :: (rsweep P m c e (zadd s q) (out ++ [true])).2.1), (rsweep P m c e (zadd s q) (out ++ [true])).2.2.1, (rsweep P m c e (zadd s q) (out ++ [true])).2.2.2) else ((x :: (rsweep P m c e s (out ++ [false])).1), (true :: (rsweep P m c e s (out ++ [false])).2.1), (rsweep P m c e s (out ++ [false])).2.2.1, (rsweep P m c e s (out ++ [false])).2.2.2)) else ((x :: (rsweep P m c e s out).1), (y :: (rsweep P m c e s out).2.1), (rsweep P m c e s out).2.2.1, (rsweep P m c e s out).2.2.2)) = _
  rw [FiniteRecChain.ite_neg' _ _ ht]

theorem sw_add (q : List Nat) (P : List (List Nat)) (b x : Bool) (m c : List Bool) (s : List Nat)
    (h : (b && !x && touch q s) = true) : sweep (q :: P) (b :: m) (x :: c) s = ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2) := by
  show (if (b && !x && touch q s) = true then ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
    else ((x :: (sweep P m c s).1), (sweep P m c s).2)) = _
  rw [FiniteRecChain.ite_pos' _ _ h]

theorem sw_skip (q : List Nat) (P : List (List Nat)) (b x : Bool) (m c : List Bool) (s : List Nat)
    (h : ¬ (b && !x && touch q s) = true) : sweep (q :: P) (b :: m) (x :: c) s = ((x :: (sweep P m c s).1), (sweep P m c s).2) := by
  show (if (b && !x && touch q s) = true then ((true :: (sweep P m c (zadd s q)).1), (sweep P m c (zadd s q)).2)
    else ((x :: (sweep P m c s).1), (sweep P m c s).2)) = _
  rw [FiniteRecChain.ite_neg' _ _ h]

/-- **The recording sweep selects exactly what the plain sweep selects.** -/
theorem rsweep_agree : ∀ (P : List (List Nat)) (m c e : List Bool) (s : List Nat) (out : List Bool),
    P.length = m.length → m.length = c.length → c.length = e.length → Inv m c e →
    (rsweep P m c e s out).1 = (sweep P m c s).1 ∧ (rsweep P m c e s out).2.2.1 = (sweep P m c s).2
  | [], [], [], [], _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | q :: P, b :: m, x :: c, y :: e, s, out, h1, h2, h3, hI => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = c.length := Nat.succ.inj h2
    have h3' : c.length = e.length := Nat.succ.inj h3
    rcases dec_cases b x y (touch q s) hI.1 hI.2.1 with ⟨ht, hb⟩ | ⟨ht, hb, hx⟩ | ⟨ht, hs⟩
    · -- examined now, added
      have hx : x = false := by cases x with
        | false => rfl
        | true => exact absurd (hI.1 rfl) (by cases y <;> first | exact fun e => Bool.noConfusion e | exact fun _ => absurd ht (fun e => Bool.noConfusion e))
      have hsw : (b && !x && touch q s) = true := by
        rw [hb, hx]; cases y <;> cases hq : touch q s <;> first | rfl | (rw [hq] at ht; exact absurd ht (fun e => Bool.noConfusion e))
      have ih := rsweep_agree P m c e (zadd s q) (out ++ [true]) h1' h2' h3' hI.2.2
      rw [rs_add q P b x y m c e s out ht hb, sw_add q P b x m c s hsw]
      exact ⟨congrArg (List.cons true) ih.1, ih.2⟩
    · -- examined now, rejected
      have hsw : ¬ (b && !x && touch q s) = true := by rw [hb]; exact fun e => Bool.noConfusion e
      have ih := rsweep_agree P m c e s (out ++ [false]) h1' h2' h3' hI.2.2
      have hb' : ¬ b = true := by rw [hb]; exact fun e => Bool.noConfusion e
      rw [rs_rej q P b x y m c e s out ht hb', sw_skip q P b x m c s hsw]
      exact ⟨congrArg (List.cons x) ih.1, ih.2⟩
    · -- not examined now, not added
      have ht' : ¬ (!y && touch q s) = true := by rw [ht]; exact fun e => Bool.noConfusion e
      have hsw : ¬ (b && !x && touch q s) = true := by rw [hs]; exact fun e => Bool.noConfusion e
      have ih := rsweep_agree P m c e s out h1' h2' h3' hI.2.2
      rw [rs_skip q P b x y m c e s out ht', sw_skip q P b x m c s hsw]
      exact ⟨congrArg (List.cons x) ih.1, ih.2⟩

end AnimalRec

#print axioms AnimalRec.rsweep
#print axioms AnimalRec.Inv
#print axioms AnimalRec.dec_cases
#print axioms AnimalRec.rs_add
#print axioms AnimalRec.rs_rej
#print axioms AnimalRec.rs_skip
#print axioms AnimalRec.sw_add
#print axioms AnimalRec.sw_skip
#print axioms AnimalRec.rsweep_agree
