/-
  ym/S2cDec — T27, cycle 36 (S2c, step 7): the selected sum of a mask S = C ⊔ R splits, with disjoint supports.
    zadd_comm, zadd_assoc, zadd_swap     the link vectors form a commutative monoid
    diffB S C                             the rest R = S ∧ ¬C;  cnt_split  cnt S = cnt C + cnt R  (C ≤ S)
    selS_split                            selS (a + b) P S = selS a P C + selS b P R
    cov_add, cov_selS                     the support covering a and every C-plaquette covers selS a P C
    avoid, avoid_add, avoid_selS          the R-plaquettes miss the support, hence so does selS b P R
    disj_of                               covered by s and missing s ⇒ disjoint
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.S2cSplit
import lib.Semi

namespace S2cDec

open YMChain LinkIntegral GKS StrongZ2 S2cMask S2cComp S2cIter S2cCov S2cSplit

theorem zadd_comm : ∀ a b : List Nat, zadd a b = zadd b a
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by show (x + y) :: zadd a b = (y + x) :: zadd b a; rw [Nat.add_comm, zadd_comm a b]

theorem zadd_nil_r : ∀ a : List Nat, zadd a [] = a
  | [] => rfl
  | _ :: _ => rfl

theorem zadd_assoc : ∀ a b c : List Nat, zadd (zadd a b) c = zadd a (zadd b c)
  | [], b, c => rfl
  | x :: a, [], c => rfl
  | x :: a, y :: b, [] => rfl
  | x :: a, y :: b, z :: c => by
    show (x + y + z) :: zadd (zadd a b) c = (x + (y + z)) :: zadd a (zadd b c)
    rw [Nat.add_assoc, zadd_assoc a b c]

theorem zadd_swap (a b c : List Nat) : zadd (zadd a b) c = zadd (zadd a c) b := by
  rw [zadd_assoc, zadd_comm b c, ← zadd_assoc]

def diffB : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | s :: S, c :: C => (s && !c) :: diffB S C

theorem selS_shift : ∀ (a d : List Nat) (P : List (List Nat)) (m : List Bool), selS (zadd a d) P m = zadd (selS a P m) d
  | a, d, [], _ => rfl
  | a, d, _ :: _, [] => rfl
  | a, d, q :: P, b :: m => by
    show (if b = true then selS (zadd (zadd a d) q) P m else selS (zadd a d) P m) = zadd (if b = true then selS (zadd a q) P m else selS a P m) d
    by_cases hb : b = true
    · rw [FiniteRecChain.ite_pos' _ _ hb, FiniteRecChain.ite_pos' _ _ hb, zadd_swap, selS_shift (zadd a q) d P m]
    · rw [FiniteRecChain.ite_neg' _ _ hb, FiniteRecChain.ite_neg' _ _ hb, selS_shift a d P m]

theorem selS_split : ∀ (a b : List Nat) (P : List (List Nat)) (S C : List Bool), P.length = S.length → S.length = C.length → leB C S →
    selS (zadd a b) P S = zadd (selS a P C) (selS b P (diffB S C))
  | a, b, [], [], [], _, _, _ => rfl
  | a, b, q :: P, s :: S, c :: C, h1, h2, hl => by
    have h1' : P.length = S.length := Nat.succ.inj h1
    have h2' : S.length = C.length := Nat.succ.inj h2
    show (if s = true then selS (zadd (zadd a b) q) P S else selS (zadd a b) P S) =
      zadd (if c = true then selS (zadd a q) P C else selS a P C) (if (s && !c) = true then selS (zadd b q) P (diffB S C) else selS b P (diffB S C))
    cases c with
    | true =>
      have hs : s = true := hl.1 rfl
      rw [hs, FiniteRecChain.ite_pos' _ _ rfl, FiniteRecChain.ite_pos' _ _ rfl, FiniteRecChain.ite_neg' _ _ (fun e => Bool.noConfusion e),
        zadd_swap, selS_split (zadd a q) b P S C h1' h2' hl.2]
    | false =>
      cases s with
      | true =>
        rw [FiniteRecChain.ite_pos' _ _ rfl, FiniteRecChain.ite_neg' _ _ (fun e => Bool.noConfusion e), FiniteRecChain.ite_pos' _ _ (show (true && !false) = true from rfl),
          zadd_assoc, selS_split a (zadd b q) P S C h1' h2' hl.2]
      | false =>
        rw [FiniteRecChain.ite_neg' _ _ (fun e => Bool.noConfusion e), FiniteRecChain.ite_neg' _ _ (fun e => Bool.noConfusion e),
          FiniteRecChain.ite_neg' _ _ (fun e => Bool.noConfusion e), selS_split a b P S C h1' h2' hl.2]

theorem cnt_split : ∀ (S C : List Bool), S.length = C.length → leB C S → cnt S = cnt C + cnt (diffB S C)
  | [], [], _, _ => rfl
  | s :: S, c :: C, h, hl => by
    have ih := cnt_split S C (Nat.succ.inj h) hl.2
    show (if s = true then 1 else 0) + cnt S = ((if c = true then 1 else 0) + cnt C) + ((if (s && !c) = true then 1 else 0) + cnt (diffB S C))
    rw [ih]
    cases c with
    | true =>
      rw [hl.1 rfl]
      show 1 + (cnt C + cnt (diffB S C)) = (1 + cnt C) + (0 + cnt (diffB S C)); lib_nat
    | false =>
      cases s with
      | true => show 1 + (cnt C + cnt (diffB S C)) = (0 + cnt C) + (1 + cnt (diffB S C)); lib_nat
      | false => show 0 + (cnt C + cnt (diffB S C)) = (0 + cnt C) + (0 + cnt (diffB S C)); lib_nat

theorem cov_add : ∀ (s a b : List Nat), covers s a → covers s b → covers s (zadd a b)
  | s, [], b, _, hb => hb
  | s, _ :: _, [], ha, _ => ha
  | [], x :: a, y :: b, ha, hb => ⟨by rw [ha.1, hb.1], cov_add [] a b ha.2 hb.2⟩
  | z :: s, x :: a, y :: b, ha, hb => ⟨fun hxy => by
      cases x with
      | zero => exact hb.1 (by rw [Nat.zero_add] at hxy; exact hxy)
      | succ x => exact ha.1 (fun e => Nat.noConfusion e), cov_add s a b ha.2 hb.2⟩

theorem cov_selS : ∀ (s a : List Nat) (P : List (List Nat)) (C : List Bool), covers s a → allCov P C s → covers s (selS a P C)
  | s, a, [], _, ha, _ => ha
  | s, a, _ :: _, [], ha, _ => ha
  | s, a, q :: P, c :: C, ha, hc => by
    show covers s (if c = true then selS (zadd a q) P C else selS a P C)
    by_cases h : c = true
    · rw [FiniteRecChain.ite_pos' _ _ h]; exact cov_selS s (zadd a q) P C (cov_add s a q ha (hc.1 h)) hc.2
    · rw [FiniteRecChain.ite_neg' _ _ h]; exact cov_selS s a P C ha hc.2

def avoid : List Nat → List Nat → Prop
  | _, [] => True
  | [], _ :: _ => True
  | a :: s, b :: x => (a ≠ 0 → b = 0) ∧ avoid s x

theorem touch_avoid : ∀ (q s : List Nat), touch q s = false → avoid s q
  | [], s, _ => by cases s <;> trivial
  | _ :: _, [], _ => trivial
  | b :: q, a :: s, h => by
    have h' : (((b != 0) && (a != 0)) || touch q s) = false := h
    cases hb : (b != 0) <;> cases ha : (a != 0) <;> cases ht : touch q s <;> rw [hb, ha, ht] at h'
    all_goals first | exact absurd h' (fun e => Bool.noConfusion e) | skip
    · exact ⟨fun _ => by cases b with
        | zero => rfl
        | succ b => exact absurd hb (fun e => Bool.noConfusion e), touch_avoid q s ht⟩
    · exact ⟨fun _ => by cases b with
        | zero => rfl
        | succ b => exact absurd hb (fun e => Bool.noConfusion e), touch_avoid q s ht⟩
    · exact ⟨fun hna => by cases a with
        | zero => exact absurd rfl hna
        | succ a => exact absurd ha (fun e => Bool.noConfusion e), touch_avoid q s ht⟩

theorem avoid_add : ∀ (s a b : List Nat), avoid s a → avoid s b → avoid s (zadd a b)
  | _, [], b, _, hb => hb
  | _, _ :: _, [], ha, _ => ha
  | [], _ :: _, _ :: _, _, _ => trivial
  | z :: s, x :: a, y :: b, ha, hb => ⟨fun hz => by rw [ha.1 hz, hb.1 hz], avoid_add s a b ha.2 hb.2⟩

def restAv : List (List Nat) → List Bool → List Nat → Prop
  | [], _, _ => True
  | _ :: _, [], _ => True
  | q :: P, r :: R, s => (r = true → avoid s q) ∧ restAv P R s

theorem avoid_selS : ∀ (s b : List Nat) (P : List (List Nat)) (R : List Bool), avoid s b → restAv P R s → avoid s (selS b P R)
  | s, b, [], _, hb, _ => hb
  | s, b, _ :: _, [], hb, _ => hb
  | s, b, q :: P, r :: R, hb, hr => by
    show avoid s (if r = true then selS (zadd b q) P R else selS b P R)
    by_cases h : r = true
    · rw [FiniteRecChain.ite_pos' _ _ h]; exact avoid_selS s (zadd b q) P R (avoid_add s b q hb (hr.1 h)) hr.2
    · rw [FiniteRecChain.ite_neg' _ _ h]; exact avoid_selS s b P R hb hr.2

theorem rest_of_closed : ∀ (P : List (List Nat)) (S C : List Bool) (s : List Nat), closedM P S C s → restAv P (diffB S C) s
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, _ => trivial
  | _ :: _, _ :: _, [], _, _ => trivial
  | q :: P, _ :: S, _ :: C, s, h => ⟨fun hr => touch_avoid q s (h.1 hr), rest_of_closed P S C s h.2⟩

theorem disj_of : ∀ (s a b : List Nat), covers s a → avoid s b → disj a b
  | _, [], _, _, _ => trivial
  | _, _ :: _, [], _, _ => trivial
  | [], x :: a, y :: b, ha, hb => ⟨Or.inl ha.1, disj_of [] a b ha.2 (by cases b <;> trivial)⟩
  | z :: s, x :: a, y :: b, ha, hb => ⟨by
      cases x with
      | zero => exact Or.inl rfl
      | succ x => exact Or.inr (hb.1 (ha.1 (fun e => Nat.noConfusion e))), disj_of s a b ha.2 hb.2⟩

theorem iter_le (P : List (List Nat)) (S : List Bool) (n : List Nat) (hm : P.length = S.length) : ∀ k, leB (iter P S n k).1 S
  | 0 => by show leB (falses P.length) S; rw [hm]; exact leB_falses S
  | k + 1 => sweep_le P S _ _ hm (by rw [← hm, iter_len P S n hm k]) (iter_le P S n hm k)

theorem len_diffB : ∀ S C : List Bool, S.length = C.length → (diffB S C).length = S.length
  | [], [], _ => rfl
  | _ :: S, _ :: C, h => congrArg Nat.succ (len_diffB S C (Nat.succ.inj h))

section Fact
variable {R : Type} (K : DetChain.CRing R)

theorem ind_and (a b : Bool) : ind K (a && b) = K.mul (ind K a) (ind K b) := by
  cases a <;> cases b
  · show K.zero = K.mul K.zero K.zero; rw [DetChain.mul_zero]
  · show K.zero = K.mul K.zero K.one; rw [K.mul_comm, K.one_mul]
  · show K.zero = K.mul K.one K.zero; rw [K.one_mul]
  · show K.one = K.mul K.one K.one; rw [K.one_mul]

/-- **The term of S factors through its component C and the rest R.** -/
theorem GM_fact (t : R) (n : List Nat) (P : List (List Nat)) (S : List Bool) (hm : P.length = S.length) :
    GM K t n P S = K.mul (GM K t n P (iter P S n P.length).1) (GM K t [] P (diffB S (iter P S n P.length).1)) := by
  have hC : (iter P S n P.length).1.length = P.length := iter_len P S n hm _
  have hSC : S.length = (iter P S n P.length).1.length := by rw [hC, hm]
  have hle := iter_le P S n hm P.length
  have hcl := comp_closed P S n hm
  have hcov := iter_cov P S n P.length
  generalize (iter P S n P.length).1 = C at hC hSC hle hcl hcov ⊢
  generalize (iter P S n P.length).2 = sp at hcl hcov
  rw [GM_eq K t n P S hm, GM_eq K t n P C hC.symm, GM_eq K t [] P (diffB S C) (by rw [len_diffB S C hSC, hm]),
    cnt_split S C hSC hle, pwR_add]
  have hsel : selS n P S = zadd (selS n P C) (selS [] P (diffB S C)) := by
    rw [← selS_split n [] P S C hm hSC hle, zadd_nil_r]
  have hd : disj (selS n P C) (selS [] P (diffB S C)) :=
    disj_of sp _ _ (cov_selS sp n P C hcov.1 hcov.2) (avoid_selS sp [] P _ (by cases sp <;> trivial) (rest_of_closed P S C sp hcl))
  rw [hsel, evenAll_disj _ _ hd, ind_and]
  generalize pwR K t (cnt C) = A
  generalize pwR K t (cnt (diffB S C)) = B
  generalize ind K (evenAll (selS n P C)) = X
  generalize ind K (evenAll (selS [] P (diffB S C))) = Y
  rw [K.mul_assoc, ← K.mul_assoc B, K.mul_comm B X, K.mul_assoc X, ← K.mul_assoc A]

end Fact

end S2cDec

#print axioms S2cDec.zadd_comm
#print axioms S2cDec.zadd_nil_r
#print axioms S2cDec.zadd_assoc
#print axioms S2cDec.zadd_swap
#print axioms S2cDec.diffB
#print axioms S2cDec.selS_shift
#print axioms S2cDec.selS_split
#print axioms S2cDec.cnt_split
#print axioms S2cDec.cov_add
#print axioms S2cDec.cov_selS
#print axioms S2cDec.avoid
#print axioms S2cDec.touch_avoid
#print axioms S2cDec.avoid_add
#print axioms S2cDec.restAv
#print axioms S2cDec.avoid_selS
#print axioms S2cDec.rest_of_closed
#print axioms S2cDec.disj_of
#print axioms S2cDec.iter_le
#print axioms S2cDec.len_diffB
#print axioms S2cDec.ind_and
#print axioms S2cDec.GM_fact
