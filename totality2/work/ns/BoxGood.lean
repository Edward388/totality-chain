/-
  ns/BoxGood.lean — T37 goal NS-CN1c-9e4j (3h, first part): the half box H = (box R).filter pos satisfies the
  hypothesis Good H of ns/HalfGram.gram_eq (no mode of H equals another mode of H or its negative, nor its own
  negative). Distinctness of the box comes from its delta property (ns/BoxDelta.box_hd with the constant 1):
  the number of occurrences of a box mode x is a natural number m with m = 1 in Q, so m = 1.
  The negatives are excluded by ns/HalfBox.pos_neg (pos(-k) = not pos(k) on the box).
    cntK                       number of occurrences of a mode in a list
    mem_filt                   a member of l.filter p is a member of l with p true
    cnt_filt_t, cnt_filt_f     occurrences in a filter
    cnt_mem_ne                 a member occurs at least once
    cnt_sum                    sum over l of [r = x] equals the number of occurrences, in Q
    mul1, qI_nat_one           qI m = 1 gives m = 1
    box_cnt1, box_cnt, half_cnt  every mode occurs at most once in box R and in the half box
    good_of                    occurrences at most one, modes in the box with pos true: Good
    half_good                  the statement
  Lean 4 core plus ns/HalfSq, ns/HalfBox. Proofs by hand.
-/
import ns.HalfSq
import ns.HalfBox

namespace BoxGood
open LibRat LibRing GalerkinQ FlatV TriZero BoxDelta HalfBox HalfGram

local notation "A" => ratR.add

/-- The number of occurrences of x in l. -/
def cntK (x : K3) : List K3 → Nat
  | [] => 0
  | r :: t => if r = x then cntK x t + 1 else cntK x t

theorem mem_filt (p : K3 → Bool) (x : K3) : ∀ l : List K3, x ∈ l.filter p → x ∈ l ∧ p x = true
  | [], h => nomatch h
  | a :: l, h => by
    have h' : x ∈ (match p a with | true => a :: l.filter p | false => l.filter p) := h
    revert h'
    cases ha : p a with
    | true =>
      intro h'
      cases h' with
      | head => exact ⟨List.Mem.head _, ha⟩
      | tail _ h2 =>
        have r := mem_filt p x l h2
        exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false =>
      intro h'
      have r := mem_filt p x l h'
      exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem cnt_filt_t (p : K3 → Bool) (x : K3) (hx : p x = true) :
    ∀ l : List K3, cntK x (l.filter p) = cntK x l
  | [] => rfl
  | a :: l => by
    show cntK x (match p a with | true => a :: l.filter p | false => l.filter p)
      = (if a = x then cntK x l + 1 else cntK x l)
    cases ha : p a with
    | true =>
      show (if a = x then cntK x (l.filter p) + 1 else cntK x (l.filter p))
        = (if a = x then cntK x l + 1 else cntK x l)
      rw [cnt_filt_t p x hx l]
    | false =>
      show cntK x (l.filter p) = (if a = x then cntK x l + 1 else cntK x l)
      have hne : ¬ a = x := fun e => Bool.noConfusion ((ha.symm.trans (congrArg p e)).trans hx)
      rw [FlatU.ite_f _ _ hne]
      exact cnt_filt_t p x hx l

theorem cnt_filt_f (p : K3 → Bool) (x : K3) (hx : p x = false) :
    ∀ l : List K3, cntK x (l.filter p) = 0
  | [] => rfl
  | a :: l => by
    show cntK x (match p a with | true => a :: l.filter p | false => l.filter p) = 0
    cases ha : p a with
    | true =>
      show (if a = x then cntK x (l.filter p) + 1 else cntK x (l.filter p)) = 0
      have hne : ¬ a = x := fun e => Bool.noConfusion ((ha.symm.trans (congrArg p e)).trans hx)
      rw [FlatU.ite_f _ _ hne]
      exact cnt_filt_f p x hx l
    | false =>
      show cntK x (l.filter p) = 0
      exact cnt_filt_f p x hx l

theorem cnt_mem_ne (x : K3) : ∀ l : List K3, x ∈ l → cntK x l = 0 → False
  | [], h, _ => nomatch h
  | a :: l, hm, hz => by
    cases (inferInstance : Decidable (a = x)) with
    | isTrue e =>
      have t : cntK x (a :: l) = cntK x l + 1 := FlatU.ite_t _ _ e
      rw [t] at hz
      exact Nat.noConfusion hz
    | isFalse e =>
      have t : cntK x (a :: l) = cntK x l := FlatU.ite_f _ _ e
      rw [t] at hz
      cases hm with
      | head => exact e rfl
      | tail _ h2 => exact cnt_mem_ne x l h2 hz

/-- **The sum of the delta at x over l counts the occurrences of x.** -/
theorem cnt_sum (x : K3) : ∀ l : List K3, lsumK (fun r => dl r x (qI 1)) l = qI (Int.ofNat (cntK x l))
  | [] => rfl
  | a :: l => by
    show A (dl a x (qI 1)) (lsumK (fun r => dl r x (qI 1)) l) = qI (Int.ofNat (cntK x (a :: l)))
    rw [cnt_sum x l]
    cases (inferInstance : Decidable (a = x)) with
    | isTrue e =>
      have t : cntK x (a :: l) = cntK x l + 1 := FlatU.ite_t _ _ e
      have d : dl a x (qI 1) = qI 1 := FlatU.ite_t _ _ e
      rw [t, d]
      have s : qI (Int.ofNat (cntK x l + 1)) = addQ (qI (Int.ofNat (cntK x l))) (qI 1) :=
        Triad.qI_add (Int.ofNat (cntK x l)) 1
      rw [s]
      show A (qI 1) (qI (Int.ofNat (cntK x l))) = A (qI (Int.ofNat (cntK x l))) (qI 1)
      lib_ring
    | isFalse e =>
      have t : cntK x (a :: l) = cntK x l := FlatU.ite_f _ _ e
      have d : dl a x (qI 1) = ratR.zero := FlatU.ite_f _ _ e
      rw [t, d]
      lib_ring

theorem mul1 : ∀ m : Nat, m * 1 = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (mul1 m)

theorem qI_nat_one (m : Nat) (h : qI (Int.ofNat m) = qI 1) : m = 1 := by
  have e : Int.ofNat m * Int.ofNat 1 = 1 * Int.ofNat 1 := (normQ_eq_iff _ _ _ _ _ _).1 h
  have e2 : Int.ofNat (m * 1) = Int.ofNat (1 * 1) := e
  have e3 : m * 1 = 1 * 1 := Int.ofNat.inj e2
  exact (mul1 m).symm.trans e3

/-- **A box mode occurs exactly once in the box.** -/
theorem box_cnt1 (R : Nat) (x : K3) (hx : inBox R x = true) : cntK x (box R) = 1 := by
  have hb : lsumK (fun r => dl r x (qI 1)) (box R) = (if inBox R x = true then qI 1 else ratR.zero) :=
    box_hd R x (fun _ => qI 1)
  have h1 : lsumK (fun r => dl r x (qI 1)) (box R) = qI 1 := hb.trans (FlatU.ite_t _ _ hx)
  exact qI_nat_one _ ((cnt_sum x (box R)).symm.trans h1)

theorem box_cnt (R : Nat) (x : K3) : cntK x (box R) = 0 ∨ cntK x (box R) = 1 := by
  cases hb : inBox R x with
  | true => exact Or.inr (box_cnt1 R x hb)
  | false =>
    refine Or.inl ?_
    unfold box
    exact cnt_filt_f (inBox R) x hb _

theorem box_mem (R : Nat) (k : K3) (h : k ∈ box R) : inBox R k = true := by
  unfold box at h
  exact (mem_filt (inBox R) k _ h).2

theorem half_cnt (R : Nat) (x : K3) :
    cntK x ((box R).filter pos) = 0 ∨ cntK x ((box R).filter pos) = 1 := by
  cases hp : pos x with
  | true =>
    rw [cnt_filt_t pos x hp]
    exact box_cnt R x
  | false => exact Or.inl (cnt_filt_f pos x hp _)

theorem pos_contra (R : Nat) (k : K3) (hb : inBox R k = true) (hk : pos k = true) (h : pos (kneg k) = true) :
    False := by
  have pn := pos_neg R k hb
  rw [h, hk] at pn
  exact Bool.noConfusion (pn.trans (rfl : (!true) = false))

/-- **Occurrences at most one and box modes with pos true give Good.** -/
theorem good_of (R : Nat) : ∀ L : List K3, (∀ k, k ∈ L → inBox R k = true ∧ pos k = true) →
    (∀ x, cntK x L = 0 ∨ cntK x L = 1) → Good L
  | [], _, _ => trivial
  | h :: t, hm, hc => by
    have ht0 : cntK h t = 0 := by
      have c := hc h
      have e : cntK h (h :: t) = cntK h t + 1 := FlatU.ite_t _ _ rfl
      rw [e] at c
      cases c with
      | inl c0 => exact Nat.noConfusion c0
      | inr c1 => exact Nat.succ.inj c1
    have hh := hm h (List.Mem.head _)
    refine ⟨fun k hk => ⟨?_, ?_⟩, ?_, good_of R t (fun k hk => hm k (List.Mem.tail _ hk)) ?_⟩
    · intro e
      rw [e] at ht0
      exact cnt_mem_ne k t hk ht0
    · intro e
      have hk' := hm k (List.Mem.tail _ hk)
      have ph : pos (kneg k) = true := by rw [← e]; exact hh.2
      exact pos_contra R k hk'.1 hk'.2 ph
    · intro e
      have ph : pos (kneg h) = true := by rw [← e]; exact hh.2
      exact pos_contra R h hh.1 hh.2 ph
    · intro x
      have c := hc x
      cases (inferInstance : Decidable (h = x)) with
      | isTrue e =>
        rw [← e]
        exact Or.inl ht0
      | isFalse e =>
        have ee : cntK x (h :: t) = cntK x t := FlatU.ite_f _ _ e
        rw [ee] at c
        exact c

/-- **The half box is Good.** -/
theorem half_good (R : Nat) : Good ((box R).filter pos) :=
  good_of R _ (fun k hk =>
    have r := mem_filt pos k (box R) hk
    ⟨box_mem R k r.1, r.2⟩) (half_cnt R)

end BoxGood

#print axioms BoxGood.cntK
#print axioms BoxGood.mem_filt
#print axioms BoxGood.cnt_filt_t
#print axioms BoxGood.cnt_filt_f
#print axioms BoxGood.cnt_mem_ne
#print axioms BoxGood.cnt_sum
#print axioms BoxGood.mul1
#print axioms BoxGood.qI_nat_one
#print axioms BoxGood.box_cnt1
#print axioms BoxGood.box_cnt
#print axioms BoxGood.box_mem
#print axioms BoxGood.half_cnt
#print axioms BoxGood.pos_contra
#print axioms BoxGood.good_of
#print axioms BoxGood.half_good
