/-
  lib/acc/AccPrimeList.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, parameter (P1) of window 5): the
  prime list of a formula of found/Pnp815. With the factor certificate fac : Nat → List (Nat × Nat), the primes of
  all MOD m gates of f, without repetition in order of first appearance, form ps; every prime of every gate is in ps
  and sits at the index idxOf p ps; E is the largest exponent.
    memB, dedupN          membership test and repetition-free list (first appearance kept)
    memB_dedupN           memB x (dedupN l) = memB x l
    idxOf, nthD           first index and indexed read (default 0); nth_idxOf, idxOf_lt
    primesF, primesL      primes of the certificates of all modG gates of a formula / list
    maxEF, maxEL          largest exponent of those certificates
    ModsOK P f            every modG m in f satisfies P m
    mods_in_ps            every prime of every gate certificate is in ps = dedupN (primesF fac f)
    mods_le_E             every exponent of every gate certificate is ≤ maxEF fac f
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp815
import lib.ModN

namespace LibAccPrimeList
open Found.Pnp815 LibMod

def memB (a : Nat) : List Nat → Bool
  | [] => false
  | b :: l => (Nat.beq a b || memB a l)

def dedupAux (s : List Nat) : List Nat → List Nat
  | [] => []
  | a :: l => match memB a s with
    | true => dedupAux s l
    | false => a :: dedupAux (a :: s) l

/-- repetition-free list, first appearance kept. -/
def dedupN (l : List Nat) : List Nat := dedupAux [] l

theorem memB_eq {x a : Nat} (h : x = a) (s : List Nat) : memB x s = memB a s := by rw [h]

theorem memB_dedupAux (x : Nat) : ∀ (l s : List Nat), (memB x (dedupAux s l) || memB x s) = (memB x l || memB x s)
  | [], s => by show (false || memB x s) = (false || memB x s); rfl
  | a :: l, s => by
    show (memB x (match memB a s with | true => dedupAux s l | false => a :: dedupAux (a :: s) l) || memB x s)
      = ((Nat.beq x a || memB x l) || memB x s)
    cases ha : memB a s with
    | true =>
      show (memB x (dedupAux s l) || memB x s) = ((Nat.beq x a || memB x l) || memB x s)
      rw [memB_dedupAux x l s]
      cases hx : Nat.beq x a with
      | false => rfl
      | true =>
        rw [memB_eq (beq_true hx) s, ha]
        cases memB x l <;> rfl
    | false =>
      show ((Nat.beq x a || memB x (dedupAux (a :: s) l)) || memB x s) = ((Nat.beq x a || memB x l) || memB x s)
      have ih := memB_dedupAux x l (a :: s)
      have ih' : (memB x (dedupAux (a :: s) l) || (Nat.beq x a || memB x s)) =
          (memB x l || (Nat.beq x a || memB x s)) := ih
      revert ih'
      cases Nat.beq x a <;> cases memB x (dedupAux (a :: s) l) <;> cases memB x l <;> cases memB x s <;>
        intro h <;> first | rfl | exact h | exact h.symm

/-- **Membership is unchanged by removing repetitions.** -/
theorem memB_dedupN (x : Nat) (l : List Nat) : memB x (dedupN l) = memB x l := by
  have h := memB_dedupAux x l []
  have e1 : (memB x (dedupAux [] l) || false) = memB x (dedupAux [] l) := by cases memB x (dedupAux [] l) <;> rfl
  have e2 : (memB x l || false) = memB x l := by cases memB x l <;> rfl
  have h' : (memB x (dedupAux [] l) || memB x []) = (memB x l || memB x []) := h
  show memB x (dedupAux [] l) = memB x l
  rw [← e1, ← e2]; exact h'

/-- first index of a (length when absent). -/
def idxOf (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: l => match Nat.beq a b with
    | true => 0
    | false => idxOf a l + 1

/-- indexed read, 0 past the end. -/
def nthD : List Nat → Nat → Nat
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: l, i + 1 => nthD l i

theorem nth_idxOf (a : Nat) : ∀ l : List Nat, memB a l = true → nthD l (idxOf a l) = a ∧ idxOf a l < l.length
  | [], h => nomatch h
  | b :: l, h => by
    show nthD (b :: l) (match Nat.beq a b with | true => 0 | false => idxOf a l + 1) = a ∧
      (match Nat.beq a b with | true => 0 | false => idxOf a l + 1) < l.length + 1
    cases hb : Nat.beq a b with
    | true => exact ⟨(beq_true hb).symm, Nat.succ_pos _⟩
    | false =>
      have h' : memB a l = true := by
        have h0 : (Nat.beq a b || memB a l) = true := h
        rw [hb] at h0; exact h0
      match nth_idxOf a l h' with
      | ⟨h1, h2⟩ => exact ⟨h1, Nat.succ_lt_succ h2⟩

/-- maximum by Nat.ble (the core maxN lemmas bring in propext). -/
def maxN (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

theorem le_maxL (a b : Nat) : a ≤ maxN a b := by
  unfold maxN
  cases h : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact Nat.le_refl a

theorem le_maxR (a b : Nat) : b ≤ maxN a b := by
  unfold maxN
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl b
  | false =>
    match Nat.lt_or_ge b a with
    | Or.inl h1 => exact Nat.le_of_lt h1
    | Or.inr h1 => rw [Nat.ble_eq_true_of_le h1] at h; exact Bool.noConfusion h

def facPs : List (Nat × Nat) → List Nat
  | [] => []
  | q :: qs => q.1 :: facPs qs

def facMaxE : List (Nat × Nat) → Nat
  | [] => 0
  | q :: qs => maxN q.2 (facMaxE qs)

mutual
/-- primes of the certificates of all MOD gates of a formula. -/
def primesF (fac : Nat → List (Nat × Nat)) : AF → List Nat
  | .var _ => []
  | .neg f => primesF fac f
  | .andG l => primesL fac l
  | .orG l => primesL fac l
  | .modG m l => facPs (fac m) ++ primesL fac l
def primesL (fac : Nat → List (Nat × Nat)) : AFL → List Nat
  | .nil => []
  | .cons f l => primesF fac f ++ primesL fac l
end

mutual
/-- largest exponent of those certificates. -/
def maxEF (fac : Nat → List (Nat × Nat)) : AF → Nat
  | .var _ => 0
  | .neg f => maxEF fac f
  | .andG l => maxEL fac l
  | .orG l => maxEL fac l
  | .modG m l => maxN (facMaxE (fac m)) (maxEL fac l)
def maxEL (fac : Nat → List (Nat × Nat)) : AFL → Nat
  | .nil => 0
  | .cons f l => maxN (maxEF fac f) (maxEL fac l)
end

mutual
/-- every modG m in the formula satisfies P m. -/
def ModsOK (P : Nat → Prop) : AF → Prop
  | .var _ => True
  | .neg f => ModsOK P f
  | .andG l => ModsOKL P l
  | .orG l => ModsOKL P l
  | .modG m l => P m ∧ ModsOKL P l
def ModsOKL (P : Nat → Prop) : AFL → Prop
  | .nil => True
  | .cons f l => ModsOK P f ∧ ModsOKL P l
end

/-- every entry of xs is in S. -/
def SubB (S : List Nat) : List Nat → Prop
  | [] => True
  | x :: xs => memB x S = true ∧ SubB S xs

theorem subB_app (S : List Nat) : ∀ xs ys : List Nat, SubB S (xs ++ ys) → SubB S xs ∧ SubB S ys
  | [], _, h => ⟨trivial, h⟩
  | _ :: xs, ys, ⟨h1, h2⟩ => match subB_app S xs ys h2 with
    | ⟨a, b⟩ => ⟨⟨h1, a⟩, b⟩

mutual
theorem mods_sub (fac : Nat → List (Nat × Nat)) (S : List Nat) :
    ∀ f : AF, SubB S (primesF fac f) → ModsOK (fun m => SubB S (facPs (fac m))) f
  | .var _, _ => trivial
  | .neg f, h => mods_sub fac S f h
  | .andG l, h => mods_subL fac S l h
  | .orG l, h => mods_subL fac S l h
  | .modG m l, h => match subB_app S _ _ h with
    | ⟨h1, h2⟩ => ⟨h1, mods_subL fac S l h2⟩
theorem mods_subL (fac : Nat → List (Nat × Nat)) (S : List Nat) :
    ∀ l : AFL, SubB S (primesL fac l) → ModsOKL (fun m => SubB S (facPs (fac m))) l
  | .nil, _ => trivial
  | .cons f l, h => match subB_app S _ _ h with
    | ⟨h1, h2⟩ => ⟨mods_sub fac S f h1, mods_subL fac S l h2⟩
end

theorem subB_self_dedup : ∀ (l S : List Nat), (∀ x, memB x l = true → memB x S = true) → SubB S l
  | [], _, _ => trivial
  | x :: l, S, h => ⟨h x (by show (Nat.beq x x || memB x l) = true; rw [beq_self]; rfl),
      subB_self_dedup l S (fun y hy => h y (by show (Nat.beq y x || memB y l) = true; rw [hy]; cases Nat.beq y x <;> rfl))⟩

/-- **Every prime of every gate certificate is in ps.** -/
theorem mods_in_ps (fac : Nat → List (Nat × Nat)) (f : AF) :
    ModsOK (fun m => SubB (dedupN (primesF fac f)) (facPs (fac m))) f :=
  mods_sub fac _ f (subB_self_dedup _ _ (fun x hx => by rw [memB_dedupN]; exact hx))

/-- every exponent of the certificate is ≤ B. -/
def ExpLe (B : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | q :: qs => q.2 ≤ B ∧ ExpLe B qs

theorem expLe_mono {B C : Nat} (h : B ≤ C) : ∀ qs, ExpLe B qs → ExpLe C qs
  | [], _ => trivial
  | _ :: qs, ⟨h1, h2⟩ => ⟨Nat.le_trans h1 h, expLe_mono h qs h2⟩

theorem expLe_max : ∀ qs, ExpLe (facMaxE qs) qs
  | [] => trivial
  | q :: qs => ⟨le_maxL _ _, expLe_mono (le_maxR _ _) qs (expLe_max qs)⟩

mutual
theorem mods_le (fac : Nat → List (Nat × Nat)) :
    ∀ (f : AF) (B : Nat), maxEF fac f ≤ B → ModsOK (fun m => ExpLe B (fac m)) f
  | .var _, _, _ => trivial
  | .neg f, B, h => mods_le fac f B h
  | .andG l, B, h => mods_leL fac l B h
  | .orG l, B, h => mods_leL fac l B h
  | .modG m l, B, h =>
    ⟨expLe_mono (Nat.le_trans (le_maxL _ _) h) _ (expLe_max _),
     mods_leL fac l B (Nat.le_trans (le_maxR _ _) h)⟩
theorem mods_leL (fac : Nat → List (Nat × Nat)) :
    ∀ (l : AFL) (B : Nat), maxEL fac l ≤ B → ModsOKL (fun m => ExpLe B (fac m)) l
  | .nil, _, _ => trivial
  | .cons f l, B, h =>
    ⟨mods_le fac f B (Nat.le_trans (le_maxL _ _) h), mods_leL fac l B (Nat.le_trans (le_maxR _ _) h)⟩
end

/-- **Every exponent of every gate certificate is ≤ E.** -/
theorem mods_le_E (fac : Nat → List (Nat × Nat)) (f : AF) : ModsOK (fun m => ExpLe (maxEF fac f) (fac m)) f :=
  mods_le fac f _ (Nat.le_refl _)

end LibAccPrimeList

#print axioms LibAccPrimeList.memB_dedupAux
#print axioms LibAccPrimeList.memB_dedupN
#print axioms LibAccPrimeList.nth_idxOf
#print axioms LibAccPrimeList.subB_app
#print axioms LibAccPrimeList.mods_sub
#print axioms LibAccPrimeList.subB_self_dedup
#print axioms LibAccPrimeList.mods_in_ps
#print axioms LibAccPrimeList.expLe_max
#print axioms LibAccPrimeList.mods_le
#print axioms LibAccPrimeList.mods_le_E

#print axioms LibAccPrimeList.memB_eq
#print axioms LibAccPrimeList.le_maxL
#print axioms LibAccPrimeList.le_maxR
#print axioms LibAccPrimeList.mods_subL
#print axioms LibAccPrimeList.expLe_mono
#print axioms LibAccPrimeList.mods_leL
