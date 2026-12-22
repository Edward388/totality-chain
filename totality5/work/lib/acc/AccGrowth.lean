import lib.Distinct
import lib.acc.AccAndFront
/-
  lib/acc/AccGrowth.lean — T46 shared library, P vs NP cell 5' (round 350, wall W58: linear D5, piece G1).
  Growth of a finite set under one step of an injective map. For a duplicate-free list l, an injective τ and a run
  bound o (every a ∈ l leaves l within o steps: τ^(k+1) a ∉ l for some k < o), the new elements
  D = τ(l) ∖ l satisfy |l| ≤ o · |D| (grow). The map a ↦ (end of its run, step) is injective into D × [0, o)
  (LibDist.pigeon). Hence |l ∪ τ l| ≥ (1 + 1/o) |l|; used with o = 6 for subset sums in Z_6^s × Z_5.
    memE, mem_memE, memE_mem, it, it_inj, srchF, srch_spec, rng, prodR, len_rng, len_app2, len_prodR, mem_rng,
    mem_prodR, grow
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccGrowth
open LibPoly (Dist)

variable {A : Type} [DecidableEq A]

/-- Boolean membership. -/
def memE (a : A) : List A → Bool
  | [] => false
  | b :: l => decide (a = b) || memE a l

theorem memE_mem (a : A) : ∀ l : List A, memE a l = true → a ∈ l
  | [], h => nomatch h
  | b :: l, h => by
    cases q : decide (a = b)
    · have h' : (false || memE a l) = true := by rw [← q]; exact h
      exact List.Mem.tail b (memE_mem a l h')
    · rw [of_decide_eq_true q]; exact List.Mem.head l

theorem mem_memE (a : A) : ∀ l : List A, a ∈ l → memE a l = true
  | _ :: _, .head _ => by show (decide (a = a) || _) = true; rw [decide_eq_true rfl]; rfl
  | b :: l, .tail _ h => by
    show (decide (a = b) || memE a l) = true
    rw [mem_memE a l h]; cases decide (a = b) <;> rfl

/-- τ^k. -/
def it (τ : A → A) : Nat → A → A
  | 0, a => a
  | k + 1, a => τ (it τ k a)

omit [DecidableEq A] in
theorem it_inj (τ : A → A) (hτ : ∀ x y, τ x = τ y → x = y) : ∀ k a b, it τ k a = it τ k b → a = b
  | 0, _, _, h => h
  | k + 1, a, b, h => it_inj τ hτ k a b (hτ _ _ h)

/-- the first i ≥ start (within fuel) with p i, else start + fuel. -/
def srchF (p : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | f + 1 => cond (p i) i (srchF p (i + 1) f)

theorem srch_spec (p : Nat → Bool) : ∀ f i, (∃ k, i ≤ k ∧ k < i + f ∧ p k = true) →
    i ≤ srchF p i f ∧ srchF p i f < i + f ∧ p (srchF p i f) = true ∧ ∀ j, i ≤ j → j < srchF p i f → p j = false
  | 0, i, ⟨k, h1, h2, _⟩ => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl i)
  | f + 1, i, ⟨k, h1, h2, h3⟩ => by
    cases q : p i
    · have ex : ∃ k, i + 1 ≤ k ∧ k < i + 1 + f ∧ p k = true := by
        refine ⟨k, ?_, by rw [Nat.add_right_comm]; exact h2, h3⟩
        match Nat.lt_or_ge i k with
        | .inl l => exact l
        | .inr l =>
          have e : k = i := Nat.le_antisymm l h1
          rw [e, q] at h3; exact absurd h3 (by decide)
      have r := srch_spec p f (i + 1) ex
      have e : srchF p i (f + 1) = srchF p (i + 1) f := by show cond (p i) i _ = _; rw [q]; rfl
      rw [e]
      refine ⟨Nat.le_of_succ_le r.1, ?_, r.2.2.1, ?_⟩
      · rw [show i + (f + 1) = i + 1 + f by lib_nat]; exact r.2.1
      · intro j hj hjr
        match Nat.lt_or_ge j (i + 1) with
        | .inl l =>
          have e2 : j = i := Nat.le_antisymm (Nat.le_of_lt_succ l) hj
          rw [e2]; exact q
        | .inr l => exact r.2.2.2 j l hjr
    · have e : srchF p i (f + 1) = i := by show cond (p i) i _ = _; rw [q]; rfl
      rw [e]
      exact ⟨Nat.le_refl i, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (by rw [Nat.add_succ]; exact Nat.succ_le_succ (Nat.le_add_right i f)),
        q, fun j hj hjr => absurd (Nat.lt_of_le_of_lt hj hjr) (Nat.lt_irrefl i)⟩

/-- (e, 0), …, (e, o − 1). -/
def rng (e : A) : Nat → List (Prod A Nat)
  | 0 => []
  | k + 1 => (e, k) :: rng e k

def prodR (o : Nat) : List A → List (Prod A Nat)
  | [] => []
  | e :: D => rng e o ++ prodR o D

omit [DecidableEq A] in
theorem len_rng (e : A) : ∀ k, (rng e k).length = k
  | 0 => rfl
  | k + 1 => by show (rng e k).length + 1 = k + 1; rw [len_rng e k]

theorem len_app2 {B : Type} : ∀ (x y : List B), (x ++ y).length = x.length + y.length
  | [], y => (Nat.zero_add _).symm
  | _ :: x, y => by
    show (x ++ y).length + 1 = x.length + 1 + y.length
    rw [len_app2 x y]; lib_nat

omit [DecidableEq A] in
theorem len_prodR (o : Nat) : ∀ D : List A, (prodR o D).length = o * D.length
  | [] => rfl
  | e :: D => by
    show (rng e o ++ prodR o D).length = o * (D.length + 1)
    rw [len_app2, len_rng, len_prodR o D]; lib_nat

omit [DecidableEq A] in
theorem mem_rng (e : A) : ∀ o k, k < o → (e, k) ∈ rng e o
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | o + 1, k, h => by
    match Nat.lt_or_ge k o with
    | .inl l => exact List.Mem.tail _ (mem_rng e o k l)
    | .inr l =>
      have e2 : k = o := Nat.le_antisymm (Nat.le_of_lt_succ h) l
      rw [e2]; exact List.Mem.head _

theorem mem_app_l {B : Type} (b : B) : ∀ (x y : List B), b ∈ x → b ∈ x ++ y
  | _ :: _, _, .head _ => List.Mem.head _
  | c :: x, y, .tail _ h => List.Mem.tail c (mem_app_l b x y h)

theorem mem_app_r {B : Type} (b : B) : ∀ (x y : List B), b ∈ y → b ∈ x ++ y
  | [], _, h => h
  | c :: x, y, h => List.Mem.tail c (mem_app_r b x y h)

omit [DecidableEq A] in
theorem mem_prodR (o : Nat) (k : Nat) (hk : k < o) : ∀ (D : List A) (e : A), e ∈ D → (e, k) ∈ prodR o D
  | _ :: _, _, .head _ => mem_app_l _ _ _ (mem_rng _ o k hk)
  | c :: D, e, .tail _ h => mem_app_r _ (rng c o) _ (mem_prodR o k hk D e h)

omit [DecidableEq A] in
theorem mem_map2 {B : Type} (f : A → B) (a : A) : ∀ l : List A, a ∈ l → f a ∈ l.map f
  | _ :: _, .head _ => List.Mem.head _
  | c :: l, .tail _ h => List.Mem.tail (f c) (mem_map2 f a l h)

/-- **Growth: |l| ≤ o · |τ(l) ∖ l|.** -/
theorem grow (l : List A) (hd : Dist l) (τ : A → A) (hτ : ∀ x y, τ x = τ y → x = y) (o : Nat)
    (hrun : ∀ a, a ∈ l → ∃ k, k < o ∧ memE (it τ (k + 1) a) l = false) :
    l.length ≤ o * (LibDist.filt (fun e => !memE e l) (l.map τ)).length := by
  let p : A → Nat → Bool := fun a k => !memE (it τ (k + 1) a) l
  let r : A → Nat := fun a => srchF (p a) 0 o
  have spec : ∀ a, a ∈ l → r a < o ∧ p a (r a) = true ∧ ∀ j, j < r a → p a j = false := by
    intro a ha
    match hrun a ha with
    | ⟨k, hk, hm⟩ =>
      have s := srch_spec (p a) o 0 ⟨k, Nat.zero_le k, by rw [Nat.zero_add]; exact hk,
        by show (!memE (it τ (k + 1) a) l) = true; rw [hm]; rfl⟩
      rw [Nat.zero_add] at s
      exact ⟨s.2.1, s.2.2.1, fun j hj => s.2.2.2 j (Nat.zero_le j) hj⟩
  have inl : ∀ a, a ∈ l → it τ (r a) a ∈ l := by
    intro a ha
    have s := spec a ha
    revert s
    generalize r a = R
    intro s
    cases R with
    | zero => exact ha
    | succ j =>
      have q := s.2.2 j (Nat.lt_succ_self j)
      have q' : memE (it τ (j + 1) a) l = true := by
        revert q; show (!memE (it τ (j + 1) a) l) = false → _
        cases memE (it τ (j + 1) a) l <;> intro q
        · exact absurd q (by decide)
        · rfl
      exact memE_mem _ l q'
  refine Nat.le_trans (LibDist.pigeon (fun a => (it τ (r a + 1) a, r a)) l
    (prodR o (LibDist.filt (fun e => !memE e l) (l.map τ))) hd ?_ ?_) (Nat.le_of_eq (len_prodR o _))
  · intro x y _ _ hxy
    have e1 : r x = r y := (Prod.mk.inj hxy).2
    have e0 : it τ (r x + 1) x = it τ (r y + 1) y := (Prod.mk.inj hxy).1
    rw [← e1] at e0
    exact it_inj τ hτ _ x y e0
  · intro x hx
    have s := spec x hx
    apply mem_prodR o (r x) s.1
    apply LibDist.filt_mem
    · exact mem_map2 τ (it τ (r x) x) l (inl x hx)
    · exact s.2.1

end LibAccGrowth

#print axioms LibAccGrowth.memE_mem
#print axioms LibAccGrowth.mem_memE
#print axioms LibAccGrowth.it_inj
#print axioms LibAccGrowth.srch_spec
#print axioms LibAccGrowth.len_rng
#print axioms LibAccGrowth.len_app2
#print axioms LibAccGrowth.len_prodR
#print axioms LibAccGrowth.mem_rng
#print axioms LibAccGrowth.mem_app_l
#print axioms LibAccGrowth.mem_app_r
#print axioms LibAccGrowth.mem_prodR
#print axioms LibAccGrowth.mem_map2
#print axioms LibAccGrowth.grow
