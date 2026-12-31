/-
  T202, continuity over profinite sets. found/CondCont — in the classical
  point, for the Cantor set 2^ℕ = lim 2^N and a discrete set X, the
  condensed value X(2^ℕ) = C(2^ℕ, X) is the colimit of the finite values
  X^(2^N):
  * a continuous (locally constant) map 2^ℕ → X is uniformly locally
    constant (fan theorem, found/Fan);
  * so it factors through the first N bits, 2^ℕ → 2^N (every element of
    C(2^ℕ, X) comes from some stage);
  * composites of finite-stage maps with the projections are continuous;
  * two finite-stage maps have the same composite iff they agree at a
    common later stage after the transition maps (the colimit relation);
  * the same for every closed subset of 2^ℕ (the branches of a pruned tree,
    i.e. every light profinite set): a non-expanding retraction onto it
    makes each continuous map on it factor through a finite stage.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fan

namespace Found

namespace CC

open CP Fan

variable (K : Classical') {X : Type}

/-- locally constant (= continuous into a discrete set) -/
def Cont (f : (Nat → Bool) → X) : Prop := ∀ α, ∃ n, ∀ β, Agree α β n → f β = f α

/-- uniformly locally constant at depth N -/
def Unif (f : (Nat → Bool) → X) (N : Nat) : Prop := ∀ α β, Agree α β N → f α = f β

theorem agree_symm {α β : Nat → Bool} {n : Nat} (h : Agree α β n) : Agree β α n := fun i hi => (h i hi).symm

theorem agree_trans {α β γ : Nat → Bool} {n : Nat} (h : Agree α β n) (h' : Agree β γ n) : Agree α γ n :=
  fun i hi => (h i hi).trans (h' i hi)

theorem agree_le {α β : Nat → Bool} {n N : Nat} (hn : n ≤ N) (h : Agree α β N) : Agree α β n :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hn)

include K in
/-- continuous maps on Cantor space are uniformly continuous -/
theorem uniform (f : (Nat → Bool) → X) (hf : Cont f) : ∃ N, Unif f N := by
  let B : (Nat → Bool) → Nat → Prop := fun α n => ∀ β, Agree α β n → f β = f α
  have loc : ∀ α β n, (∀ i, i < n → α i = β i) → B α n → B β n := fun α β n hab hα γ hβγ =>
    (hα γ (agree_trans hab hβγ)).trans (hα β hab).symm
  match fan K B loc hf with
  | ⟨N, hN⟩ => exact ⟨N, fun α β h => match hN α with
    | ⟨_, hn, hb⟩ => (hb β (agree_le hn h)).symm⟩

/-! ## finite stages 2^N as lists of bits -/

/-- the first n bits -/
def pre : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, α => α 0 :: pre n (fun i => α (i + 1))

/-- read a list as a point, padded with false -/
def nth : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, i + 1 => nth l i

def take' : Nat → List Bool → List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, b :: l => b :: take' n l

def len : List Bool → Nat
  | [] => 0
  | _ :: l => len l + 1

theorem nth_pre : (n : Nat) → (α : Nat → Bool) → Agree α (nth (pre n α)) n
  | 0, _ => fun _ hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, α => fun i hi => match i, hi with
    | 0, _ => rfl
    | i + 1, hi => nth_pre n (fun j => α (j + 1)) i (Nat.lt_of_succ_lt_succ hi)

theorem pre_congr : (n : Nat) → (α β : Nat → Bool) → Agree α β n → pre n α = pre n β
  | 0, _, _, _ => rfl
  | n + 1, α, β, h => by
    show α 0 :: pre n (fun i => α (i + 1)) = β 0 :: pre n (fun i => β (i + 1))
    rw [h 0 (Nat.succ_pos n), pre_congr n _ _ (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem len_pre : (n : Nat) → (α : Nat → Bool) → len (pre n α) = n
  | 0, _ => rfl
  | n + 1, α => congrArg (· + 1) (len_pre n (fun i => α (i + 1)))

theorem pre_nth : (l : List Bool) → pre (len l) (nth l) = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (pre_nth l)

theorem take_pre : (m L : Nat) → m ≤ L → (α : Nat → Bool) → take' m (pre L α) = pre m α
  | 0, _, _, _ => rfl
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | m + 1, L + 1, h, α => congrArg (List.cons (α 0)) (take_pre m L (Nat.le_of_succ_le_succ h) _)

include K in
/-- every continuous map comes from a finite stage: f = h ∘ pre N -/
theorem factor (f : (Nat → Bool) → X) (hf : Cont f) :
    ∃ N, ∃ h : List Bool → X, ∀ α, f α = h (pre N α) :=
  match uniform K f hf with
  | ⟨N, hN⟩ => ⟨N, fun l => f (nth l), fun α => hN α _ (nth_pre N α)⟩

/-- conversely, every finite-stage composite is continuous -/
theorem stage_cont (N : Nat) (h : List Bool → X) : Cont (fun α => h (pre N α)) :=
  fun α => ⟨N, fun β hab => congrArg h (pre_congr N β α (agree_symm hab))⟩

/-- two finite-stage maps with the same composite agree on 2^(N+M) after the transition maps -/
theorem colim_eq (N M : Nat) (h h' : List Bool → X) (e : ∀ α, h (pre N α) = h' (pre M α))
    (l : List Bool) (hl : len l = N + M) : h (take' N l) = h' (take' M l) := by
  have hl' : pre (N + M) (nth l) = l := hl ▸ pre_nth l
  rw [← hl', take_pre N (N + M) (Nat.le_add_right N M), take_pre M (N + M) (Nat.le_add_left M N)]
  exact e (nth l)

/-- and conversely: agreement at a common stage gives the same composite -/
theorem colim_eq' (N M : Nat) (h h' : List Bool → X)
    (e : ∀ l : List Bool, len l = N + M → h (take' N l) = h' (take' M l)) (α : Nat → Bool) :
    h (pre N α) = h' (pre M α) := by
  have l1 := len_pre (N + M) α
  have := e (pre (N + M) α) l1
  rw [take_pre N (N + M) (Nat.le_add_right N M), take_pre M (N + M) (Nat.le_add_left M N)] at this
  exact this

/-! ## closed subsets of 2^ℕ (light profinite sets): retraction and continuity -/

section Closed

/-- reversed prefixes: rpre (n+1) α = α n :: rpre n α -/
def rpre : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, α => α n :: rpre n α

variable (Tr : List Bool → Prop) (tr0 : Tr []) (prune : ∀ l, Tr l → Tr (true :: l) ∨ Tr (false :: l))

/-- the closed set of branches of a pruned tree -/
def InC (α : Nat → Bool) : Prop := ∀ n, Tr (rpre n α)

/-- the retraction: follow α while staying in the tree, else take the other bit -/
def pr (α : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => cond (dec K (Tr (α n :: pr α n))) (α n :: pr α n) ((!α n) :: pr α n)

def r (α : Nat → Bool) (n : Nat) : Bool := cond (dec K (Tr (α n :: pr K Tr α n))) (α n) (!α n)

theorem pr_succ (α : Nat → Bool) (n : Nat) : pr K Tr α (n + 1) = r K Tr α n :: pr K Tr α n := by
  show cond (dec K (Tr (α n :: pr K Tr α n))) (α n :: pr K Tr α n) ((!α n) :: pr K Tr α n) =
    cond (dec K (Tr (α n :: pr K Tr α n))) (α n) (!α n) :: pr K Tr α n
  cases dec K (Tr (α n :: pr K Tr α n)) <;> rfl

include tr0 prune in
theorem pr_tree (α : Nat → Bool) : (n : Nat) → Tr (pr K Tr α n)
  | 0 => tr0
  | n + 1 => by
    rw [pr_succ]
    show Tr (cond (dec K (Tr (α n :: pr K Tr α n))) (α n) (!α n) :: pr K Tr α n)
    have ih := pr_tree α n
    cases hd : dec K (Tr (α n :: pr K Tr α n)) with
    | true => exact (dec_spec K _).1 hd
    | false =>
      have hn : ¬ Tr (α n :: pr K Tr α n) := fun h => Bool.noConfusion (hd.symm.trans ((dec_spec K _).2 h))
      show Tr ((!α n) :: pr K Tr α n)
      cases ha : α n with
      | true => rw [ha] at hn; exact (prune _ ih).elim (fun h => (hn h).elim) id
      | false => rw [ha] at hn; exact (prune _ ih).elim id (fun h => (hn h).elim)

theorem rpre_r (α : Nat → Bool) : (n : Nat) → rpre n (r K Tr α) = pr K Tr α n
  | 0 => rfl
  | n + 1 => by
    rw [pr_succ]
    exact congrArg (List.cons (r K Tr α n)) (rpre_r α n)

include tr0 prune in
/-- the retraction lands in the closed set -/
theorem r_in (α : Nat → Bool) : InC Tr (r K Tr α) := fun n => by
  rw [rpre_r]
  exact pr_tree K Tr tr0 prune α n

theorem pr_on (α : Nat → Bool) (h : InC Tr α) : (n : Nat) → pr K Tr α n = rpre n α
  | 0 => rfl
  | n + 1 => by
    rw [pr_succ]
    show r K Tr α n :: pr K Tr α n = α n :: rpre n α
    have ih := pr_on α h n
    have ht : dec K (Tr (α n :: pr K Tr α n)) = true := (dec_spec K _).2 (by rw [ih]; exact h (n + 1))
    show cond (dec K (Tr (α n :: pr K Tr α n))) (α n) (!α n) :: pr K Tr α n = α n :: rpre n α
    rw [ht, ih]
    rfl

/-- the retraction is the identity on the closed set (pointwise) -/
theorem r_on (α : Nat → Bool) (h : InC Tr α) (n : Nat) : r K Tr α n = α n := by
  show cond (dec K (Tr (α n :: pr K Tr α n))) (α n) (!α n) = α n
  have ht : dec K (Tr (α n :: pr K Tr α n)) = true := (dec_spec K _).2 (by rw [pr_on K Tr α h n]; exact h (n + 1))
  rw [ht]
  rfl

theorem pr_agree (α β : Nat → Bool) (n : Nat) (h : Agree α β n) : (k : Nat) → k ≤ n → pr K Tr α k = pr K Tr β k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := pr_agree α β n h k (Nat.le_of_succ_le hk)
    show cond (dec K (Tr (α k :: pr K Tr α k))) (α k :: pr K Tr α k) ((!α k) :: pr K Tr α k) =
      cond (dec K (Tr (β k :: pr K Tr β k))) (β k :: pr K Tr β k) ((!β k) :: pr K Tr β k)
    rw [ih, h k hk]

/-- the retraction is non-expanding: it preserves agreement on the first n bits -/
theorem r_agree (α β : Nat → Bool) (n : Nat) (h : Agree α β n) : Agree (r K Tr α) (r K Tr β) n := fun k hk => by
  show cond (dec K (Tr (α k :: pr K Tr α k))) (α k) (!α k) = cond (dec K (Tr (β k :: pr K Tr β k))) (β k) (!β k)
  rw [pr_agree K Tr α β n h k (Nat.le_of_lt hk), h k hk]

/-- continuity on the closed set -/
def ContC (f : {α // InC Tr α} → X) : Prop :=
  ∀ a : {α // InC Tr α}, ∃ n, ∀ b : {α // InC Tr α}, Agree a.val b.val n → f b = f a

include K tr0 prune in
/-- every continuous map on a closed subset of 2^ℕ factors through a finite stage 2^N -/
theorem factorC (f : {α // InC Tr α} → X) (hf : ContC Tr f) :
    ∃ N, ∃ h : List Bool → X, ∀ a : {α // InC Tr α}, f a = h (pre N a.val) := by
  let g : (Nat → Bool) → X := fun α => f ⟨r K Tr α, r_in K Tr tr0 prune α⟩
  have hg : Cont g := fun α => match hf ⟨r K Tr α, r_in K Tr tr0 prune α⟩ with
    | ⟨n, hn⟩ => ⟨n, fun β hab => hn ⟨r K Tr β, r_in K Tr tr0 prune β⟩ (r_agree K Tr α β n hab)⟩
  match factor K g hg with
  | ⟨N, h, hh⟩ => exact ⟨N, h, fun a => by
      rw [← hh a.val]
      match hf a with
      | ⟨n, hn⟩ => exact (hn ⟨r K Tr a.val, r_in K Tr tr0 prune a.val⟩
          (fun i _ => (r_on K Tr a.val a.property i).symm)).symm⟩

end Closed

end CC

end Found

#print axioms Found.CC.uniform
#print axioms Found.CC.nth_pre
#print axioms Found.CC.pre_congr
#print axioms Found.CC.pre_nth
#print axioms Found.CC.take_pre
#print axioms Found.CC.factor
#print axioms Found.CC.stage_cont
#print axioms Found.CC.colim_eq
#print axioms Found.CC.colim_eq'
#print axioms Found.CC.pr_tree
#print axioms Found.CC.r_in
#print axioms Found.CC.r_on
#print axioms Found.CC.r_agree
#print axioms Found.CC.factorC
#print axioms Found.CC.agree_symm
#print axioms Found.CC.agree_trans
#print axioms Found.CC.agree_le
#print axioms Found.CC.len_pre
#print axioms Found.CC.pr_succ
#print axioms Found.CC.rpre_r
#print axioms Found.CC.pr_on
#print axioms Found.CC.pr_agree
