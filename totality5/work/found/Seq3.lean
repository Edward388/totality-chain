/-
  T179, sequentialization, part 3. found/Seq3 — the parsing state: a list
  of blocks, each realized by a derivation from N's links (vertex list,
  door list), pairwise disjoint, closed under premises and axiom links,
  doors = vertices whose link below is outside, each block with one edge
  fewer than vertices (weights). Unprocessed vertices are the compound
  vertices outside all blocks. Counting: for a correct net,
  #(unprocessed ⊗) + 1 = #blocks.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Seq2

namespace Found

namespace SQ

open PN

variable (N : Net)

structure Blk (N : Net) where
  vs : List Nat
  ds : List Nat

def inAny (v : Nat) : List (Blk N) → Bool
  | [] => false
  | B :: Bs => inl v B.vs || inAny v Bs

def Disj : List (Blk N) → Prop
  | [] => True
  | B :: Bs => (∀ x, x ∈ B.vs → inAny N x Bs = false) ∧ Disj Bs

def Door (B : List Nat) (x : Nat) : Prop := x ∈ B ∧ ∀ u, Child N x u → ¬ u ∈ B

structure BInv (B : Blk N) : Prop where
  rz : Nonempty (Rz N B.vs B.ds)
  nd : Nd B.vs
  dnd : Nd B.ds
  lt : AllLt N.n B.vs
  clc : ∀ v, v ∈ B.vs → (N.kd v = .ten ∨ N.kd v = .par) → N.lc v ∈ B.vs ∧ N.rc v ∈ B.vs
  cax : ∀ v, v ∈ B.vs → N.kd v = .atm → N.ax v ∈ B.vs
  door : ∀ x, x ∈ B.ds ↔ Door N B.vs x
  cnt : sumL (w N) B.vs + 1 = sumL (fun _ => 1) B.vs

structure Inv (Bs : List (Blk N)) : Prop where
  blk : ∀ B, B ∈ Bs → BInv N B
  disj : Disj N Bs
  atoms : ∀ v, v < N.n → N.kd v = .atm → inAny N v Bs = true

def isTen (v : Nat) : Bool :=
  match N.kd v with
  | .ten => true
  | .atm => false
  | .par => false

def sumB (f : Blk N → Nat) : List (Blk N) → Nat
  | [] => 0
  | B :: Bs => f B + sumB f Bs

/-! ## the counting identity -/

theorem cond_or (a b : Bool) (k : Nat) (h : a = true → b = false) : cond (a || b) k 0 = cond a k 0 + cond b k 0 := by
  match a, b with
  | true, true => exact absurd (h rfl) (fun e => Bool.noConfusion e)
  | true, false => rfl
  | false, true => exact (Nat.zero_add k).symm
  | false, false => rfl

theorem sum_blocks (f : Nat → Nat) : (Bs : List (Blk N)) → (∀ B, B ∈ Bs → Nd B.vs ∧ AllLt N.n B.vs) → Disj N Bs →
    sumR (fun v => cond (inAny N v Bs) (f v) 0) N.n = sumB N (fun B => sumL f B.vs) Bs
  | [], _, _ => sumR_zero N.n
  | B :: Bs, h, hd => by
    have e : ∀ v, v < N.n → cond (inAny N v (B :: Bs)) (f v) 0 = cond (inl v B.vs) (f v) 0 + cond (inAny N v Bs) (f v) 0 :=
      fun v _ => cond_or _ _ _ (fun hv => hd.1 v (mem_of_inl hv))
    rw [sumR_congr N.n e, sumR_add, sumR_mem f N.n B.vs (h B (.head _)).1 (h B (.head _)).2,
      sum_blocks f Bs (fun C m => h C (.tail _ m)) hd.2]
    rfl

theorem sumR_split (p : Nat → Bool) (f : Nat → Nat) (n : Nat) :
    sumR f n = sumR (fun v => cond (p v) (f v) 0) n + sumR (fun v => cond (!p v) (f v) 0) n := by
  rw [← sumR_add]
  exact sumR_congr n (fun v _ => by
    match p v with
    | true => exact (Nat.add_zero _).symm
    | false => exact (Nat.zero_add _).symm)

theorem ar1 (a b c : Nat) : a + b + (c + 1) = a + 1 + (b + c) := by
  rw [Nat.add_assoc a 1 (b + c), Nat.add_comm 1 (b + c), Nat.add_assoc a b (c + 1), ← Nat.add_assoc b c 1]

theorem addLC : (a : Nat) → {b c : Nat} → a + b = a + c → b = c
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, _, _, h => addLC a (Nat.succ.inj (by rw [← Nat.succ_add, ← Nat.succ_add]; exact h))

theorem ar2 (Wb U T n Lb k : Nat) (h1 : Wb + (U + T) + 1 = n) (h2 : n = Lb + U) (h3 : Wb + k = Lb) : T + 1 = k := by
  rw [h2, ← h3] at h1
  have e : Wb + (U + (T + 1)) = Wb + (U + k) := by
    rw [← Nat.add_assoc U T 1, ← Nat.add_assoc Wb (U + T) 1, h1, Nat.add_assoc Wb k U, Nat.add_comm k U]
  exact addLC U (addLC Wb e)

theorem sumB_cnt : (Bs : List (Blk N)) → (∀ B, B ∈ Bs → BInv N B) →
    sumB N (fun B => sumL (w N) B.vs) Bs + Bs.length = sumB N (fun B => sumL (fun _ => 1) B.vs) Bs
  | [], _ => rfl
  | B :: Bs, h => by
    show sumL (w N) B.vs + sumB N _ Bs + (Bs.length + 1) = sumL (fun _ => 1) B.vs + sumB N _ Bs
    rw [← (h B (.head _)).cnt, ← sumB_cnt Bs (fun C m => h C (.tail _ m))]
    exact ar1 _ _ _

/-- the counting identity -/
theorem count_ten (hc : Correct N) {Bs : List (Blk N)} (hi : Inv N Bs) :
    sumR (fun v => cond (!inAny N v Bs) (cond (isTen N v) 1 0) 0) N.n + 1 = Bs.length := by
  have hb : ∀ B, B ∈ Bs → Nd B.vs ∧ AllLt N.n B.vs := fun B m => ⟨(hi.blk B m).nd, (hi.blk B m).lt⟩
  -- weights outside the blocks
  have hU : sumR (fun v => cond (!inAny N v Bs) (w N v) 0) N.n =
      sumR (fun v => cond (!inAny N v Bs) 1 0) N.n + sumR (fun v => cond (!inAny N v Bs) (cond (isTen N v) 1 0) 0) N.n := by
    rw [← sumR_add]
    exact sumR_congr N.n (fun v hv => by
      match hp : inAny N v Bs with
      | true => rfl
      | false =>
        show w N v = 1 + cond (isTen N v) 1 0
        unfold w isTen
        match hk : N.kd v with
        | .atm => exact absurd (hi.atoms v hv hk) (by rw [hp]; exact fun e => Bool.noConfusion e)
        | .ten => rfl
        | .par => rfl)
  have h1 := sumR_split (fun v => inAny N v Bs) (w N) N.n
  have h2 := sumR_split (fun v => inAny N v Bs) (fun _ => 1) N.n
  rw [sum_blocks N (w N) Bs hb hi.disj] at h1
  rw [sum_blocks N (fun _ => 1) Bs hb hi.disj] at h2
  have hn : sumR (fun _ => 1) N.n = N.n := by
    have : ∀ k, sumR (fun _ => 1) k = k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => show sumR (fun _ => 1) k + 1 = k + 1; rw [ih]
    exact this N.n
  have hcount := hc.count
  have hbc := sumB_cnt N Bs hi.blk
  rw [h1, hU] at hcount
  rw [hn] at h2
  exact ar2 _ _ _ _ _ _ hcount h2 hbc

end SQ

end Found

#print axioms Found.SQ.sum_blocks
#print axioms Found.SQ.count_ten
#print axioms Found.SQ.cond_or
#print axioms Found.SQ.sumR_split
#print axioms Found.SQ.ar1
#print axioms Found.SQ.addLC
#print axioms Found.SQ.ar2
#print axioms Found.SQ.sumB_cnt
