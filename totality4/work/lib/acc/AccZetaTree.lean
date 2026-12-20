/-
  lib/acc/AccZetaTree.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, connection C2): evaluating a SYM gate over
  AND gates at all 2^k points at once (Yates' algorithm, the zeta transform on the subset lattice). A full binary tree
  of depth k holds one number per point (the root splits on variable i, left = false). The terms of L are inserted at
  their masks (insL, k steps per term), the zeta pass zeta adds the left half into the right half on every level
  (zc t additions, 2 · zc t = k · 2^k for a full tree, zc_full), and afterwards the leaf of every point x holds the
  number of true ANDs of L at x (eval_all):
      get (zeta (insL L k)) (varsFrom x 0 k) = cntA x L     when every variable of L is < k.
  This is the tree form of the bit-mask table of lib/acc/AccZeta, AccZetaT and AccPolyZeta, stated directly for the
  AND list and reading cntA x L of lib/acc/AccSymModel.acc_sym_model.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymModel

namespace LibAccZetaTree
open LibAccLayerC LibAccPolAnd LibAccPrimeList

/-- a binary tree of numbers. -/
inductive BT where
  | leaf : Nat → BT
  | node : BT → BT → BT

/-- full of depth k. -/
def Full : Nat → BT → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | k + 1, .node a b => Full k a ∧ Full k b

/-- the leaf at a path (missing coordinates read as false). -/
def get : BT → List Bool → Nat
  | .leaf v, _ => v
  | .node a _, [] => get a []
  | .node a _, false :: p => get a p
  | .node _ b, true :: p => get b p

/-- the sum over the paths below p. -/
def sub : BT → List Bool → Nat
  | .leaf v, _ => v
  | .node a _, [] => sub a []
  | .node a _, false :: p => sub a p
  | .node a b, true :: p => sub a p + sub b p

def lft : BT → BT
  | .leaf v => .leaf v
  | .node a _ => a

def rgt : BT → BT
  | .leaf v => .leaf v
  | .node _ b => b

/-- pointwise sum. -/
def addT : BT → BT → BT
  | .leaf a, t => .leaf (a + get t [])
  | .node a b, t => .node (addT a (lft t)) (addT b (rgt t))

/-- Yates' pass. -/
def zeta : BT → BT
  | .leaf v => .leaf v
  | .node a b => .node (zeta a) (addT (zeta a) (zeta b))

/-- number of leaves. -/
def nl : BT → Nat
  | .leaf _ => 1
  | .node a b => nl a + nl b

/-- additions done by zeta. -/
def zc : BT → Nat
  | .leaf _ => 0
  | .node a b => zc a + zc b + nl a

def zeroT : Nat → BT
  | 0 => .leaf 0
  | k + 1 => .node (zeroT k) (zeroT k)

/-- add one at the leaf of the path. -/
def incAt : BT → List Bool → BT
  | .leaf v, _ => .leaf (v + 1)
  | .node a b, [] => .node (incAt a []) b
  | .node a b, false :: q => .node (incAt a q) b
  | .node a b, true :: q => .node a (incAt b q)

/-- the mask of a term on variables 0 … k−1. -/
def maskOf (ms : List Nat) (k : Nat) : List Bool := varsFrom (fun j => memB j ms) 0 k

/-- insert every term at its mask. -/
def insL : List (List Nat) → Nat → BT
  | [], k => zeroT k
  | ms :: L, k => incAt (insL L k) (maskOf ms k)

/-- q ≤ p coordinatewise. -/
def leB : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => true
  | a :: q, b :: p => (!a || b) && leB q p

theorem full_add : ∀ k (u w : BT), Full k u → Full k w → Full k (addT u w)
  | 0, .leaf _, .leaf _, _, _ => trivial
  | 0, .leaf _, .node _ _, _, h => nomatch h
  | 0, .node _ _, _, h, _ => nomatch h
  | _ + 1, .leaf _, _, h, _ => nomatch h
  | _ + 1, .node _ _, .leaf _, _, h => nomatch h
  | k + 1, .node a b, .node c d, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨full_add k a c h1 h3, full_add k b d h2 h4⟩

theorem get_add : ∀ k (u w : BT), Full k u → Full k w → ∀ p, get (addT u w) p = get u p + get w p
  | 0, .leaf _, .leaf _, _, _, _ => rfl
  | 0, .leaf _, .node _ _, _, h, _ => nomatch h
  | 0, .node _ _, _, h, _, _ => nomatch h
  | _ + 1, .leaf _, _, h, _, _ => nomatch h
  | _ + 1, .node _ _, .leaf _, _, h, _ => nomatch h
  | k + 1, .node a _, .node c _, ⟨h1, _⟩, ⟨h3, _⟩, [] => get_add k a c h1 h3 []
  | k + 1, .node a _, .node c _, ⟨h1, _⟩, ⟨h3, _⟩, false :: p => get_add k a c h1 h3 p
  | k + 1, .node _ b, .node _ d, ⟨_, h2⟩, ⟨_, h4⟩, true :: p => get_add k b d h2 h4 p

theorem full_zeta : ∀ k (t : BT), Full k t → Full k (zeta t)
  | 0, .leaf _, _ => trivial
  | 0, .node _ _, h => nomatch h
  | _ + 1, .leaf _, h => nomatch h
  | k + 1, .node a b, ⟨h1, h2⟩ =>
    ⟨full_zeta k a h1, full_add k _ _ (full_zeta k a h1) (full_zeta k b h2)⟩

/-- **After the pass every leaf holds the sum below it.** -/
theorem zeta_get : ∀ k (t : BT), Full k t → ∀ p, get (zeta t) p = sub t p
  | 0, .leaf _, _, _ => rfl
  | 0, .node _ _, h, _ => nomatch h
  | _ + 1, .leaf _, h, _ => nomatch h
  | k + 1, .node a _, ⟨h1, _⟩, [] => zeta_get k a h1 []
  | k + 1, .node a _, ⟨h1, _⟩, false :: p => zeta_get k a h1 p
  | k + 1, .node a b, ⟨h1, h2⟩, true :: p => by
    show get (addT (zeta a) (zeta b)) p = sub a p + sub b p
    rw [get_add k _ _ (full_zeta k a h1) (full_zeta k b h2) p, zeta_get k a h1 p, zeta_get k b h2 p]

theorem nl_full : ∀ k (t : BT), Full k t → nl t = 2 ^ k
  | 0, .leaf _, _ => rfl
  | 0, .node _ _, h => nomatch h
  | _ + 1, .leaf _, h => nomatch h
  | k + 1, .node a b, ⟨h1, h2⟩ => by
    show nl a + nl b = 2 ^ k * 2
    rw [nl_full k a h1, nl_full k b h2]; generalize 2 ^ k = q; lib_nat

/-- **The number of additions: 2 · zc t = k · 2^k.** -/
theorem zc_full : ∀ k (t : BT), Full k t → 2 * zc t = k * 2 ^ k
  | 0, .leaf _, _ => rfl
  | 0, .node _ _, h => nomatch h
  | _ + 1, .leaf _, h => nomatch h
  | k + 1, .node a b, ⟨h1, h2⟩ => by
    show 2 * (zc a + zc b + nl a) = (k + 1) * (2 ^ k * 2)
    have e1 := zc_full k a h1
    have e2 := zc_full k b h2
    rw [nl_full k a h1]
    have : 2 * (zc a + zc b + 2 ^ k) = 2 * zc a + 2 * zc b + 2 * 2 ^ k := by lib_nat
    rw [this, e1, e2]; generalize 2 ^ k = q; lib_nat

theorem full_zero : ∀ k, Full k (zeroT k)
  | 0 => trivial
  | k + 1 => ⟨full_zero k, full_zero k⟩

theorem sub_zero : ∀ k p, sub (zeroT k) p = 0
  | 0, _ => rfl
  | k + 1, [] => sub_zero k []
  | k + 1, false :: p => sub_zero k p
  | k + 1, true :: p => by
    show sub (zeroT k) p + sub (zeroT k) p = 0
    rw [sub_zero k p]

theorem full_inc : ∀ k (t : BT), Full k t → ∀ q, Full k (incAt t q)
  | 0, .leaf _, _, _ => trivial
  | 0, .node _ _, h, _ => nomatch h
  | _ + 1, .leaf _, h, _ => nomatch h
  | k + 1, .node a _, ⟨h1, h2⟩, [] => ⟨full_inc k a h1 [], h2⟩
  | k + 1, .node a _, ⟨h1, h2⟩, false :: q => ⟨full_inc k a h1 q, h2⟩
  | k + 1, .node _ b, ⟨h1, h2⟩, true :: q => ⟨h1, full_inc k b h2 q⟩

def bv (b : Bool) : Nat := match b with | true => 1 | false => 0

theorem sub_inc : ∀ k (t : BT), Full k t → ∀ (m x : Nat → Bool) (i : Nat),
    sub (incAt t (varsFrom m i k)) (varsFrom x i k) = sub t (varsFrom x i k) + bv (leB (varsFrom m i k) (varsFrom x i k))
  | 0, .leaf _, _, _, _, _ => rfl
  | 0, .node _ _, h, _, _, _ => nomatch h
  | _ + 1, .leaf _, h, _, _, _ => nomatch h
  | k + 1, .node a b, ⟨h1, h2⟩, m, x, i => by
    show sub (incAt (.node a b) (m i :: varsFrom m (i + 1) k)) (x i :: varsFrom x (i + 1) k) =
      sub (.node a b) (x i :: varsFrom x (i + 1) k) + bv ((!m i || x i) && leB (varsFrom m (i + 1) k) (varsFrom x (i + 1) k))
    have ha := sub_inc k a h1 m x (i + 1)
    have hb := sub_inc k b h2 m x (i + 1)
    cases hm : m i <;> cases hx : x i
    · show sub (incAt a (varsFrom m (i + 1) k)) (varsFrom x (i + 1) k) = sub a (varsFrom x (i + 1) k) + _
      rw [ha]; rfl
    · show sub (incAt a (varsFrom m (i + 1) k)) (varsFrom x (i + 1) k) + sub b (varsFrom x (i + 1) k) =
        sub a (varsFrom x (i + 1) k) + sub b (varsFrom x (i + 1) k) + _
      rw [ha]; generalize sub a (varsFrom x (i + 1) k) = u; generalize sub b (varsFrom x (i + 1) k) = w
      show u + bv (leB (varsFrom m (i + 1) k) (varsFrom x (i + 1) k)) + w = u + w + bv (leB (varsFrom m (i + 1) k) (varsFrom x (i + 1) k))
      generalize bv (leB (varsFrom m (i + 1) k) (varsFrom x (i + 1) k)) = c; lib_nat
    · show sub a (varsFrom x (i + 1) k) = sub a (varsFrom x (i + 1) k) + 0
      rfl
    · show sub a (varsFrom x (i + 1) k) + sub (incAt b (varsFrom m (i + 1) k)) (varsFrom x (i + 1) k) =
        sub a (varsFrom x (i + 1) k) + sub b (varsFrom x (i + 1) k) + _
      rw [hb]; generalize sub a (varsFrom x (i + 1) k) = u; generalize sub b (varsFrom x (i + 1) k) = w
      show u + (w + bv (leB (varsFrom m (i + 1) k) (varsFrom x (i + 1) k))) = u + w + bv (leB (varsFrom m (i + 1) k) (varsFrom x (i + 1) k))
      generalize bv (leB (varsFrom m (i + 1) k) (varsFrom x (i + 1) k)) = c; lib_nat

theorem allT_true (x : Nat → Bool) : ∀ ms : List Nat, (∀ j, memB j ms = true → x j = true) → allT x ms = true
  | [], _ => rfl
  | j :: ms, h => by
    show (x j && allT x ms) = true
    have h1 : x j = true := h j (by show (Nat.beq j j || memB j ms) = true; rw [LibAccMixedSeeds.beq_self]; rfl)
    rw [h1, allT_true x ms (fun i hi => h i (by show (Nat.beq i j || memB i ms) = true; rw [hi]; cases Nat.beq i j <;> rfl))]
    rfl

theorem allT_mem (x : Nat → Bool) : ∀ ms : List Nat, allT x ms = true → ∀ j, memB j ms = true → x j = true
  | [], _, _, h => nomatch h
  | i :: ms, h, j, hj => by
    have h' : (x i && allT x ms) = true := h
    have hj' : (Nat.beq j i || memB j ms) = true := hj
    cases hxi : x i with
    | false => rw [hxi] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hxi] at h'
      cases hb : Nat.beq j i with
      | true => have e := LibAccMixedSeeds.eq_of_beq j i hb; rw [e]; exact hxi
      | false => rw [hb] at hj'; exact allT_mem x ms h' j hj'

theorem leB_true (m x : Nat → Bool) : ∀ k i, (∀ j, i ≤ j → j < i + k → m j = true → x j = true) →
    leB (varsFrom m i k) (varsFrom x i k) = true
  | 0, _, _ => rfl
  | k + 1, i, h => by
    show ((!m i || x i) && leB (varsFrom m (i + 1) k) (varsFrom x (i + 1) k)) = true
    have hi : (!m i || x i) = true := by
      cases hm : m i with
      | false => rfl
      | true => rw [h i (Nat.le_refl i) (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.succ_le_succ (Nat.le_add_right i k))) hm]; rfl
    rw [hi, leB_true m x k (i + 1) (fun j h1 h2 h3 => h j (Nat.le_trans (Nat.le_succ i) h1)
      (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (by lib_nat))) h3)]
    rfl

theorem leB_mem (m x : Nat → Bool) : ∀ k i, leB (varsFrom m i k) (varsFrom x i k) = true →
    ∀ j, i ≤ j → j < i + k → m j = true → x j = true
  | 0, i, _, j, h1, h2, _ => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl i)
  | k + 1, i, h, j, h1, h2, h3 => by
    have h' : ((!m i || x i) && leB (varsFrom m (i + 1) k) (varsFrom x (i + 1) k)) = true := h
    have hl : (!m i || x i) = true := by
      cases hc : (!m i || x i) with
      | true => rfl
      | false => rw [hc] at h'; exact Bool.noConfusion h'
    have hr : leB (varsFrom m (i + 1) k) (varsFrom x (i + 1) k) = true := by
      rw [hl] at h'; exact h'
    match Nat.le.dest h1 with
    | ⟨0, e⟩ =>
      have e' : j = i := e.symm
      subst e'
      rw [h3] at hl; exact hl
    | ⟨c + 1, e⟩ =>
      exact leB_mem m x k (i + 1) hr j (Nat.le.intro ((by lib_nat : i + 1 + c = i + (c + 1)).trans e))
        (Nat.lt_of_lt_of_le h2 (Nat.le_of_eq (by lib_nat))) h3

/-- all variables of a term are < k. -/
def VarsLt (k : Nat) (ms : List Nat) : Prop := ∀ j, memB j ms = true → j < k

theorem bool_eq {a b : Bool} (h1 : a = true → b = true) (h2 : b = true → a = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (Bool.noConfusion (h2 rfl))
  · exact (Bool.noConfusion (h1 rfl))
  · rfl

theorem leB_allT (x : Nat → Bool) (k : Nat) (ms : List Nat) (hv : VarsLt k ms) :
    leB (maskOf ms k) (varsFrom x 0 k) = allT x ms :=
  bool_eq
    (fun h => allT_true x ms (fun j hj => leB_mem _ x k 0 h j (Nat.zero_le j)
      (Nat.lt_of_lt_of_le (hv j hj) (Nat.le_of_eq (Nat.zero_add k).symm)) hj))
    (fun h => leB_true _ x k 0 (fun j _ _ h3 => allT_mem x ms h j h3))

/-- all terms have variables < k. -/
def AllVarsLt (k : Nat) : List (List Nat) → Prop
  | [] => True
  | ms :: L => VarsLt k ms ∧ AllVarsLt k L

theorem full_insL (k : Nat) : ∀ L, Full k (insL L k)
  | [] => full_zero k
  | _ :: L => full_inc k _ (full_insL k L) _

theorem sub_insL (k : Nat) (x : Nat → Bool) : ∀ L, AllVarsLt k L → sub (insL L k) (varsFrom x 0 k) = cntA x L
  | [], _ => sub_zero k _
  | ms :: L, ⟨h1, h2⟩ => by
    show sub (incAt (insL L k) (varsFrom (fun j => memB j ms) 0 k)) (varsFrom x 0 k) =
      (match allT x ms with | true => 1 | false => 0) + cntA x L
    rw [sub_inc k _ (full_insL k L), sub_insL k x L h2]
    have e := leB_allT x k ms h1
    unfold maskOf at e
    rw [e]
    generalize cntA x L = c
    cases allT x ms
    · show c + 0 = 0 + c; lib_nat
    · show c + 1 = 1 + c; lib_nat

/-- **All points at once: after inserting the terms and one zeta pass, the leaf of x holds cntA x L.** -/
theorem eval_all (k : Nat) (L : List (List Nat)) (hL : AllVarsLt k L) (x : Nat → Bool) :
    get (zeta (insL L k)) (varsFrom x 0 k) = cntA x L :=
  (zeta_get k _ (full_insL k L) _).trans (sub_insL k x L hL)

/-- the cost of the whole evaluation: inserting (k + 1 steps per term) and the pass. -/
theorem eval_cost (k : Nat) (L : List (List Nat)) :
    2 * zc (zeta (insL L k)) = k * 2 ^ k ∧ 2 * zc (insL L k) = k * 2 ^ k :=
  ⟨zc_full k _ (full_zeta k _ (full_insL k L)), zc_full k _ (full_insL k L)⟩

end LibAccZetaTree

#print axioms LibAccZetaTree.full_add
#print axioms LibAccZetaTree.get_add
#print axioms LibAccZetaTree.full_zeta
#print axioms LibAccZetaTree.zeta_get
#print axioms LibAccZetaTree.nl_full
#print axioms LibAccZetaTree.zc_full
#print axioms LibAccZetaTree.full_zero
#print axioms LibAccZetaTree.sub_zero
#print axioms LibAccZetaTree.full_inc
#print axioms LibAccZetaTree.sub_inc
#print axioms LibAccZetaTree.allT_true
#print axioms LibAccZetaTree.allT_mem
#print axioms LibAccZetaTree.leB_true
#print axioms LibAccZetaTree.leB_mem
#print axioms LibAccZetaTree.bool_eq
#print axioms LibAccZetaTree.leB_allT
#print axioms LibAccZetaTree.full_insL
#print axioms LibAccZetaTree.sub_insL
#print axioms LibAccZetaTree.eval_all
#print axioms LibAccZetaTree.eval_cost
