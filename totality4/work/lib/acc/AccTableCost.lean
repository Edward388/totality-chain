/-
  lib/acc/AccTableCost.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, C2b): counted versions of the
  table phase of satDec (insertion, Yates' zeta pass, final search) on the trees of AccZetaTree. Each returns
  (value, count) and the value is the plain function; counts are tree-node visits, leaf additions and leaf reads.
    incC, inc_spec          incAt with its node visits; on a full tree of depth k the count is k + 1
    zeroC', zero_spec       zeroT k with its 2^k leaf writes (count proved = nl (zeroT k))
    insC, ins_spec          insL with count 2^k + |L|·(k + 1) on depth k
    addC, add_spec          addT with nl u leaf additions
    zetaC, zeta_spec        zeta with exactly zc t additions on full trees;  2·zc = k·2^k on full trees (zc_full)
    anyC, any_spec          anyF with nl t leaf reads (= 2^k on full trees)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwParam

namespace LibAccTableCost
open LibAccZetaTree LibAccSatTable

/-- incAt with node visits. -/
def incC : BT → List Bool → BT × Nat
  | .leaf v, _ => (.leaf (v + 1), 1)
  | .node a b, [] => ((.node (incC a []).1 b), (incC a []).2 + 1)
  | .node a b, false :: q => ((.node (incC a q).1 b), (incC a q).2 + 1)
  | .node a b, true :: q => ((.node a (incC b q).1), (incC b q).2 + 1)

theorem inc_val : ∀ (t : BT) (q : List Bool), (incC t q).1 = incAt t q
  | .leaf _, _ => rfl
  | .node a b, [] => by
    show BT.node (incC a []).1 b = BT.node (incAt a []) b
    rw [inc_val a []]
  | .node a b, false :: q => by
    show BT.node (incC a q).1 b = BT.node (incAt a q) b
    rw [inc_val a q]
  | .node a b, true :: q => by
    show BT.node a (incC b q).1 = BT.node a (incAt b q)
    rw [inc_val b q]

theorem inc_cnt : ∀ (k : Nat) (t : BT), Full k t → ∀ q : List Bool, (incC t q).2 = k + 1
  | 0, .leaf _, _, _ => rfl
  | 0, .node _ _, h, _ => nomatch h
  | _ + 1, .leaf _, h, _ => nomatch h
  | k + 1, .node a _, h, [] => congrArg (· + 1) (inc_cnt k a h.1 [])
  | k + 1, .node a _, h, false :: q => congrArg (· + 1) (inc_cnt k a h.1 q)
  | k + 1, .node _ b, h, true :: q => congrArg (· + 1) (inc_cnt k b h.2 q)

theorem inc_spec (k : Nat) (t : BT) (h : Full k t) (q : List Bool) : incC t q = (incAt t q, k + 1) := by
  rw [← inc_val t q, ← inc_cnt k t h q]

/-- zeroT with its leaf writes. -/
def zeroC' : Nat → BT × Nat
  | 0 => (.leaf 0, 1)
  | k + 1 => (.node (zeroC' k).1 (zeroC' k).1, (zeroC' k).2 + (zeroC' k).2)

theorem zero_spec : ∀ k, zeroC' k = (zeroT k, 2 ^ k)
  | 0 => rfl
  | k + 1 => by
    show (BT.node (zeroC' k).1 (zeroC' k).1, (zeroC' k).2 + (zeroC' k).2) = (BT.node (zeroT k) (zeroT k), 2 ^ k * 2)
    rw [zero_spec k]
    show (_, 2 ^ k + 2 ^ k) = (_, 2 ^ k * 2)
    rw [show 2 ^ k + 2 ^ k = 2 ^ k * 2 by generalize 2 ^ k = A; lib_nat]

/-- insL with its count. -/
def insC (k : Nat) : List (List Nat) → BT × Nat
  | [] => zeroC' k
  | ms :: L => ((incC (insC k L).1 (maskOf ms k)).1, (insC k L).2 + (incC (insC k L).1 (maskOf ms k)).2)

theorem ins_spec (k : Nat) : ∀ L : List (List Nat), insC k L = (insL L k, 2 ^ k + L.length * (k + 1))
  | [] => by
    show zeroC' k = (zeroT k, 2 ^ k + 0 * (k + 1))
    rw [zero_spec, Nat.zero_mul]
    rfl
  | ms :: L => by
    show ((incC (insC k L).1 (maskOf ms k)).1, (insC k L).2 + (incC (insC k L).1 (maskOf ms k)).2) =
      (incAt (insL L k) (maskOf ms k), 2 ^ k + (L.length + 1) * (k + 1))
    rw [ins_spec k L, inc_spec k (insL L k) (full_insL k L) (maskOf ms k)]
    show (_, 2 ^ k + L.length * (k + 1) + (k + 1)) = (_, 2 ^ k + (L.length + 1) * (k + 1))
    rw [show 2 ^ k + L.length * (k + 1) + (k + 1) = 2 ^ k + (L.length + 1) * (k + 1) by
      generalize 2 ^ k = A; generalize L.length = l; lib_nat]

/-- addT with its leaf additions. -/
def addC : BT → BT → BT × Nat
  | .leaf a, t => (.leaf (a + get t []), 1)
  | .node a b, t => (.node (addC a (lft t)).1 (addC b (rgt t)).1, (addC a (lft t)).2 + (addC b (rgt t)).2)

theorem add_spec : ∀ (u t : BT), addC u t = (addT u t, nl u)
  | .leaf _, _ => rfl
  | .node a b, t => by
    show (BT.node (addC a (lft t)).1 (addC b (rgt t)).1, (addC a (lft t)).2 + (addC b (rgt t)).2) =
      (BT.node (addT a (lft t)) (addT b (rgt t)), nl a + nl b)
    rw [add_spec a (lft t), add_spec b (rgt t)]

theorem nl_zeta (k : Nat) (t : BT) (h : Full k t) : nl (zeta t) = nl t := by
  rw [nl_full k (zeta t) (full_zeta k t h), nl_full k t h]

/-- zeta with its additions. -/
def zetaC : BT → BT × Nat
  | .leaf v => (.leaf v, 0)
  | .node a b => (.node (zetaC a).1 (addC (zetaC a).1 (zetaC b).1).1,
      (zetaC a).2 + (zetaC b).2 + (addC (zetaC a).1 (zetaC b).1).2)

theorem zeta_spec : ∀ (k : Nat) (t : BT), Full k t → zetaC t = (zeta t, zc t)
  | _, .leaf _, _ => rfl
  | 0, .node _ _, h => nomatch h
  | k + 1, .node a b, h => by
    show (BT.node (zetaC a).1 (addC (zetaC a).1 (zetaC b).1).1,
        (zetaC a).2 + (zetaC b).2 + (addC (zetaC a).1 (zetaC b).1).2) =
      (BT.node (zeta a) (addT (zeta a) (zeta b)), zc a + zc b + nl a)
    rw [zeta_spec k a h.1, zeta_spec k b h.2, add_spec]
    show (_, zc a + zc b + nl (zeta a)) = _
    rw [nl_zeta k a h.1]

/-- anyF with its leaf reads. -/
def anyC (F : Nat → Bool) : BT → Bool × Nat
  | .leaf v => (F v, 1)
  | .node a b => ((anyC F a).1 || (anyC F b).1, (anyC F a).2 + (anyC F b).2)

theorem any_spec (F : Nat → Bool) : ∀ t : BT, anyC F t = (anyF F t, nl t)
  | .leaf _ => rfl
  | .node a b => by
    show ((anyC F a).1 || (anyC F b).1, (anyC F a).2 + (anyC F b).2) = (anyF F a || anyF F b, nl a + nl b)
    rw [any_spec F a, any_spec F b]

end LibAccTableCost

#print axioms LibAccTableCost.inc_val
#print axioms LibAccTableCost.inc_cnt
#print axioms LibAccTableCost.inc_spec
#print axioms LibAccTableCost.zero_spec
#print axioms LibAccTableCost.ins_spec
#print axioms LibAccTableCost.add_spec
#print axioms LibAccTableCost.nl_zeta
#print axioms LibAccTableCost.zeta_spec
#print axioms LibAccTableCost.any_spec
