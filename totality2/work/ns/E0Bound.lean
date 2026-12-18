/-
  ns/E0Bound.lean — T37 goal G795cnB2-c (the initial enstrophy, uniformly in the truncation): for a datum given as a
  finite list L of (mode, vector) pairs (ns/GalerkinQ.fieldOf adds the vectors of equal modes), the enstrophy of the
  datum over the box of any size R is bounded by a constant that does not depend on R,
      sum_{k in box R} |k|^2 |fieldOf L k|^2  <=  2^{|L|} sum_{(k, v) in L} |k|^2 |v|^2.
  The square of a sum of |L| vectors is at most 2^{|L|} times the sum of the squares (|a + b|^2 <= 2|a|^2 + 2|b|^2,
  once per entry), and the sum over the box of a term supported at one mode is at most that term (the delta property
  ns/BoxDelta.box_hd, after swapping the two sums).
    vn_add2      |a + b|^2 <= 2 |a|^2 + 2 |b|^2
    pw, pw_nn    2^n
    tw, tw_nn    the entry (k', v) of L seen at the mode k: |v|^2 if k = k', else 0
    fold_bd      |fold of L from acc at k|^2 <= 2^{|L|} (|acc|^2 + sum_{e in L} tw k e)
    lsumG_nn, lsum_diff, lsum_smul, lsumG_smul, lsumG_swap, lsumG_diff      sums
    e0_term, e0_box, swap_delta, e0_bound    the statement
  Lean 4 core plus ns/CNEnergyQ, ns/BoxDelta, ns/GridCoer, hodge/PpLip. Proofs by hand.
-/
import ns.CNEnergyQ
import ns.BoxDelta
import ns.GridCoer
import hodge.PpLip

namespace E0Bound
open LibRat LibRing GalerkinQ FlatV TriZero BoxDelta

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_one : ratPos.nn ratR.one :=
  PpLip.nn_eq (show ratR.one = M ratR.one ratR.one by lib_ring) (ratPos.nn_sq _)

/-- **|a + b|^2 <= 2 |a|^2 + 2 |b|^2.** -/
theorem vn_add2 (a b : V) :
    ratPos.nn (A (A (M (A ratR.one ratR.one) (vnorm2 a)) (M (A ratR.one ratR.one) (vnorm2 b))) (N (vnorm2 (vadd a b)))) := by
  show ratPos.nn (A (A (M (A ratR.one ratR.one)
      (A (A (A (M a.x.re a.x.re) (M a.x.im a.x.im)) (A (M a.y.re a.y.re) (M a.y.im a.y.im))) (A (M a.z.re a.z.re) (M a.z.im a.z.im))))
    (M (A ratR.one ratR.one)
      (A (A (A (M b.x.re b.x.re) (M b.x.im b.x.im)) (A (M b.y.re b.y.re) (M b.y.im b.y.im))) (A (M b.z.re b.z.re) (M b.z.im b.z.im)))))
    (N (A (A (A (M (A a.x.re b.x.re) (A a.x.re b.x.re)) (M (A a.x.im b.x.im) (A a.x.im b.x.im))) (A (M (A a.y.re b.y.re) (A a.y.re b.y.re)) (M (A a.y.im b.y.im) (A a.y.im b.y.im)))) (A (M (A a.z.re b.z.re) (A a.z.re b.z.re)) (M (A a.z.im b.z.im) (A a.z.im b.z.im))))))
  exact PpLip.nn_eq (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
      (ratPos.nn_sq (A a.x.re (N b.x.re))) (ratPos.nn_sq (A a.x.im (N b.x.im))))
      (ratPos.nn_sq (A a.y.re (N b.y.re)))) (ratPos.nn_sq (A a.y.im (N b.y.im))))
      (ratPos.nn_sq (A a.z.re (N b.z.re)))) (ratPos.nn_sq (A a.z.im (N b.z.im))))

/-- 2^n. -/
def pw : Nat → Q
  | 0 => ratR.one
  | n + 1 => A (pw n) (pw n)

theorem pw_nn : ∀ n, ratPos.nn (pw n)
  | 0 => nn_one
  | n + 1 => ratPos.nn_add _ _ (pw_nn n) (pw_nn n)

/-- One fold step of fieldOf at the mode k. -/
def stp (k : K3) (s : V) (e : K3 × V) : V := if e.1 = k then vadd s e.2 else s

/-- The entry e of L seen at the mode k. -/
def tw (k : K3) (e : K3 × V) : Q := dl k e.1 (vnorm2 e.2)

theorem tw_nn (k : K3) (e : K3 × V) : ratPos.nn (tw k e) :=
  if hk : k = e.1 then by
    show ratPos.nn (dl k e.1 (vnorm2 e.2))
    rw [show dl k e.1 (vnorm2 e.2) = vnorm2 e.2 from FlatU.ite_t _ _ hk]
    exact CNEnergyQ.vn_nn _
  else by
    show ratPos.nn (dl k e.1 (vnorm2 e.2))
    rw [show dl k e.1 (vnorm2 e.2) = ratR.zero from FlatU.ite_f _ _ hk]
    exact ratPos.nn_zero

theorem lsumG_nn {α : Type} (f : α → Q) (h : ∀ a, ratPos.nn (f a)) : ∀ l : List α, ratPos.nn (lsumG f l)
  | [] => ratPos.nn_zero
  | a :: l => ratPos.nn_add _ _ (h a) (lsumG_nn f h l)

/-- The step bound: |stp k acc e|^2 <= 2 |acc|^2 + 2 tw k e. -/
theorem step_bd (k : K3) (acc : V) (e : K3 × V) :
    ratPos.nn (A (A (M (A ratR.one ratR.one) (vnorm2 acc)) (M (A ratR.one ratR.one) (tw k e))) (N (vnorm2 (stp k acc e)))) :=
  if hk : e.1 = k then by
    rw [show stp k acc e = vadd acc e.2 from FlatU.ite_t _ _ hk,
      show tw k e = vnorm2 e.2 from FlatU.ite_t _ _ hk.symm]
    exact vn_add2 acc e.2
  else by
    rw [show stp k acc e = acc from FlatU.ite_f _ _ hk,
      show tw k e = ratR.zero from FlatU.ite_f _ _ (fun h => hk h.symm)]
    have v := CNEnergyQ.vn_nn acc
    revert v
    generalize vnorm2 acc = x
    intro v
    exact PpLip.nn_eq (by lib_ring) v

/-- **|fold of L from acc at k|^2 <= 2^{|L|} (|acc|^2 + sum_{e in L} tw k e).** -/
theorem fold_bd (k : K3) : ∀ (L : List (K3 × V)) (acc : V),
    ratPos.nn (A (M (pw L.length) (A (vnorm2 acc) (lsumG (tw k) L))) (N (vnorm2 (L.foldl (stp k) acc))))
  | [], acc => by
    show ratPos.nn (A (M ratR.one (A (vnorm2 acc) ratR.zero)) (N (vnorm2 acc)))
    generalize vnorm2 acc = x
    exact PpLip.nn_eq (by lib_ring) ratPos.nn_zero
  | e :: L, acc => by
    have ih := fold_bd k L (stp k acc e)
    have hs := step_bd k acc e
    have hS := lsumG_nn (tw k) (tw_nn k) L
    have hp := pw_nn L.length
    show ratPos.nn (A (M (A (pw L.length) (pw L.length)) (A (vnorm2 acc) (A (tw k e) (lsumG (tw k) L))))
      (N (vnorm2 (L.foldl (stp k) (stp k acc e)))))
    revert ih hs hS hp
    generalize pw L.length = P
    generalize vnorm2 acc = a
    generalize tw k e = t
    generalize lsumG (tw k) L = S
    generalize vnorm2 (stp k acc e) = a'
    generalize vnorm2 (L.foldl (stp k) (stp k acc e)) = F
    intro ih hs hS hp
    exact PpLip.nn_eq (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ ih (ratPos.nn_mul _ _ hp hs)) (ratPos.nn_mul _ _ hp hS))

/-! ## Sums over the box -/

theorem lsum_diff (f g : K3 → Q) : ∀ l : List K3,
    lsumK (fun k => A (g k) (N (f k))) l = A (lsumK g l) (N (lsumK f l))
  | [] => by
    show ratR.zero = A ratR.zero (N ratR.zero)
    lib_ring
  | k :: l => by
    show A (A (g k) (N (f k))) (lsumK (fun k => A (g k) (N (f k))) l) = A (A (g k) (lsumK g l)) (N (A (f k) (lsumK f l)))
    rw [lsum_diff f g l]
    generalize lsumK g l = G
    generalize lsumK f l = F
    lib_ring

theorem lsum_smul (c : Q) (g : K3 → Q) : ∀ l : List K3, lsumK (fun k => M c (g k)) l = M c (lsumK g l)
  | [] => by
    show ratR.zero = M c ratR.zero
    lib_ring
  | k :: l => by
    show A (M c (g k)) (lsumK (fun k => M c (g k)) l) = M c (A (g k) (lsumK g l))
    rw [lsum_smul c g l]
    generalize lsumK g l = G
    lib_ring

theorem lsumG_smul {α : Type} (c : Q) (g : α → Q) : ∀ l : List α, lsumG (fun a => M c (g a)) l = M c (lsumG g l)
  | [] => by
    show ratR.zero = M c ratR.zero
    lib_ring
  | a :: l => by
    show A (M c (g a)) (lsumG (fun a => M c (g a)) l) = M c (A (g a) (lsumG g l))
    rw [lsumG_smul c g l]
    generalize lsumG g l = G
    lib_ring

theorem lsumG_add {α : Type} (f g : α → Q) : ∀ l : List α, lsumG (fun a => A (f a) (g a)) l = A (lsumG f l) (lsumG g l)
  | [] => by
    show ratR.zero = A ratR.zero ratR.zero
    lib_ring
  | a :: l => by
    show A (A (f a) (g a)) (lsumG (fun a => A (f a) (g a)) l) = A (A (f a) (lsumG f l)) (A (g a) (lsumG g l))
    rw [lsumG_add f g l]
    generalize lsumG f l = F
    generalize lsumG g l = G
    lib_ring

/-- **Swapping two right-fold sums.** -/
theorem lsumG_swap {α β : Type} (f : α → β → Q) (lb : List β) : ∀ la : List α,
    lsumG (fun a => lsumG (fun b => f a b) lb) la = lsumG (fun b => lsumG (fun a => f a b) la) lb
  | [] => (lsumG_zero (fun _ => ratR.zero) (fun _ => rfl) lb).symm
  | a :: la => by
    show A (lsumG (fun b => f a b) lb) (lsumG (fun a => lsumG (fun b => f a b) lb) la)
      = lsumG (fun b => A (f a b) (lsumG (fun a => f a b) la)) lb
    rw [lsumG_swap f lb la, lsumG_add]

/-- **The enstrophy of the datum at one mode.** -/
theorem e0_term (L : List (K3 × V)) (k : K3) :
    ratPos.nn (A (M (pw L.length) (M (k2 k) (lsumG (tw k) L))) (N (M (k2 k) (vnorm2 (fieldOf L k))))) := by
  have h := fold_bd k L vz
  have hk := GridCoer.k2_nn k
  have e0 : vnorm2 vz = ratR.zero := by
    show A (A (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero)) (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero)))
      (A (M ratR.zero ratR.zero) (M ratR.zero ratR.zero)) = ratR.zero
    lib_ring
  rw [e0] at h
  show ratPos.nn (A (M (pw L.length) (M (k2 k) (lsumG (tw k) L))) (N (M (k2 k) (vnorm2 (L.foldl (stp k) vz)))))
  revert h hk
  generalize pw L.length = P
  generalize lsumG (tw k) L = S
  generalize vnorm2 (L.foldl (stp k) vz) = F
  generalize k2 k = w
  intro h hk
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ hk h)

/-- **Summed over the box.** -/
theorem e0_box (R : Nat) (L : List (K3 × V)) :
    ratPos.nn (A (M (pw L.length) (lsumK (fun k => M (k2 k) (lsumG (tw k) L)) (box R)))
      (N (lsumK (fun k => M (k2 k) (vnorm2 (fieldOf L k))) (box R)))) := by
  rw [← lsum_smul, ← lsum_diff]
  exact GridCoer.lsum_nn _ (fun k => e0_term L k) (box R)

/-- **Swap and collapse: the box sum of the entries is the sum of the entries whose mode is in the box.** -/
theorem swap_delta (R : Nat) (L : List (K3 × V)) :
    lsumK (fun k => M (k2 k) (lsumG (tw k) L)) (box R)
      = lsumG (fun e => if inBox R e.1 = true then M (k2 e.1) (vnorm2 e.2) else ratR.zero) L := by
  rw [lsum_congr (fun k => M (k2 k) (lsumG (tw k) L)) (fun k => lsumG (fun e => dl k e.1 (M (k2 k) (vnorm2 e.2))) L)
      (fun k => by
        rw [← lsumG_smul]
        refine lsumG_congr _ _ (fun e => ?_) L
        show M (k2 k) (dl k e.1 (vnorm2 e.2)) = dl k e.1 (M (k2 k) (vnorm2 e.2))
        exact if hk : k = e.1 then by
          rw [show dl k e.1 (vnorm2 e.2) = vnorm2 e.2 from FlatU.ite_t _ _ hk,
            show dl k e.1 (M (k2 k) (vnorm2 e.2)) = M (k2 k) (vnorm2 e.2) from FlatU.ite_t _ _ hk]
        else by
          rw [show dl k e.1 (vnorm2 e.2) = ratR.zero from FlatU.ite_f _ _ hk,
            show dl k e.1 (M (k2 k) (vnorm2 e.2)) = ratR.zero from FlatU.ite_f _ _ hk]
          lib_ring) (box R),
    lsumK_eq, lsumG_swap]
  refine lsumG_congr _ _ (fun e => ?_) L
  rw [← lsumK_eq]
  exact box_hd R e.1 (fun k => M (k2 k) (vnorm2 e.2))

theorem cut_le (R : Nat) (e : K3 × V) :
    ratPos.nn (A (M (k2 e.1) (vnorm2 e.2)) (N (if inBox R e.1 = true then M (k2 e.1) (vnorm2 e.2) else ratR.zero))) :=
  if hb : inBox R e.1 = true then by
    rw [FlatU.ite_t _ _ hb]
    exact PpLip.nn_eq (by generalize M (k2 e.1) (vnorm2 e.2) = x; lib_ring) ratPos.nn_zero
  else by
    rw [FlatU.ite_f _ _ hb]
    exact PpLip.nn_eq (by generalize M (k2 e.1) (vnorm2 e.2) = x; lib_ring)
      (ratPos.nn_mul _ _ (GridCoer.k2_nn e.1) (CNEnergyQ.vn_nn e.2))

theorem lsumG_diff {α : Type} (f g : α → Q) : ∀ l : List α,
    lsumG (fun a => A (g a) (N (f a))) l = A (lsumG g l) (N (lsumG f l))
  | [] => by
    show ratR.zero = A ratR.zero (N ratR.zero)
    lib_ring
  | a :: l => by
    show A (A (g a) (N (f a))) (lsumG (fun a => A (g a) (N (f a))) l) = A (A (g a) (lsumG g l)) (N (A (f a) (lsumG f l)))
    rw [lsumG_diff f g l]
    generalize lsumG g l = G
    generalize lsumG f l = F
    lib_ring

/-- **The initial enstrophy bound, uniform in R.** -/
theorem e0_bound (R : Nat) (L : List (K3 × V)) :
    ratPos.nn (A (M (pw L.length) (lsumG (fun e => M (k2 e.1) (vnorm2 e.2)) L))
      (N (lsumK (fun k => M (k2 k) (vnorm2 (fieldOf L k))) (box R)))) := by
  have h1 := e0_box R L
  rw [swap_delta R L] at h1
  have h2 : ratPos.nn (A (lsumG (fun e => M (k2 e.1) (vnorm2 e.2)) L)
      (N (lsumG (fun e => if inBox R e.1 = true then M (k2 e.1) (vnorm2 e.2) else ratR.zero) L))) := by
    rw [← lsumG_diff]
    exact lsumG_nn _ (fun e => cut_le R e) L
  have hp := pw_nn L.length
  revert h1 h2 hp
  generalize pw L.length = P
  generalize lsumG (fun e => M (k2 e.1) (vnorm2 e.2)) L = B
  generalize lsumG (fun e => if inBox R e.1 = true then M (k2 e.1) (vnorm2 e.2) else ratR.zero) L = C
  generalize lsumK (fun k => M (k2 k) (vnorm2 (fieldOf L k))) (box R) = E
  intro h1 h2 hp
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ h1 (ratPos.nn_mul _ _ hp h2))

end E0Bound

#print axioms E0Bound.vn_add2
#print axioms E0Bound.fold_bd
#print axioms E0Bound.e0_term
#print axioms E0Bound.e0_box
#print axioms E0Bound.lsumG_swap
#print axioms E0Bound.swap_delta
#print axioms E0Bound.e0_bound
