/-
  hodge/GBd.lean — HC-T3d tool: componentwise bounds for sums of complex rationals. GBd z L says that both the real
  and the imaginary part of z lie in [-L, L] (ns/BdLip.Bd). The bound is closed under addition, and a list sum of
  terms bounded by b c is bounded by the sum of the b c. Differences of list sums are list sums of differences.
    GBd, gbd_add, gbd_zero, gbd_mono       the bound
    bsum, gsum_nil, gbd_gsum                sums of bounded terms
    gsum_sub, bsum_const                   differences of sums; a constant bound
  Lean 4 core plus hodge/CubeRegroup and ns/BdLip. Proofs by hand.
-/
import hodge.CubeRegroup
import ns.BdLip

namespace GBd
open Open.HodgeF LibRat Open.RQ LibRing BdLip CornerSum CubeRegroup

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Both parts of z lie in [-L, L]. -/
def GBd (z : GQ) (L : Q) : Prop := Bd z.1 L ∧ Bd z.2 L

theorem gbd_add (z w : GQ) (L K : Q) (hz : GBd z L) (hw : GBd w K) : GBd (gadd z w) (A L K) :=
  ⟨bd_add _ _ _ _ hz.1 hw.1, bd_add _ _ _ _ hz.2 hw.2⟩

theorem gbd_zero : GBd gzero ratR.zero := ⟨bd_zero, bd_zero⟩

/-- **A larger bound.** -/
theorem gbd_mono (z : GQ) (L K : Q) (hz : GBd z L) (hK : ratPos.nn (A K (N L))) : GBd z K := by
  have e1 : ∀ x : Q, A K (N x) = A (A K (N L)) (A L (N x)) := fun x => by lib_ring
  have e2 : ∀ x : Q, A K x = A (A K (N L)) (A L x) := fun x => by lib_ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [e1]; exact ratPos.nn_add _ _ hK hz.1.1
  · rw [e2]; exact ratPos.nn_add _ _ hK hz.1.2
  · rw [e1]; exact ratPos.nn_add _ _ hK hz.2.1
  · rw [e2]; exact ratPos.nn_add _ _ hK hz.2.2

/-- The sum of the bounds over a list. -/
def bsum {α : Type} (b : α → Q) : List α → Q
  | [] => ratR.zero
  | c :: l => A (b c) (bsum b l)

theorem gsum_nil {α : Type} (t : α → GQ) : gsumL t ([] : List α) = gzero := rfl

/-- **A sum of bounded terms is bounded by the sum of the bounds.** -/
theorem gbd_gsum {α : Type} (t : α → GQ) (b : α → Q) : ∀ l : List α,
    (∀ c, c ∈ l → GBd (t c) (b c)) → GBd (gsumL t l) (bsum b l)
  | [], _ => gbd_zero
  | c :: l, h => by
    rw [gsum_cons]
    exact gbd_add _ _ _ _ (h c (List.Mem.head l)) (gbd_gsum t b l (fun x hx => h x (List.Mem.tail c hx)))

/-- **The sum of differences is the difference of sums.** -/
theorem gsum_sub {α : Type} (t s : α → GQ) : ∀ l : List α,
    gsumL (fun c => gsub (t c) (s c)) l = gsub (gsumL t l) (gsumL s l)
  | [] => by
    show gzero = gsub gzero gzero
    have e : A ratR.zero (N ratR.zero) = ratR.zero := by lib_ring
    show (ratR.zero, ratR.zero) = (A ratR.zero (N ratR.zero), A ratR.zero (N ratR.zero))
    rw [e]
  | c :: l => by
    rw [gsum_cons, gsum_cons, gsum_cons, gsum_sub t s l]
    generalize gsumL t l = T
    generalize gsumL s l = S
    have e1 : A (A (t c).1 (N (s c).1)) (A T.1 (N S.1)) = A (A (t c).1 T.1) (N (A (s c).1 S.1)) := by lib_ring
    have e2 : A (A (t c).2 (N (s c).2)) (A T.2 (N S.2)) = A (A (t c).2 T.2) (N (A (s c).2 S.2)) := by lib_ring
    show (A (A (t c).1 (N (s c).1)) (A T.1 (N S.1)), A (A (t c).2 (N (s c).2)) (A T.2 (N S.2)))
      = (A (A (t c).1 T.1) (N (A (s c).1 S.1)), A (A (t c).2 T.2) (N (A (s c).2 S.2)))
    rw [e1, e2]

/-- **A constant bound summed over a list.** -/
theorem bsum_const {α : Type} (L : Q) : ∀ l : List α, bsum (fun _ => L) l = M (castN ratR l.length) L
  | [] => by
    show ratR.zero = M ratR.zero L
    lib_ring
  | _ :: l => by
    show A L (bsum (fun _ => L) l) = M (A ratR.one (castN ratR l.length)) L
    rw [bsum_const L l]
    lib_ring

/-- **Termwise comparison of bound sums.** -/
theorem bsum_le {α : Type} (b b' : α → Q) : ∀ l : List α,
    (∀ c, c ∈ l → ratPos.nn (A (b' c) (N (b c)))) → ratPos.nn (A (bsum b' l) (N (bsum b l)))
  | [], _ => by
    show ratPos.nn (A ratR.zero (N ratR.zero))
    have e : A ratR.zero (N ratR.zero) = ratR.zero := by lib_ring
    rw [e]
    exact ratPos.nn_zero
  | c :: l, h => by
    show ratPos.nn (A (A (b' c) (bsum b' l)) (N (A (b c) (bsum b l))))
    have ih := bsum_le b b' l (fun x hx => h x (List.Mem.tail c hx))
    revert ih
    generalize bsum b' l = U
    generalize bsum b l = V
    intro ih
    have e : A (A (b' c) U) (N (A (b c) V)) = A (A (b' c) (N (b c))) (A U (N V)) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (h c (List.Mem.head l)) ih

end GBd

#print axioms GBd.gbd_add
#print axioms GBd.gbd_zero
#print axioms GBd.gbd_mono
#print axioms GBd.gsum_nil
#print axioms GBd.gbd_gsum
#print axioms GBd.gsum_sub
#print axioms GBd.bsum_const
#print axioms GBd.bsum_le
