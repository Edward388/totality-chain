/-
  ns/StateList.lean — T37 goal G795cnR3-L-3 (restart tool for the all-data cell): a good state of the truncation as a
  finite list datum. For a state s on the box R, stList R s lists the box modes with their values; its field is s on the
  box and zero outside (field_st), so for a good state the truncated field is s at every mode (trunc_st), and the list
  is a real (real_st) and divergence-free (div_st) datum. Together with ns/MidRunUnifY this lets the small-data chain
  start again from a later state of a run.
    vrep       n-fold sum of a vector
    fold_st    the field fold over the listed box is the count of k in the box times s k
    mem_of_cnt a positive count means membership
    field_st, trunc_st, real_st, div_st
  Lean 4 core plus ns/BoxGood, ns/SfieldShift, ns/HalfGram, ns/TriZero, ns/MidRunGood, ns/HalfE, stmt/NSCNR2.
  Proofs by hand.
-/
import ns.BoxGood
import ns.SfieldShift
import ns.HalfGram
import ns.TriZero
import ns.MidRunGood
import ns.HalfE
import stmt.NSCNR2

namespace StateList
open GalerkinQ GalerkinCN BoxGood SfieldShift HalfGram TriZero Open.NS

/-- **The box modes of a state, as a list datum.** -/
def stList (R : Nat) (s : K3 → V) : List (K3 × V) := (box R).map (fun p => (p, s p))

/-- n-fold sum of a vector. -/
def vrep (v : V) : Nat → V
  | 0 => vz
  | n + 1 => vadd v (vrep v n)

/-- The field fold over the listed modes. -/
theorem fold_st (k : K3) (s : K3 → V) : ∀ (l : List K3) (acc : V),
    (l.map (fun p => (p, s p))).foldl (fun t e => if e.1 = k then vadd t e.2 else t) acc = vadd acc (vrep (s k) (cntK k l))
  | [], acc => (vadd_vz acc).symm
  | p :: l, acc => by
    show (l.map (fun p => (p, s p))).foldl (fun t e => if e.1 = k then vadd t e.2 else t) (if p = k then vadd acc (s p) else acc)
      = vadd acc (vrep (s k) (cntK k (p :: l)))
    cases (inferInstance : Decidable (p = k)) with
    | isTrue e =>
      rw [FlatU.ite_t _ _ e, fold_st k s l (vadd acc (s p)), show cntK k (p :: l) = cntK k l + 1 from FlatU.ite_t _ _ e, e]
      exact vadd_assoc acc (s k) _
    | isFalse e =>
      rw [FlatU.ite_f _ _ e, fold_st k s l acc, show cntK k (p :: l) = cntK k l from FlatU.ite_f _ _ e]

/-- A positive count means membership. -/
theorem mem_of_cnt (x : K3) : ∀ l : List K3, cntK x l ≠ 0 → x ∈ l
  | [], h => absurd rfl h
  | r :: t, h => by
    cases (inferInstance : Decidable (r = x)) with
    | isTrue e =>
      rw [e]
      exact List.Mem.head _
    | isFalse e =>
      have c : cntK x (r :: t) = cntK x t := FlatU.ite_f _ _ e
      rw [c] at h
      exact List.Mem.tail _ (mem_of_cnt x t h)

/-- **The field of the listed state: s on the box, zero outside.** -/
theorem field_st (R : Nat) (s : K3 → V) (k : K3) :
    fieldOf (stList R s) k = (if inBox R k = true then s k else vz) := by
  show ((box R).map (fun p => (p, s p))).foldl (fun t e => if e.1 = k then vadd t e.2 else t) vz = _
  rw [fold_st k s (box R) vz, vz_vadd]
  cases hb : inBox R k with
  | true =>
    rw [box_cnt1 R k hb]
    show vadd (s k) vz = s k
    exact vadd_vz (s k)
  | false =>
    cases box_cnt R k with
    | inl h0 =>
      rw [h0]
      rfl
    | inr h1 =>
      have hm := box_mem R k (mem_of_cnt k (box R) (by rw [h1]; exact fun h => Nat.noConfusion h))
      rw [hb] at hm
      exact Bool.noConfusion hm

/-- **For a good state the truncated field of its list is the state.** -/
theorem trunc_st (R : Nat) (s : K3 → V) (hg : GoodState R s) (k : K3) :
    trunc R (fieldOf (stList R s)) k = s k := by
  show (if inBox R k = true then fieldOf (stList R s) k else vz) = s k
  rw [field_st]
  cases hb : inBox R k with
  | true => rfl
  | false => exact (hg.1 k hb).symm

/-- **The listed state is a real datum.** -/
theorem real_st (R : Nat) (s : K3 → V) (hg : GoodState R s) : RealField (stList R s) := fun k => by
  rw [field_st, field_st, nbox]
  cases hb : inBox R k with
  | true =>
    show s (kneg k) = vconj (s k)
    exact (hg.2.1 k).symm
  | false =>
    show vz = vconj vz
    exact MidRunGood.vconj_vz.symm

/-- **The listed state is divergence free.** -/
theorem div_st (R : Nat) (s : K3 → V) (hg : GoodState R s) : DivFree (stList R s) := fun k => by
  rw [field_st]
  cases hb : inBox R k with
  | true =>
    show kdot k (s k) = cz
    exact hg.2.2 k hb
  | false =>
    show kdot k vz = cz
    exact HalfE.kdot_vz k

end StateList

#print axioms StateList.stList
#print axioms StateList.vrep
#print axioms StateList.fold_st
#print axioms StateList.mem_of_cnt
#print axioms StateList.field_st
#print axioms StateList.trunc_st
#print axioms StateList.real_st
#print axioms StateList.div_st
