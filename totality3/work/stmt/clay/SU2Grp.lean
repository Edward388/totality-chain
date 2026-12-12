/-
  stmt/clay/SU2Grp — T45C-b: SU(2) is a closed subgroup of U(2) in the form of stmt/clay/GaugeGrp (IsGroup SU2).
  Products and inverses by explicit ideal certificates (generated and checked by work/cert/clay/gen_su2cert.py):
    Z = XY:  Z*Z - I = Y*(X*X - I)Y + (Y*Y - I),   det Z - 1 = (det X - 1) det Y + (det Y - 1);
    X*:      X X* - I = X (X*X - I) adj X - (det X - 1) X X* + (det X - 1) I,   conj(det X) - 1.
  Each identity is checked in the kernel by the normal-form procedure of stmt/clay/MPNorm.
  Lean 4 core only, no axioms.
-/
import stmt.clay.MPNorm
import stmt.clay.SU2Mem

namespace Open.YangMillsC.SU2Grp

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem

/-- the n-th element (empty polynomial past the end); a recursion of its own instead of List.getD, whose
    definition brings in propext -/
def nthL : List MP → Nat → MP
  | [] => fun _ => []
  | x :: l => fun n => match n with
    | 0 => x
    | m + 1 => nthL l m

theorem nth_mem (l : List MP) : ∀ i, Nat.blt i l.length = true → nthL l i ∈ l := by
  induction l with
  | nil => intro i h; exact Bool.noConfusion h
  | cons a l ih =>
    intro i h
    cases i with
    | zero => exact List.Mem.head _
    | succ i => exact List.Mem.tail _ (ih i h)

/-- the generators named by a certificate are generators -/
theorem certI_mem (gens : List MP) : ∀ cs : List (MP × Nat), cs.all (fun c => Nat.blt c.2 gens.length) = true →
    ∀ c, c ∈ cs.map (fun c => (c.1, nthL gens c.2)) → c.2 ∈ gens
  | [], _, _, hc => nomatch hc
  | d :: r, hi, c, hc => by
    have hi' : (Nat.blt d.2 gens.length && r.all (fun c => Nat.blt c.2 gens.length)) = true := hi
    have hc' : c ∈ (d.1, nthL gens d.2) :: r.map (fun c => (c.1, nthL gens c.2)) := hc
    cases h0 : Nat.blt d.2 gens.length with
    | false => rw [h0] at hi'; exact Bool.noConfusion hi'
    | true =>
      rw [h0] at hi'
      cases hc' with
      | head => exact nth_mem gens d.2 h0
      | tail _ h => exact certI_mem gens r hi' c h

/-- ideal membership from a certificate given by generator indices -/
theorem InId_certI (gens : List MP) (cs : List (MP × Nat)) (p : MP)
    (hi : cs.all (fun c => Nat.blt c.2 gens.length) = true)
    (he : PEq (combo (cs.map (fun c => (c.1, nthL gens c.2)))) p) : InId gens p :=
  InId_cert gens _ p (certI_mem gens cs hi) he

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem su2_mul : ∀ f, f ∈ SU2.all →
    InId (SU2.at 0 ++ SU2.at 8) (atM SU2.N (cmMul SU2.N (cmVar SU2.N 0) (cmVar SU2.N (2 * SU2.N * SU2.N))) f) :=
  SU2Mem.allL_mem _ SU2.all
    ⟨InId_certI _ [([(qI (1), [8, 8]), (qI (1), [9, 9])], 0), ([(qI (1), [8, 12]), (qI (1), [9, 13])], 2), ([(qI (-1), [8, 13]), (qI (1), [9, 12])], 3), ([(qI (1), [8, 12]), (qI (1), [9, 13])], 4), ([(qI (1), [8, 13]), (qI (-1), [9, 12])], 5), ([(qI (1), [12, 12]), (qI (1), [13, 13])], 6), ([(qI (1), [])], 10)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [8, 8]), (qI (1), [9, 9])], 1), ([(qI (1), [8, 13]), (qI (-1), [9, 12])], 2), ([(qI (1), [8, 12]), (qI (1), [9, 13])], 3), ([(qI (-1), [8, 13]), (qI (1), [9, 12])], 4), ([(qI (1), [8, 12]), (qI (1), [9, 13])], 5), ([(qI (1), [12, 12]), (qI (1), [13, 13])], 7), ([(qI (1), [])], 11)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [8, 10]), (qI (1), [9, 11])], 0), ([(qI (-1), [8, 11]), (qI (1), [9, 10])], 1), ([(qI (1), [8, 14]), (qI (1), [9, 15])], 2), ([(qI (-1), [8, 15]), (qI (1), [9, 14])], 3), ([(qI (1), [10, 12]), (qI (1), [11, 13])], 4), ([(qI (1), [10, 13]), (qI (-1), [11, 12])], 5), ([(qI (1), [12, 14]), (qI (1), [13, 15])], 6), ([(qI (-1), [12, 15]), (qI (1), [13, 14])], 7), ([(qI (1), [])], 12)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [8, 11]), (qI (-1), [9, 10])], 0), ([(qI (1), [8, 10]), (qI (1), [9, 11])], 1), ([(qI (1), [8, 15]), (qI (-1), [9, 14])], 2), ([(qI (1), [8, 14]), (qI (1), [9, 15])], 3), ([(qI (-1), [10, 13]), (qI (1), [11, 12])], 4), ([(qI (1), [10, 12]), (qI (1), [11, 13])], 5), ([(qI (1), [12, 15]), (qI (-1), [13, 14])], 6), ([(qI (1), [12, 14]), (qI (1), [13, 15])], 7), ([(qI (1), [])], 13)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [8, 10]), (qI (1), [9, 11])], 0), ([(qI (1), [8, 11]), (qI (-1), [9, 10])], 1), ([(qI (1), [10, 12]), (qI (1), [11, 13])], 2), ([(qI (-1), [10, 13]), (qI (1), [11, 12])], 3), ([(qI (1), [8, 14]), (qI (1), [9, 15])], 4), ([(qI (1), [8, 15]), (qI (-1), [9, 14])], 5), ([(qI (1), [12, 14]), (qI (1), [13, 15])], 6), ([(qI (1), [12, 15]), (qI (-1), [13, 14])], 7), ([(qI (1), [])], 14)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (-1), [8, 11]), (qI (1), [9, 10])], 0), ([(qI (1), [8, 10]), (qI (1), [9, 11])], 1), ([(qI (1), [10, 13]), (qI (-1), [11, 12])], 2), ([(qI (1), [10, 12]), (qI (1), [11, 13])], 3), ([(qI (-1), [8, 15]), (qI (1), [9, 14])], 4), ([(qI (1), [8, 14]), (qI (1), [9, 15])], 5), ([(qI (-1), [12, 15]), (qI (1), [13, 14])], 6), ([(qI (1), [12, 14]), (qI (1), [13, 15])], 7), ([(qI (1), [])], 15)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [10, 10]), (qI (1), [11, 11])], 0), ([(qI (1), [10, 14]), (qI (1), [11, 15])], 2), ([(qI (-1), [10, 15]), (qI (1), [11, 14])], 3), ([(qI (1), [10, 14]), (qI (1), [11, 15])], 4), ([(qI (1), [10, 15]), (qI (-1), [11, 14])], 5), ([(qI (1), [14, 14]), (qI (1), [15, 15])], 6), ([(qI (1), [])], 16)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [10, 10]), (qI (1), [11, 11])], 1), ([(qI (1), [10, 15]), (qI (-1), [11, 14])], 2), ([(qI (1), [10, 14]), (qI (1), [11, 15])], 3), ([(qI (-1), [10, 15]), (qI (1), [11, 14])], 4), ([(qI (1), [10, 14]), (qI (1), [11, 15])], 5), ([(qI (1), [14, 14]), (qI (1), [15, 15])], 7), ([(qI (1), [])], 17)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [8, 14]), (qI (-1), [9, 15]), (qI (-1), [10, 12]), (qI (1), [11, 13])], 8), ([(qI (-1), [8, 15]), (qI (-1), [9, 14]), (qI (1), [10, 13]), (qI (1), [11, 12])], 9), ([(qI (1), [])], 18)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [8, 15]), (qI (1), [9, 14]), (qI (-1), [10, 13]), (qI (-1), [11, 12])], 8), ([(qI (1), [8, 14]), (qI (-1), [9, 15]), (qI (-1), [10, 12]), (qI (1), [11, 13])], 9), ([(qI (1), [])], 19)] _ rfl (Norm.sound _ _ (by decide +kernel)), trivial⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem su2_inv : ∀ f, f ∈ SU2.all → InId (SU2.at 0) (atM SU2.N (cmStar (cmVar SU2.N 0)) f) :=
  SU2Mem.allL_mem _ SU2.all
    ⟨InId_certI _ [([(qI (1), [0, 6]), (qI (-1), [1, 7])], 0), ([(qI (-1), [0, 7]), (qI (-1), [1, 6])], 1), ([(qI (-1), [0, 4]), (qI (1), [1, 5])], 2), ([(qI (1), [0, 5]), (qI (1), [1, 4])], 3), ([(qI (1), [2, 6]), (qI (-1), [3, 7])], 4), ([(qI (-1), [2, 7]), (qI (-1), [3, 6])], 5), ([(qI (-1), [2, 4]), (qI (1), [3, 5])], 6), ([(qI (1), [2, 5]), (qI (1), [3, 4])], 7), ([(qI (1), []), (qI (-1), [0, 0]), (qI (-1), [1, 1]), (qI (-1), [2, 2]), (qI (-1), [3, 3])], 8)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [0, 7]), (qI (1), [1, 6])], 0), ([(qI (1), [0, 6]), (qI (-1), [1, 7])], 1), ([(qI (-1), [0, 5]), (qI (-1), [1, 4])], 2), ([(qI (-1), [0, 4]), (qI (1), [1, 5])], 3), ([(qI (1), [2, 7]), (qI (1), [3, 6])], 4), ([(qI (1), [2, 6]), (qI (-1), [3, 7])], 5), ([(qI (-1), [2, 5]), (qI (-1), [3, 4])], 6), ([(qI (-1), [2, 4]), (qI (1), [3, 5])], 7), ([(qI (1), []), (qI (-1), [0, 0]), (qI (-1), [1, 1]), (qI (-1), [2, 2]), (qI (-1), [3, 3])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (-1), [0, 2]), (qI (1), [1, 3])], 0), ([(qI (1), [0, 3]), (qI (1), [1, 2])], 1), ([(qI (1), [0, 0]), (qI (-1), [1, 1])], 2), ([(qI (-2), [0, 1])], 3), ([(qI (-1), [2, 2]), (qI (1), [3, 3])], 4), ([(qI (2), [2, 3])], 5), ([(qI (1), [0, 2]), (qI (-1), [1, 3])], 6), ([(qI (-1), [0, 3]), (qI (-1), [1, 2])], 7), ([(qI (-1), [0, 4]), (qI (-1), [1, 5]), (qI (-1), [2, 6]), (qI (-1), [3, 7])], 8), ([(qI (-1), [0, 5]), (qI (1), [1, 4]), (qI (-1), [2, 7]), (qI (1), [3, 6])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (-1), [0, 3]), (qI (-1), [1, 2])], 0), ([(qI (-1), [0, 2]), (qI (1), [1, 3])], 1), ([(qI (2), [0, 1])], 2), ([(qI (1), [0, 0]), (qI (-1), [1, 1])], 3), ([(qI (-2), [2, 3])], 4), ([(qI (-1), [2, 2]), (qI (1), [3, 3])], 5), ([(qI (1), [0, 3]), (qI (1), [1, 2])], 6), ([(qI (1), [0, 2]), (qI (-1), [1, 3])], 7), ([(qI (1), [0, 5]), (qI (-1), [1, 4]), (qI (1), [2, 7]), (qI (-1), [3, 6])], 8), ([(qI (-1), [0, 4]), (qI (-1), [1, 5]), (qI (-1), [2, 6]), (qI (-1), [3, 7])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [4, 6]), (qI (-1), [5, 7])], 0), ([(qI (-1), [4, 7]), (qI (-1), [5, 6])], 1), ([(qI (-1), [4, 4]), (qI (1), [5, 5])], 2), ([(qI (2), [4, 5])], 3), ([(qI (1), [6, 6]), (qI (-1), [7, 7])], 4), ([(qI (-2), [6, 7])], 5), ([(qI (-1), [4, 6]), (qI (1), [5, 7])], 6), ([(qI (1), [4, 7]), (qI (1), [5, 6])], 7), ([(qI (-1), [0, 4]), (qI (-1), [1, 5]), (qI (-1), [2, 6]), (qI (-1), [3, 7])], 8), ([(qI (1), [0, 5]), (qI (-1), [1, 4]), (qI (1), [2, 7]), (qI (-1), [3, 6])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [4, 7]), (qI (1), [5, 6])], 0), ([(qI (1), [4, 6]), (qI (-1), [5, 7])], 1), ([(qI (-2), [4, 5])], 2), ([(qI (-1), [4, 4]), (qI (1), [5, 5])], 3), ([(qI (2), [6, 7])], 4), ([(qI (1), [6, 6]), (qI (-1), [7, 7])], 5), ([(qI (-1), [4, 7]), (qI (-1), [5, 6])], 6), ([(qI (-1), [4, 6]), (qI (1), [5, 7])], 7), ([(qI (-1), [0, 5]), (qI (1), [1, 4]), (qI (-1), [2, 7]), (qI (1), [3, 6])], 8), ([(qI (-1), [0, 4]), (qI (-1), [1, 5]), (qI (-1), [2, 6]), (qI (-1), [3, 7])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (-1), [2, 4]), (qI (1), [3, 5])], 0), ([(qI (1), [2, 5]), (qI (1), [3, 4])], 1), ([(qI (1), [0, 4]), (qI (-1), [1, 5])], 2), ([(qI (-1), [0, 5]), (qI (-1), [1, 4])], 3), ([(qI (-1), [2, 6]), (qI (1), [3, 7])], 4), ([(qI (1), [2, 7]), (qI (1), [3, 6])], 5), ([(qI (1), [0, 6]), (qI (-1), [1, 7])], 6), ([(qI (-1), [0, 7]), (qI (-1), [1, 6])], 7), ([(qI (1), []), (qI (-1), [4, 4]), (qI (-1), [5, 5]), (qI (-1), [6, 6]), (qI (-1), [7, 7])], 8)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (-1), [2, 5]), (qI (-1), [3, 4])], 0), ([(qI (-1), [2, 4]), (qI (1), [3, 5])], 1), ([(qI (1), [0, 5]), (qI (1), [1, 4])], 2), ([(qI (1), [0, 4]), (qI (-1), [1, 5])], 3), ([(qI (-1), [2, 7]), (qI (-1), [3, 6])], 4), ([(qI (-1), [2, 6]), (qI (1), [3, 7])], 5), ([(qI (1), [0, 7]), (qI (1), [1, 6])], 6), ([(qI (1), [0, 6]), (qI (-1), [1, 7])], 7), ([(qI (1), []), (qI (-1), [4, 4]), (qI (-1), [5, 5]), (qI (-1), [6, 6]), (qI (-1), [7, 7])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (1), [])], 8)] _ rfl (Norm.sound _ _ (by decide +kernel)), InId_certI _ [([(qI (-1), [])], 9)] _ rfl (Norm.sound _ _ (by decide +kernel)), trivial⟩

/-- **SU(2) is a closed subgroup of U(2)** in the gauge-group form -/
theorem su2_isGroup : IsGroup SU2 := ⟨SU2Mem.su2_one, su2_mul, su2_inv⟩

end Open.YangMillsC.SU2Grp

#print axioms Open.YangMillsC.SU2Grp.nth_mem
#print axioms Open.YangMillsC.SU2Grp.certI_mem
#print axioms Open.YangMillsC.SU2Grp.InId_certI
#print axioms Open.YangMillsC.SU2Grp.su2_mul
#print axioms Open.YangMillsC.SU2Grp.su2_inv
#print axioms Open.YangMillsC.SU2Grp.su2_isGroup
