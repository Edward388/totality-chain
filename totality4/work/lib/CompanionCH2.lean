/-
  lib/CompanionCH2.lean — T46 shared library, cycle 385 (G56): Cayley–Hamilton for the companion matrix (all basis vectors).

  C = LibCompanion.comp c n, itv v k = C^k v (iterated mvec):
    itv_congr    v = w (pointwise) ⇒ C^k v = C^k w
    itv_shift    C^k (C^j v) = C^{j+k} v
    lin          C (C^{n+1+m} e₀ + Σ c_k C^{k+m} e₀) = C^{n+1+m+1} e₀ + Σ c_k C^{k+m+1} e₀
    ch_all       i ≤ n ⇒ (C^{n+1+m} e₀ + Σ_{k≤n} c_k C^{k+m} e₀)_i = 0        (all m)
    ch_ej        j ≤ n, i ≤ n ⇒ (p(C) e_j)_i = 0                              (p(C) = 0)
  Lean 4 core only, no axioms.
-/
import lib.DFTMatrix

namespace LibCompanionCH2
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCompanion LibCompanionCH

variable {R : Type} (K : CRing R) (c : Nat → R) (n : Nat)

def itv (v : Nat → R) : Nat → Nat → R
  | 0 => v
  | k + 1 => mvec (toSemi K) (n + 1) (comp K c n) (itv v k)

theorem mvec_congr (v w : Nat → R) (h : ∀ l, v l = w l) (i : Nat) :
    mvec (toSemi K) (n + 1) (comp K c n) v i = mvec (toSemi K) (n + 1) (comp K c n) w i :=
  sum_ext (toSemi K) _ _ (fun l => by rw [h l]) _

theorem itv_congr (v w : Nat → R) (h : ∀ l, v l = w l) : ∀ k i, itv K c n v k i = itv K c n w k i
  | 0, i => h i
  | k + 1, i => mvec_congr K c n _ _ (itv_congr v w h k) i

theorem itv_shift (v : Nat → R) (j : Nat) : ∀ k i, itv K c n (itv K c n v j) k i = itv K c n v (j + k) i
  | 0, _ => rfl
  | k + 1, i => mvec_congr K c n _ _ (itv_shift v j k) i

theorem it_itv : ∀ k i, it K c n k i = itv K c n (ev K 0) k i
  | 0, _ => rfl
  | k + 1, i => mvec_congr K c n _ _ (it_itv k) i

/-- p(C) e₀ shifted m times. -/
def Rm (m i : Nat) : R :=
  K.add (itv K c n (ev K 0) ((n + 1) + m) i)
    (sum (toSemi K) (fun k => K.mul (c k) (itv K c n (ev K 0) (k + m) i)) (rng (n + 1)))

theorem lin (m i : Nat) : mvec (toSemi K) (n + 1) (comp K c n) (Rm K c n m) i = Rm K c n (m + 1) i := by
  show sum (toSemi K) (fun l => K.mul (comp K c n i l) (K.add (itv K c n (ev K 0) ((n + 1) + m) l)
      (sum (toSemi K) (fun k => K.mul (c k) (itv K c n (ev K 0) (k + m) l)) (rng (n + 1))))) (rng (n + 1))
    = K.add (sum (toSemi K) (fun l => K.mul (comp K c n i l) (itv K c n (ev K 0) ((n + 1) + m) l)) (rng (n + 1)))
        (sum (toSemi K) (fun k => K.mul (c k)
          (sum (toSemi K) (fun l => K.mul (comp K c n i l) (itv K c n (ev K 0) (k + m) l)) (rng (n + 1)))) (rng (n + 1)))
  rw [sum_ext (toSemi K) _ (fun l => K.add (K.mul (comp K c n i l) (itv K c n (ev K 0) ((n + 1) + m) l))
      (sum (toSemi K) (fun k => K.mul (comp K c n i l) (K.mul (c k) (itv K c n (ev K 0) (k + m) l))) (rng (n + 1))))
    (fun l => by
      have hm : K.mul (comp K c n i l) (sum (toSemi K) (fun k => K.mul (c k) (itv K c n (ev K 0) (k + m) l)) (rng (n + 1)))
          = sum (toSemi K) (fun k => K.mul (comp K c n i l) (K.mul (c k) (itv K c n (ev K 0) (k + m) l))) (rng (n + 1)) :=
        mul_sum (toSemi K) (comp K c n i l) (fun k => K.mul (c k) (itv K c n (ev K 0) (k + m) l)) (rng (n + 1))
      rw [← hm]; lib_ring)]
  refine Eq.trans (sum_add (toSemi K) _ _ _) ?_
  show K.add _ _ = K.add _ _
  apply congrArg (K.add _)
  rw [sum_swap (toSemi K)]
  exact sum_ext (toSemi K) _ _ (fun k => by
    refine Eq.trans ?_ (mul_sum (toSemi K) (c k) (fun l => K.mul (comp K c n i l) (itv K c n (ev K 0) (k + m) l)) (rng (n + 1))).symm
    exact sum_ext (toSemi K) _ _ (fun l => by show K.mul _ (K.mul _ _) = K.mul _ (K.mul _ _); lib_ring) _) _

/-- **p(C) C^m e₀ = 0 for all m** (components i ≤ n). -/
theorem ch_all : ∀ m i, i < n + 1 → Rm K c n m i = K.zero
  | 0, i, hi => by
    show K.add (itv K c n (ev K 0) (n + 1) i) (sum (toSemi K) (fun k => K.mul (c k) (itv K c n (ev K 0) k i)) (rng (n + 1))) = K.zero
    rw [← it_itv, sum_ext (toSemi K) _ _ (fun k => by rw [← it_itv])]
    exact ch_e0 K c n i hi
  | m + 1, i, _ => by
    rw [← lin]
    show sum (toSemi K) (fun l => K.mul (comp K c n i l) (Rm K c n m l)) (rng (n + 1)) = K.zero
    rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun l hl => by
      rw [ch_all m l (LibBinom.mem_rng hl)]; lib_ring)]
    exact sum_zero (toSemi K) _

/-- **p(C) e_j = 0** (j ≤ n, components i ≤ n). -/
theorem ch_ej (j i : Nat) (hj : j ≤ n) (hi : i < n + 1) :
    K.add (itv K c n (ev K j) (n + 1) i) (sum (toSemi K) (fun k => K.mul (c k) (itv K c n (ev K j) k i)) (rng (n + 1)))
      = K.zero := by
  have hb : ∀ k i, itv K c n (ev K j) k i = itv K c n (ev K 0) (k + j) i := by
    intro k i
    rw [itv_congr K c n (ev K j) (itv K c n (ev K 0) j) (fun l => by rw [← it_itv, it_e K c n j hj]) k i,
      itv_shift, Nat.add_comm j k]
  rw [hb, sum_ext (toSemi K) _ _ (fun k => by rw [hb])]
  rw [show n + 1 + j = (n + 1) + j from rfl]
  exact ch_all K c n j i hi

end LibCompanionCH2

#print axioms LibCompanionCH2.itv_shift
#print axioms LibCompanionCH2.lin
#print axioms LibCompanionCH2.ch_all
#print axioms LibCompanionCH2.ch_ej

#print axioms LibCompanionCH2.mvec_congr
#print axioms LibCompanionCH2.itv_congr
#print axioms LibCompanionCH2.it_itv
