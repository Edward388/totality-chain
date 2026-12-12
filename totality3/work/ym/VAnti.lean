/-
  ym/VAnti — T45, G56e-4b5a/4b5f: the u gap of step-2 window sums as a sum over antidiagonals T = e + f
  of the n×n box (entries past n vanish through the list coefficients co):
      (Σ_{e<n} a(2e+1))² − (Σ_{e<n} a(2e))(Σ_{e<n} a(2e+2))
        = Σ_{T<2n} anti_T [ co(L1, j)·co(L1, k) − co(L0, j)·co(L2, k) ],
  L_r = (a(r), a(r+2), …, a(r+2n−2)).  Pattern of ThetaDup2.dup_box.  Lean 4 core only, no axioms.
-/
import ym.ThetaDup2
import ym.HalfRatio
import ym.VGap

namespace VAnti

open YMChain LinkIntegral SU2Char HeatPair CgSplit ThetaDup ThetaDup2

variable {R : Type} (K : DetChain.CRing R)

theorem sum_list (Z : Nat → R) (n : Nat) : QBinom.sumN K Z n = dot K 0 (ListRow.listF Z 0 n) (fun _ => K.one) := by
  rw [dot_one K _ 0, len_listF' Z n 0]
  exact HalfRatio.sum_congr K _ _ n (fun j h => by rw [ListRow.co_listF K Z n 0 j h, Nat.zero_add])

theorem prod_anti (Z W : Nat → R) (n : Nat) :
    K.mul (QBinom.sumN K Z n) (QBinom.sumN K W n)
      = QBinom.sumN K (fun T => anti K (fun j k => K.mul (co K (ListRow.listF Z 0 n) j) (co K (ListRow.listF W 0 n) k)) T) (2 * n) := by
  rw [sum_list K Z n, sum_list K W n]
  have h1 := dot_cauchy K (fun _ => K.one) (ListRow.listF Z 0 n) (ListRow.listF W 0 n)
  rw [dot_const' K (dot K 0 (ListRow.listF W 0 n) (fun _ => K.one)) 0 (ListRow.listF Z 0 n)] at h1
  rw [h1, dot_one]
  have hl : (mulL K (ListRow.listF Z 0 n) (ListRow.listF W 0 n)).length ≤ 2 * n := by
    have e := len_mulL_le K (ListRow.listF Z 0 n) (ListRow.listF W 0 n)
    rw [len_listF', len_listF', show n + n = 2 * n by lib_nat] at e
    exact e
  have hb : QBinom.sumN K (fun i => co K (mulL K (ListRow.listF Z 0 n) (ListRow.listF W 0 n)) i) (2 * n)
      = QBinom.sumN K (fun i => co K (mulL K (ListRow.listF Z 0 n) (ListRow.listF W 0 n)) i)
          (mulL K (ListRow.listF Z 0 n) (ListRow.listF W 0 n)).length := by
    match le_ex _ _ hl with
    | ⟨k, hk⟩ =>
      rw [hk]
      exact sumN_stab K _ _ (fun T hT => co_ge' K _ T hT) k
  rw [← hb]
  exact QBinom.sumN_ext K _ _ (fun T => co_mulL K _ _ T) (2 * n)

theorem anti_neg (f : Nat → Nat → R) : ∀ T, anti K (fun j k => K.neg (f j k)) T = K.neg (anti K f T)
  | 0 => rfl
  | T + 1 => by
    show K.add (K.neg (f 0 (T + 1))) (anti K (fun j k => K.neg (f (j + 1) k)) T)
      = K.neg (K.add (f 0 (T + 1)) (anti K (fun j k => f (j + 1) k) T))
    rw [anti_neg (fun j k => f (j + 1) k) T]
    generalize anti K (fun j k => f (j + 1) k) T = A
    lib_ring

theorem gap_anti (a : Nat → R) (n : Nat) :
    K.add (K.mul (QBinom.sumN K (fun e => a (2 * e + 1)) n) (QBinom.sumN K (fun e => a (2 * e + 1)) n))
        (K.neg (K.mul (QBinom.sumN K (fun e => a (2 * e)) n) (QBinom.sumN K (fun e => a (2 * e + 2)) n)))
      = QBinom.sumN K (fun T => anti K (fun j k =>
          K.add (K.mul (co K (ListRow.listF (fun e => a (2 * e + 1)) 0 n) j) (co K (ListRow.listF (fun e => a (2 * e + 1)) 0 n) k))
            (K.neg (K.mul (co K (ListRow.listF (fun e => a (2 * e)) 0 n) j) (co K (ListRow.listF (fun e => a (2 * e + 2)) 0 n) k)))) T)
          (2 * n) := by
  rw [prod_anti K _ _ n, prod_anti K _ _ n, VGap.sum_sub K]
  exact QBinom.sumN_ext K _ _ (fun T => ((anti_add K _ _ T).trans (congrArg (K.add _) (anti_neg K _ T))).symm) (2 * n)

end VAnti

#print axioms VAnti.sum_list
#print axioms VAnti.prod_anti
#print axioms VAnti.anti_neg
#print axioms VAnti.gap_anti
