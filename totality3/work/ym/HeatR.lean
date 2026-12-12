/-
  ym/HeatR — T45, G78m route (f), part 6c(iii): the distance coefficients of the heat list.
    Hh_j = (j+1) q^{j(j+2)},  q = Q²,   wgt(M, d) = (M² − d²) Q^{M²+d²}
    heat_pair4   4 q² Hh_j Hh_k = wgt(j+k+2, |j−k|)                        (HeatPair.heat_pair rearranged)
    dotD_heat    4 q² Σ_j Hh_j Hh_{j+D} = Σ_{j<m} wgt(2j+D+2, D)   for the list Hh_0 … Hh_{D+m−1}
  Lean 4 core only, no axioms.
-/
import ym.CgCorr
import ym.ThetaDup3
import ym.ThetaDup5

namespace HeatR

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSum CgCorr CgSplit

variable {R : Type} (K : DetChain.CRing R)

def Hh (Q : R) (j : Nat) : R := K.mul (cN K (j + 1)) (pwR K (K.mul Q Q) (j * (j + 2)))

def wgt (Q : R) (M d : Nat) : R := K.mul (K.add (cN K (M * M)) (K.neg (cN K (d * d)))) (pwR K Q (M * M + d * d))

/-- the truncated heat list Hh_0 … Hh_{L−1} -/
def hl (Q : R) (L : Nat) : List R := ListRow.listF (Hh K Q) 0 L

theorem dist_add : ∀ j D, dist j (j + D) = D
  | 0, D => Nat.zero_add D
  | j + 1, D => by
    rw [show j + 1 + D = (j + D) + 1 by lib_nat]
    exact dist_add j D

/-- **pair weight**: 4 q² H_j H_k = (M² − d²) Q^{M²+d²} -/
theorem heat_pair4 (Q : R) (j k : Nat) :
    K.mul (cN K 4) (K.mul (K.mul (Hh K Q j) (Hh K Q k)) (pwR K (K.mul Q Q) 2)) = wgt K Q (j + k + 2) (dist j k) := by
  have h : K.add (K.mul (cN K (dist j k * dist j k)) (pwR K Q ((j + k + 2) * (j + k + 2) + dist j k * dist j k)))
      (K.mul (cN K 4) (K.mul (K.mul (Hh K Q j) (Hh K Q k)) (pwR K (K.mul Q Q) 2)))
      = K.mul (cN K ((j + k + 2) * (j + k + 2))) (pwR K Q ((j + k + 2) * (j + k + 2) + dist j k * dist j k)) :=
    heat_pair K Q j k
  show _ = K.mul (K.add (cN K ((j + k + 2) * (j + k + 2))) (K.neg (cN K (dist j k * dist j k))))
    (pwR K Q ((j + k + 2) * (j + k + 2) + dist j k * dist j k))
  generalize K.mul (cN K 4) (K.mul (K.mul (Hh K Q j) (Hh K Q k)) (pwR K (K.mul Q Q) 2)) = B at h ⊢
  generalize pwR K Q ((j + k + 2) * (j + k + 2) + dist j k * dist j k) = P at h ⊢
  generalize cN K ((j + k + 2) * (j + k + 2)) = cM at h ⊢
  generalize cN K (dist j k * dist j k) = cd at h ⊢
  calc B = K.add (K.add (K.mul cd P) B) (K.neg (K.mul cd P)) := by lib_ring
    _ = K.add (K.mul cM P) (K.neg (K.mul cd P)) := by rw [h]
    _ = K.mul (K.add cM (K.neg cd)) P := by lib_ring

theorem co_hl (Q : R) (L j : Nat) (h : j < L) : co K (hl K Q L) j = Hh K Q j := by
  rw [show hl K Q L = ListRow.listF (Hh K Q) 0 L from rfl, ListRow.co_listF K _ L 0 j h, Nat.zero_add]

theorem len_hl (Q : R) (L : Nat) : (hl K Q L).length = L := len_listF' (Hh K Q) L 0

/-- **distance coefficient of the heat list** -/
theorem dotD_heat (Q : R) (D m : Nat) :
    K.mul (cN K 4) (K.mul (dotD K (hl K Q (D + m)) (hl K Q (D + m)) D) (pwR K (K.mul Q Q) 2))
      = QBinom.sumN K (fun j => wgt K Q (j + (j + D) + 2) D) m := by
  have e1 : dotD K (hl K Q (D + m)) (hl K Q (D + m)) D
      = QBinom.sumN K (fun i => K.mul (co K (hl K Q (D + m)) i) (co K (hl K Q (D + m)) (i + D))) m := by
    show dot K 0 _ _ = _
    rw [dot_sum, len_hl]
    rw [QBinom.sumN_ext K _ (fun i => K.mul (co K (hl K Q (D + m)) i) (co K (hl K Q (D + m)) (i + D)))
      (fun i => by rw [Nat.zero_add]) (D + m)]
    rw [show D + m = m + D from Nat.add_comm D m]
    exact sumN_stab K _ m (fun T hT => by
      show K.mul (co K (hl K Q (m + D)) T) (co K (hl K Q (m + D)) (T + D)) = K.zero
      rw [co_ge' K _ (T + D) (by rw [len_hl]; exact Nat.add_le_add_right hT D)]
      lib_ring) D
  rw [e1, ← ThetaDup5.sumN_mulc, ← QBinom.sumN_mul]
  apply ThetaDup3.sumN_ext_lt
  intro i hi
  show K.mul (cN K 4) (K.mul (K.mul (co K (hl K Q (D + m)) i) (co K (hl K Q (D + m)) (i + D))) (pwR K (K.mul Q Q) 2)) = _
  rw [co_hl K Q (D + m) i (Nat.lt_of_lt_of_le hi (Nat.le_add_left m D)),
    co_hl K Q (D + m) (i + D) (by rw [Nat.add_comm i D]; exact Nat.add_lt_add_left hi D),
    heat_pair4, dist_add]

end HeatR

#print axioms HeatR.dist_add
#print axioms HeatR.heat_pair4
#print axioms HeatR.co_hl
#print axioms HeatR.dotD_heat
