/-
  ym/GramChi — T45, G35b (final identity): for unit quaternions g, h (pairs over an ordered field),
    χ_n(2 x·y) = Σ_{k,j ≤ n} w_{jk} (Re M_{kj}(g) Re M_{kj}(h) + Im M_{kj}(g) Im M_{kj}(h)),  w_{jk} = C(n,j)/C(n,k) > 0,
  where M = Mat(toM2 ·) is the degree-n representation matrix and x, y are the quaternion coordinates: the SU(2)
  character kernel χ_n(g h†) is a Gram kernel with nonnegative weights, for every n. Lean 4 core only, no axioms.
-/
import ym.SUTrace
import ym.ConjMat

namespace GramChi

open DetChain LibRing LibSum Homog HomogId HomogT MatTrace CxPair YMChain

variable {R : Type} (K : CRing R) (O : ORing K) (F : OField.OF K O)

abbrev CK := CxRing.ring K

theorem C_pos : ∀ n k, k < n + 1 → 1 ≤ LibBinom.C n k
  | _, 0, _ => by rw [LibBinom.C_zero_right]; exact Nat.le_refl 1
  | 0, k + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero k)
  | n + 1, k + 1, h => by
    rw [LibBinom.pascal]
    exact Nat.le_trans (C_pos n k (Nat.lt_of_succ_lt_succ h)) (Nat.le_add_right _ _)

theorem castC_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n k : Nat) (hk : k < n + 1) :
    castN K (LibBinom.C n k) ≠ K.zero := by
  have h := C_pos n k hk
  obtain ⟨j, e⟩ : ∃ j, LibBinom.C n k = j + 1 := by
    cases hc : LibBinom.C n k with
    | zero => rw [hc] at h; exact absurd h (Nat.not_succ_le_zero 0)
    | succ j => exact ⟨j, rfl⟩
  rw [e]; exact IdThmR.cN_pos K O h1 h10 j

/-- weight w_{jk} = C(n,j)/C(n,k) -/
def w (n j k : Nat) : R := K.mul (castN K (LibBinom.C n j)) (F.inv (castN K (LibBinom.C n k)))

/-- transpose entries: Mat(Aᵀ)_{jk} = w_{jk} · Mat(A)_{kj} -/
theorem tr_entry (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) (A : M2 (Cx R)) (j k : Nat)
    (hj : j < n + 1) (hk : k < n + 1) :
    Mat (CK K) (tr2 A) n j k = cmul K (w K O F n j k, K.zero) (Mat (CK K) A n k j) := by
  have hI := IdThmC.idThm_C K O h1 h10 n
  have t := mat_tr (CK K) n _ hI A k j hk hj
  rw [Fischer.castN_cx, Fischer.castN_cx] at t
  have hi := F.mul_inv _ (castC_ne K O h1 h10 n k hk)
  unfold w
  generalize Mat (CK K) (tr2 A) n j k = MT at t ⊢
  generalize Mat (CK K) A n k j = MA at t ⊢
  generalize castN K (LibBinom.C n k) = a at t hi ⊢
  generalize castN K (LibBinom.C n j) = b at t ⊢
  generalize F.inv a = ι at hi ⊢
  have t1 := congrArg Prod.fst t
  have t2 := congrArg Prod.snd t
  change (cmul K (b, K.zero) MA).1 = (cmul K (a, K.zero) MT).1 at t1
  change (cmul K (b, K.zero) MA).2 = (cmul K (a, K.zero) MT).2 at t2
  dsimp only [cmul] at t1 t2
  have r1 : MT.1 = K.mul ι (K.add (K.mul a MT.1) (K.neg (K.mul K.zero MT.2))) := by
    have : MT.1 = K.mul (K.mul a ι) MT.1 := by rw [hi, K.one_mul]
    exact this.trans (by lib_ring)
  have r2 : MT.2 = K.mul ι (K.add (K.mul a MT.2) (K.mul K.zero MT.1)) := by
    have : MT.2 = K.mul (K.mul a ι) MT.2 := by rw [hi, K.one_mul]
    exact this.trans (by lib_ring)
  rw [← t1] at r1; rw [← t2] at r2
  show MT = (K.add (K.mul (K.mul b ι) MA.1) (K.neg (K.mul K.zero MA.2)), K.add (K.mul (K.mul b ι) MA.2) (K.mul K.zero MA.1))
  have eT : MT = (MT.1, MT.2) := rfl
  rw [eT, r1, r2]
  congr 1 <;> lib_ring

theorem snrm_dag (h : SU R) : snrm K (sdag K h) = snrm K h := by
  unfold snrm sdag nrm; dsimp only [cconj, cneg]; lib_ring

/-- the Gram sum -/
def gsum (n : Nat) (g h : SU R) : R :=
  sum (toSemi K) (fun k => sum (toSemi K) (fun j => K.mul (w K O F n j k)
    (K.add (K.mul (Mat (CK K) (SUM2.toM2 K g) n k j).1 (Mat (CK K) (SUM2.toM2 K h) n k j).1)
           (K.mul (Mat (CK K) (SUM2.toM2 K g) n k j).2 (Mat (CK K) (SUM2.toM2 K h) n k j).2))) (rng (n + 1))) (rng (n + 1))

/-- **χ_n(g h†) is a Gram kernel**: χ_n(2 x·y) = Σ_{k,j} w_{jk} (Re M_{kj}(g) Re M_{kj}(h) + Im M_{kj}(g) Im M_{kj}(h)). -/
theorem gram_chi (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (g h : SU R) (hg : snrm K g = K.one)
    (hh : snrm K h = K.one) (n : Nat) :
    ChiBound.c K (K.add (ChiGram.dot4 K (q4 g) (q4 h)) (ChiGram.dot4 K (q4 g) (q4 h))) n = gsum K O F n g h := by
  have hu : snrm K (smul K g (sdag K h)) = K.one := by rw [snrm_mul, snrm_dag, hg, hh, K.one_mul]
  have tS := SUTrace.T_SU K O F h1 h10 (smul K g (sdag K h)) hu n
  rw [tr_dot] at tS
  have c1 := congrArg Prod.fst tS
  dsimp only at c1
  rw [← c1, SUM2.toM2_mul, T_comp (CK K) n _ (IdThmC.idThm_C K O h1 h10 n), SUM2.toM2_dag, Fischer.re_sum]
  unfold gsum
  apply sum_ext_mem; intro k hk
  rw [Fischer.re_sum]
  apply sum_ext_mem; intro j hj
  have hm := ConjMat.hom_Mat (CK K) (ConjMat.conj_hom K) (tr2 (SUM2.toM2 K h)) n j k
  have e1 : Mat (CK K) (SUM2.conjM K (tr2 (SUM2.toM2 K h))) n j k = cconj K (Mat (CK K) (tr2 (SUM2.toM2 K h)) n j k) :=
    hm.symm
  show (cmul K (Mat (CK K) (SUM2.conjM K (tr2 (SUM2.toM2 K h))) n j k) (Mat (CK K) (SUM2.toM2 K g) n k j)).1 = _
  rw [e1, tr_entry K O F h1 h10 n _ j k (LibBinom.mem_rng hj) (LibBinom.mem_rng hk)]
  generalize Mat (CK K) (SUM2.toM2 K h) n k j = Mh
  generalize Mat (CK K) (SUM2.toM2 K g) n k j = Mg
  dsimp only [cmul, cconj]; lib_ring

end GramChi

#print axioms GramChi.C_pos
#print axioms GramChi.tr_entry
#print axioms GramChi.gram_chi
