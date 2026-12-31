/-
  lib/QNorm.lean — T46 shared library (G1619–G1621): the norm of R[x]/(G) (LibMonicQuot.qR, deg G = N + 1, N ≥ 1)
  as the determinant of the multiplication matrix.

    coeff_cmul     coordinates of c·Y are c·Y_i
    coeff_qsum     coordinates of a finite sum
    sum_delta      Σ_{k<m} f k · [i = k] = trunc f m i
    decomp_sum     X = Σ_{k≤N} X_k t^k
    lin            (A·X)_i = Σ_k (A·t^k)_i X_k
    MA A i k       (A·t^k)_i     (the matrix of multiplication by A)
    mat_mul        M_{AB} = M_A M_B   (entries i ≤ N)
    mat_c          M_c = c·I
    normQ A        det M_A;   norm_mul  N(AB) = N(A)N(B);   norm_c  N(c) = c^(N+1);   norm_one
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PhiProj
import lib.DetMul
import lib.DetScale

namespace LibQNorm
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibQMono LibSum LibSemi LibMat LibDet
  LibLegSum

variable {R : Type} (K : CRing R) (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1))

theorem coeff_cmul (c : R) (Y : TP R N) (i : Nat) :
    coeff K N ((qR K N g hg).mul (mono K N 0 c) Y) i = K.mul c (coeff K N Y i) := by
  have hs : Supp K (fun i => K.mul c (coeff K N Y i)) (N + 1) := fun i hi => by
    show K.mul c (coeff K N Y i) = K.zero; rw [supp_coeff K N Y i hi]; lib_ring
  rw [mul_char K N g hg _ _ hs (cong_pt K g (N + 1) (fun m => by
    rw [cv_ext K m _ (dl K c) _ (coeff K N Y) (coeff_mono K c (Nat.zero_le N)) (fun _ => rfl), cv_comm, cv_dl_r]
    generalize coeff K N Y m = a; lib_ring)), coeff_build_s K N hs]

theorem coeff_qsum {A : Type} (f : A → TP R N) (i : Nat) (hi : i ≤ N) :
    ∀ l : List A, coeff K N (sum (toSemi (qR K N g hg)) f l) i = sum (toSemi K) (fun a => coeff K N (f a) i) l
  | [] => coeff_build K N _ i hi
  | a :: l => by
    show coeff K N ((qR K N g hg).add (f a) (sum (toSemi (qR K N g hg)) f l)) i
      = K.add (coeff K N (f a) i) (sum (toSemi K) (fun a => coeff K N (f a) i) l)
    rw [coeff_qadd K N g hg _ _ i hi, coeff_qsum f i hi l]

theorem shN_dl1 (k i : Nat) (c : R) : shN K k (dl K c) i = K.mul c (shN K k (dl K K.one) i) := by
  cases Nat.lt_or_ge i k with
  | inl h => rw [shN_lo K k _ i h, shN_lo K k _ i h]; lib_ring
  | inr h =>
    obtain ⟨d, hd⟩ := le_split k i h
    rw [hd, shN_hi, shN_hi]
    cases d with
    | zero => show c = K.mul c K.one; lib_ring
    | succ d => show K.zero = K.mul c K.zero; lib_ring

theorem sum_delta (f : Nat → R) (i : Nat) : ∀ m,
    sum (toSemi K) (fun k => K.mul (f k) (shN K k (dl K K.one) i)) (rng m) = LibPhiProj.trunc K f m i
  | 0 => rfl
  | m + 1 => by
    rw [sum_rng_succ (toSemi K), sum_delta f i m]
    show K.add (LibPhiProj.trunc K f m i) (K.mul (f m) (shN K m (dl K K.one) i))
      = K.add (LibPhiProj.trunc K f m i) (shN K m (dl K (f m)) i)
    rw [shN_dl1 K m i (f m)]

/-- **Sum form of the decomposition.** -/
theorem decomp_sum (hN : 1 ≤ N) (X : TP R N) :
    X = sum (toSemi (qR K N g hg)) (fun k => (qR K N g hg).mul (mono K N 0 (coeff K N X k)) (pw (qR K N g hg) (tt K N) k)) (rng (N + 1)) :=
  tp_ext K N _ _ (fun i hi => by
    rw [coeff_qsum K N g hg _ i hi,
      sum_ext_mem (toSemi K) _ (fun k => K.mul (coeff K N X k) (shN K k (dl K K.one) i)) (rng (N + 1)) (fun k hk => by
        show coeff K N ((qR K N g hg).mul (mono K N 0 (coeff K N X k)) (pw (qR K N g hg) (tt K N) k)) i = _
        rw [coeff_cmul, tpowQ K N g hg hN k (Nat.le_of_lt_succ (LibBinom.mem_rng hk)),
          coeff_mono K K.one (Nat.le_of_lt_succ (LibBinom.mem_rng hk))]),
      sum_delta, LibPhiProj.trunc_lt K _ (N + 1) i (Nat.lt_succ_of_le hi)])

/-- **Linearity of multiplication in coordinates.** -/
theorem lin (hN : 1 ≤ N) (A X : TP R N) (i : Nat) (hi : i ≤ N) :
    coeff K N ((qR K N g hg).mul A X) i
      = sum (toSemi K) (fun k => K.mul (coeff K N ((qR K N g hg).mul A (pw (qR K N g hg) (tt K N) k)) i) (coeff K N X k)) (rng (N + 1)) := by
  have e := congrArg (fun Y => coeff K N ((qR K N g hg).mul A Y) i) (decomp_sum K N g hg hN X)
  refine e.trans ?_
  show coeff K N ((qR K N g hg).mul A (sum (toSemi (qR K N g hg)) _ (rng (N + 1)))) i = _
  rw [show (qR K N g hg).mul A (sum (toSemi (qR K N g hg)) (fun k => (qR K N g hg).mul (mono K N 0 (coeff K N X k)) (pw (qR K N g hg) (tt K N) k)) (rng (N + 1)))
      = sum (toSemi (qR K N g hg)) (fun k => (qR K N g hg).mul A ((qR K N g hg).mul (mono K N 0 (coeff K N X k)) (pw (qR K N g hg) (tt K N) k))) (rng (N + 1))
      from mul_sum (toSemi (qR K N g hg)) A _ _, coeff_qsum K N g hg _ i hi]
  apply sum_ext (toSemi K); intro k
  show coeff K N ((qR K N g hg).mul A ((qR K N g hg).mul (mono K N 0 (coeff K N X k)) (pw (qR K N g hg) (tt K N) k))) i = _
  rw [show (qR K N g hg).mul A ((qR K N g hg).mul (mono K N 0 (coeff K N X k)) (pw (qR K N g hg) (tt K N) k))
      = (qR K N g hg).mul (mono K N 0 (coeff K N X k)) ((qR K N g hg).mul A (pw (qR K N g hg) (tt K N) k)) by
        generalize mono K N 0 (coeff K N X k) = u; generalize pw (qR K N g hg) (tt K N) k = v; generalize A = w; lib_ring,
    coeff_cmul]
  generalize coeff K N X k = a; generalize coeff K N ((qR K N g hg).mul A (pw (qR K N g hg) (tt K N) k)) i = b; lib_ring

/-- the matrix of multiplication by A -/
def MA (A : TP R N) (i k : Nat) : R := coeff K N ((qR K N g hg).mul A (pw (qR K N g hg) (tt K N) k)) i

/-- **M_{AB} = M_A M_B.** -/
theorem mat_mul (hN : 1 ≤ N) (A B : TP R N) (i j : Nat) (hi : i ≤ N) :
    MA K N g hg ((qR K N g hg).mul A B) i j = mmul (toSemi K) (N + 1) (MA K N g hg A) (MA K N g hg B) i j := by
  show coeff K N ((qR K N g hg).mul ((qR K N g hg).mul A B) (pw (qR K N g hg) (tt K N) j)) i = _
  rw [(qR K N g hg).mul_assoc, lin K N g hg hN A _ i hi]
  rfl

theorem shN_dl_ind (i j : Nat) : shN K j (dl K K.one) i = idM K i j := by
  show _ = indK (toSemi K) (decide (i = j))
  cases Nat.lt_or_ge i j with
  | inl h =>
    rw [shN_lo K j _ i h, decide_eq_false (fun (e : i = j) => Nat.lt_irrefl j (e ▸ h))]; rfl
  | inr h =>
    obtain ⟨d, hd⟩ := le_split j i h
    rw [hd, shN_hi]
    cases d with
    | zero => rw [Nat.zero_add, decide_eq_true rfl]; rfl
    | succ d =>
      rw [decide_eq_false (fun e => by
        have : d + 1 + j ≤ j := Nat.le_of_eq e
        exact Nat.not_succ_le_self j (Nat.le_trans (by rw [show d + 1 + j = j + 1 + d by lib_nat]; exact Nat.le_add_right _ _) this))]
      rfl

/-- **M_c = c·I.** -/
theorem mat_c (hN : 1 ≤ N) (c : R) (i j : Nat) (hj : j ≤ N) : MA K N g hg (mono K N 0 c) i j = K.mul c (idM K i j) := by
  show coeff K N ((qR K N g hg).mul (mono K N 0 c) (pw (qR K N g hg) (tt K N) j)) i = _
  rw [coeff_cmul, tpowQ K N g hg hN j hj, coeff_mono K K.one hj, shN_dl_ind]

/-- the norm N(A) = det M_A -/
def normQ (A : TP R N) : R := det K (N + 1) (MA K N g hg A)

/-- **The norm is multiplicative.** -/
theorem norm_mul (hN : 1 ≤ N) (A B : TP R N) :
    normQ K N g hg ((qR K N g hg).mul A B) = K.mul (normQ K N g hg A) (normQ K N g hg B) := by
  unfold normQ
  rw [det_ext K (N + 1) _ _ (fun i j hi _ => mat_mul K N g hg hN A B i j (Nat.le_of_lt_succ hi))]
  exact LibDetMul.det_mul K (N + 1) _ _

/-- **N(c) = c^(N+1).** -/
theorem norm_c (hN : 1 ≤ N) (c : R) : normQ K N g hg (mono K N 0 c) = pw K c (N + 1) := by
  unfold normQ
  rw [det_ext K (N + 1) _ (fun i j => K.mul c (idM K i j)) (fun i j _ hj => mat_c K N g hg hN c i j (Nat.le_of_lt_succ hj)),
    LibDetScale.det_smul K c (N + 1) (idM K), det_ident]
  generalize pw K c (N + 1) = a; lib_ring

theorem norm_one (hN : 1 ≤ N) : normQ K N g hg (qR K N g hg).one = K.one := by
  rw [show (qR K N g hg).one = mono K N 0 K.one from rfl, norm_c K N g hg hN]; exact LibFermat.pw_one K _

end LibQNorm

#print axioms LibQNorm.decomp_sum
#print axioms LibQNorm.lin
#print axioms LibQNorm.mat_mul
#print axioms LibQNorm.norm_mul
#print axioms LibQNorm.norm_c
#print axioms LibQNorm.norm_one

#print axioms LibQNorm.coeff_cmul
#print axioms LibQNorm.coeff_qsum
#print axioms LibQNorm.shN_dl1
#print axioms LibQNorm.sum_delta
#print axioms LibQNorm.shN_dl_ind
#print axioms LibQNorm.mat_c
