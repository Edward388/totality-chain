/-
  lib/Gamma0Coset.lean — T46 shared library: right cosets Gamma_0(N) M (lib/Gamma0) by the bottom row.
  Two matrices of determinant 1 lie in the same right coset (M adj R ∈ Gamma_0(N)) exactly when
  N | c_M d_R − d_M c_R, i.e. when their bottom rows agree in P^1(R/N).
    coset_iff                 G0 (M adj R) ↔ N | c_M d_R − d_M c_R   (det M = det R = 1)
    coset_refl/symm/trans     the coset relation is an equivalence relation on det-1 matrices
    rep_e21, rep_s            d_M u ≡ 1 ⇒ M ~ [[1, 0], [c_M u, 1]];  c_M u ≡ 1 ⇒ M ~ [[0, −1], [1, d_M u]]
    rep_distinct, rep_s_distinct
                              over ℤ: [[1, 0], [j, 1]] (0 ≤ j < n) are pairwise inequivalent, and inequivalent to
                              S when n ≥ 2 (the n + 1 cosets of Gamma_0(p))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Gamma0

namespace LibGamma0Coset
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibGamma0

section gen
variable {R : Type} (K : CRing R) (N : R)

/-- Same right coset of Gamma_0(N). -/
def Rel (M R' : M2 R) : Prop := G0 K N (mmul K M (adj2 K R'))

theorem det_one_mul {M R' : M2 R} (hM : det2 K M = K.one) (hR : det2 K R' = K.one) :
    det2 K (mmul K M (adj2 K R')) = K.one := by
  rw [det_mul, det_adj, hM, hR]; lib_ring

/-- **Coset criterion** by the bottom rows. -/
theorem coset_iff {M R' : M2 R} (hM : det2 K M = K.one) (hR : det2 K R' = K.one) :
    Rel K N M R' ↔ dv K N (K.add (K.mul M.m10 R'.m11) (K.neg (K.mul M.m11 R'.m10))) :=
  ⟨fun h => by
    obtain ⟨k, hk⟩ := h.2
    exact ⟨k, by rw [← hk]; show _ = K.add (K.mul M.m10 R'.m11) (K.mul M.m11 (K.neg R'.m10)); lib_ring⟩,
   fun h => by
    obtain ⟨k, hk⟩ := h
    exact ⟨det_one_mul K hM hR, k, by rw [← hk]; show K.add (K.mul M.m10 R'.m11) (K.mul M.m11 (K.neg R'.m10)) = _; lib_ring⟩⟩

theorem adj_mul : ∀ P Q : M2 R, adj2 K (mmul K P Q) = mmul K (adj2 K Q) (adj2 K P)
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩ => by apply m2_ext <;> (simp only [adj2, mmul]; lib_ring)

theorem adj_adj : ∀ P : M2 R, adj2 K (adj2 K P) = P
  | ⟨a, b, c, d⟩ => m2_ext rfl (show K.neg (K.neg b) = b by lib_ring) (show K.neg (K.neg c) = c by lib_ring) rfl

theorem adj_mul_self : ∀ P : M2 R, det2 K P = K.one → mmul K (adj2 K P) P = id2 K
  | ⟨a, b, c, d⟩, h => by
    have h' : K.add (K.mul a d) (K.neg (K.mul b c)) = K.one := h
    apply m2_ext
    · show K.add (K.mul d a) (K.mul (K.neg b) c) = K.one
      rw [← h']; lib_ring
    · show K.add (K.mul d b) (K.mul (K.neg b) d) = K.zero
      lib_ring
    · show K.add (K.mul (K.neg c) a) (K.mul a c) = K.zero
      lib_ring
    · show K.add (K.mul (K.neg c) b) (K.mul a d) = K.one
      rw [← h']; lib_ring

theorem coset_refl {M : M2 R} (hM : det2 K M = K.one) : Rel K N M M := by
  unfold Rel
  have : mmul K M (adj2 K M) = id2 K := by
    rw [mul_adj]; show (⟨_, _, _, _⟩ : M2 R) = ⟨_, _, _, _⟩; rw [hM]
  rw [this]; exact g0_one K N

theorem coset_symm {M R' : M2 R} (h : Rel K N M R') : Rel K N R' M := by
  unfold Rel at *
  have e : mmul K R' (adj2 K M) = adj2 K (mmul K M (adj2 K R')) := by rw [adj_mul, adj_adj]
  rw [e]; exact g0_adj K N h

theorem coset_trans {M P Q : M2 R} (hP : det2 K P = K.one) (h1 : Rel K N M P) (h2 : Rel K N P Q) :
    Rel K N M Q := by
  unfold Rel at *
  have e : mmul K (mmul K M (adj2 K P)) (mmul K P (adj2 K Q)) = mmul K M (adj2 K Q) := by
    rw [mmul_assoc, ← mmul_assoc K (adj2 K P), adj_mul_self K P hP, id_mul]
  rw [← e]; exact g0_mul K N h1 h2

/-- If d is invertible mod N, M lies in the coset of [[1, 0], [c u, 1]]. -/
theorem rep_e21 {M : M2 R} (hM : det2 K M = K.one) (u t : R)
    (hu : K.mul M.m11 u = K.add K.one (K.mul N t)) : Rel K N M (e21 K (K.mul M.m10 u)) := by
  refine (coset_iff K N hM (det_e21 K _)).2 ⟨K.neg (K.mul M.m10 t), ?_⟩
  show K.add (K.mul M.m10 K.one) (K.neg (K.mul M.m11 (K.mul M.m10 u))) = _
  calc _ = K.add (K.mul M.m10 K.one) (K.neg (K.mul M.m10 (K.mul M.m11 u))) := by lib_ring
    _ = _ := by rw [hu]; lib_ring

def sR (x : R) : M2 R := ⟨K.zero, K.neg K.one, K.one, x⟩

theorem det_sR (x : R) : det2 K (sR K x) = K.one := by
  simp only [LibHamSplit.det2, sR]; lib_ring

/-- If c is invertible mod N, M lies in the coset of [[0, −1], [1, d u]]. -/
theorem rep_s {M : M2 R} (hM : det2 K M = K.one) (u t : R)
    (hu : K.mul M.m10 u = K.add K.one (K.mul N t)) : Rel K N M (sR K (K.mul M.m11 u)) := by
  refine (coset_iff K N hM (det_sR K _)).2 ⟨K.mul M.m11 t, ?_⟩
  show K.add (K.mul M.m10 (K.mul M.m11 u)) (K.neg (K.mul M.m11 K.one)) = _
  calc _ = K.add (K.mul M.m11 (K.mul M.m10 u)) (K.neg (K.mul M.m11 K.one)) := by lib_ring
    _ = _ := by rw [hu]; lib_ring
end gen

section int
abbrev Z : CRing Int := LibInt.intR

theorem small_mult (n D : Nat) (k : Int) (h : (D : Int) = Z.mul (n : Int) k) (hD : D < n) : D = 0 := by
  have e : D = n * k.natAbs := by
    calc D = ((D : Int)).natAbs := (Int.natAbs_natCast D).symm
      _ = (Z.mul (n : Int) k).natAbs := by rw [h]
      _ = (n : Int).natAbs * k.natAbs := LibNormPiA.natAbs_mul _ _
      _ = n * k.natAbs := by rw [Int.natAbs_natCast]
  cases hk : k.natAbs with
  | zero => rw [e, hk]; rfl
  | succ m =>
    rw [e, hk] at hD
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left n (n * m)) hD) (Nat.lt_irrefl n)

theorem diff_zero (n a b : Nat) (ha : a < n) (hb : b < n)
    (h : dv Z (n : Int) (Z.add (a : Int) (Z.neg (b : Int)))) : a = b := by
  obtain ⟨k, hk⟩ := h
  cases Nat.le_total a b with
  | inl hab =>
    obtain ⟨D, hD⟩ := Nat.le.dest hab
    have e : (D : Int) = Z.mul (n : Int) (Z.neg k) := by
      have c : ((a + D : Nat) : Int) = Z.add (a : Int) (D : Int) := Int.natCast_add a D
      rw [hD] at c
      rw [c] at hk
      calc (D : Int) = Z.neg (Z.add (a : Int) (Z.neg (Z.add (a : Int) (D : Int)))) := by lib_ring
        _ = _ := by rw [hk]; lib_ring
    have hD0 : D = 0 := small_mult n D _ e (Nat.lt_of_le_of_lt (hD ▸ Nat.le_add_left D a) hb)
    rw [← hD, hD0]; rfl
  | inr hba =>
    obtain ⟨D, hD⟩ := Nat.le.dest hba
    have e : (D : Int) = Z.mul (n : Int) k := by
      have c : ((b + D : Nat) : Int) = Z.add (b : Int) (D : Int) := Int.natCast_add b D
      rw [hD] at c
      rw [c] at hk
      calc (D : Int) = Z.add (Z.add (b : Int) (D : Int)) (Z.neg (b : Int)) := by lib_ring
        _ = _ := hk
    have hD0 : D = 0 := small_mult n D _ e (Nat.lt_of_le_of_lt (hD ▸ Nat.le_add_left D b) ha)
    rw [← hD, hD0]; rfl

/-- **Distinct representatives** [[1, 0], [j, 1]], 0 ≤ j < n, of Gamma_0(n)-cosets. -/
theorem rep_distinct (n a b : Nat) (ha : a < n) (hb : b < n)
    (h : Rel Z (n : Int) (e21 Z (a : Int)) (e21 Z (b : Int))) : a = b := by
  refine diff_zero n a b ha hb ?_
  obtain ⟨k, hk⟩ := ((coset_iff Z (n : Int) (det_e21 Z _) (det_e21 Z _)).1 h)
  exact ⟨k, by rw [← hk]; show _ = Z.add (Z.mul (a : Int) Z.one) (Z.neg (Z.mul Z.one (b : Int))); lib_ring⟩

/-- S is not in the coset of any [[1, 0], [j, 1]] when n ≥ 2. -/
theorem rep_s_distinct (n : Nat) (hn : 2 ≤ n) (j : Int)
    (h : Rel Z (n : Int) (sR Z Z.zero) (e21 Z j)) : False := by
  obtain ⟨k, hk⟩ := ((coset_iff Z (n : Int) (det_sR Z _) (det_e21 Z _)).1 h)
  have e : ((1 : Nat) : Int) = Z.mul (n : Int) k := by
    rw [← hk]; show Z.one = Z.add (Z.mul Z.one Z.one) (Z.neg (Z.mul Z.zero j)); lib_ring
  have h1 : 1 = n * k.natAbs := by
    calc 1 = (((1 : Nat) : Int)).natAbs := rfl
      _ = (Z.mul (n : Int) k).natAbs := by rw [e]
      _ = (n : Int).natAbs * k.natAbs := LibNormPiA.natAbs_mul _ _
      _ = n * k.natAbs := by rw [Int.natAbs_natCast]
  have := LibSL2Z.nat_mul_one n k.natAbs h1.symm
  rw [this] at hn
  exact absurd hn (by decide)
end int

end LibGamma0Coset

#print axioms LibGamma0Coset.det_one_mul
#print axioms LibGamma0Coset.coset_iff
#print axioms LibGamma0Coset.adj_mul
#print axioms LibGamma0Coset.adj_adj
#print axioms LibGamma0Coset.adj_mul_self
#print axioms LibGamma0Coset.coset_refl
#print axioms LibGamma0Coset.coset_symm
#print axioms LibGamma0Coset.coset_trans
#print axioms LibGamma0Coset.rep_e21
#print axioms LibGamma0Coset.det_sR
#print axioms LibGamma0Coset.rep_s
#print axioms LibGamma0Coset.small_mult
#print axioms LibGamma0Coset.diff_zero
#print axioms LibGamma0Coset.rep_distinct
#print axioms LibGamma0Coset.rep_s_distinct
