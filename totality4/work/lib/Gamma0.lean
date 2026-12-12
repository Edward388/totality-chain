/-
  lib/Gamma0.lean — T46 shared library: congruence subgroups of level N over any commutative ring
  (M2, mmul, det2 of lib/HamSplit; adj2 of lib/HamSL2; e12, id2 of lib/SL2Elem). Divisibility by N is
  "∃ k, x = N k", congruence is "∃ k, x = y + N k".
    G0, g0_one, g0_mul, g0_adj, g0_e12, g0_negI   Gamma_0(N) = {det 1, N | c} is closed under I, products, adj, T^t, −I
    g0_d_mul, g0_ad, g0_adj_d                     the map M ↦ d mod N is multiplicative on Gamma_0(N), a d ≡ 1 (nebentypus)
    G1, g1_mul, g1_adj, g1_a                      Gamma_1(N) = {M ∈ Gamma_0(N), d ≡ 1} is closed; it forces a ≡ 1
    Gam, gam_mul, gam_adj, gam_conj               Gamma(N) = {M ≡ I mod N, det 1} is closed and normal in SL_2
    gam_g1, g1_g0                                 Gamma(N) ⊆ Gamma_1(N) ⊆ Gamma_0(N)
    act_mul, j_cocycle, g0_j, g0_line             homogeneous action, automorphy factor j(M, (z, w)) = c z + d w with
                                                  j(PQ, v) = j(P, Qv); on Gamma_0(N), j ≡ d w and N | w is preserved
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SL2ZInv

namespace LibGamma0
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem

variable {R : Type} (K : CRing R) (N : R)

def dv (x : R) : Prop := ∃ k, x = K.mul N k
def cong (x y : R) : Prop := ∃ k, x = K.add y (K.mul N k)

def G0 (M : M2 R) : Prop := LibHamSplit.det2 K M = K.one ∧ dv K N M.m10
def G1 (M : M2 R) : Prop := G0 K N M ∧ cong K N M.m11 K.one
def Gam (M : M2 R) : Prop :=
  LibHamSplit.det2 K M = K.one ∧ cong K N M.m00 K.one ∧ dv K N M.m01 ∧ dv K N M.m10 ∧ cong K N M.m11 K.one

def negI : M2 R := ⟨K.neg K.one, K.zero, K.zero, K.neg K.one⟩

theorem det_adj : ∀ P : M2 R, LibHamSplit.det2 K (adj2 K P) = LibHamSplit.det2 K P
  | ⟨_, _, _, _⟩ => by simp only [LibHamSplit.det2, adj2]; lib_ring

theorem g0_one : G0 K N (id2 K) :=
  ⟨by simp only [LibHamSplit.det2, id2]; lib_ring, K.zero, by simp only [id2]; lib_ring⟩

theorem g0_mul {P Q : M2 R} (hP : G0 K N P) (hQ : G0 K N Q) : G0 K N (mmul K P Q) := by
  obtain ⟨dP, k1, h1⟩ := hP
  obtain ⟨dQ, k2, h2⟩ := hQ
  refine ⟨by rw [det_mul, dP, dQ]; lib_ring, K.add (K.mul k1 Q.m00) (K.mul P.m11 k2), ?_⟩
  show K.add (K.mul P.m10 Q.m00) (K.mul P.m11 Q.m10) = _
  rw [h1, h2]; lib_ring

theorem g0_adj {M : M2 R} (h : G0 K N M) : G0 K N (adj2 K M) := by
  obtain ⟨d, k, hk⟩ := h
  refine ⟨by rw [det_adj]; exact d, K.neg k, ?_⟩
  show K.neg M.m10 = _
  rw [hk]; lib_ring

theorem g0_e12 (t : R) : G0 K N (e12 K t) :=
  ⟨det_e12 K t, K.zero, by simp only [e12]; lib_ring⟩

theorem g0_negI : G0 K N (negI K) :=
  ⟨by simp only [LibHamSplit.det2, negI]; lib_ring, K.zero, by simp only [negI]; lib_ring⟩

/-- **Nebentypus multiplicativity**: on Gamma_0(N), d(PQ) ≡ d(P) d(Q) mod N. -/
theorem g0_d_mul {P : M2 R} (Q : M2 R) (hP : G0 K N P) :
    cong K N (mmul K P Q).m11 (K.mul P.m11 Q.m11) := by
  obtain ⟨_, k1, h1⟩ := hP
  refine ⟨K.mul k1 Q.m01, ?_⟩
  show K.add (K.mul P.m10 Q.m01) (K.mul P.m11 Q.m11) = _
  rw [h1]; lib_ring

theorem g0_ad {M : M2 R} (h : G0 K N M) : cong K N (K.mul M.m00 M.m11) K.one := by
  obtain ⟨d, k, hk⟩ := h
  have d' : K.add (K.mul M.m00 M.m11) (K.neg (K.mul M.m01 M.m10)) = K.one := d
  refine ⟨K.mul M.m01 k, ?_⟩
  rw [← d', hk]; lib_ring

/-- The d-entry of adj M is a, the inverse of d mod N. -/
theorem g0_adj_d {M : M2 R} (h : G0 K N M) : cong K N (K.mul M.m11 (adj2 K M).m11) K.one := by
  obtain ⟨k, hk⟩ := g0_ad K N h
  exact ⟨k, by show K.mul M.m11 M.m00 = _; rw [← hk]; lib_ring⟩

theorem g1_a {M : M2 R} (h : G1 K N M) : cong K N M.m00 K.one := by
  obtain ⟨⟨d, k, hk⟩, v, hv⟩ := h
  have d' : K.add (K.mul M.m00 M.m11) (K.neg (K.mul M.m01 M.m10)) = K.one := d
  refine ⟨K.add (K.mul M.m01 k) (K.neg (K.mul M.m00 v)), ?_⟩
  rw [← d', hk, hv]; lib_ring

theorem g1_mul {P Q : M2 R} (hP : G1 K N P) (hQ : G1 K N Q) : G1 K N (mmul K P Q) := by
  refine ⟨g0_mul K N hP.1 hQ.1, ?_⟩
  obtain ⟨⟨_, k1, h1⟩, u, hu⟩ := hP
  obtain ⟨_, v, hv⟩ := hQ
  refine ⟨K.add (K.add (K.mul k1 Q.m01) (K.add u v)) (K.mul N (K.mul u v)), ?_⟩
  show K.add (K.mul P.m10 Q.m01) (K.mul P.m11 Q.m11) = _
  rw [h1, hu, hv]; lib_ring

theorem g1_adj {M : M2 R} (h : G1 K N M) : G1 K N (adj2 K M) :=
  ⟨g0_adj K N h.1, g1_a K N h⟩

theorem g1_g0 {M : M2 R} (h : G1 K N M) : G0 K N M := h.1

theorem gam_g1 {M : M2 R} (h : Gam K N M) : G1 K N M :=
  ⟨⟨h.1, h.2.2.2.1⟩, h.2.2.2.2⟩

theorem gam_mul {P Q : M2 R} (hP : Gam K N P) (hQ : Gam K N Q) : Gam K N (mmul K P Q) := by
  obtain ⟨dP, ⟨x1, ha1⟩, ⟨y1, hb1⟩, ⟨z1, hc1⟩, ⟨w1, hd1⟩⟩ := hP
  obtain ⟨dQ, ⟨x2, ha2⟩, ⟨y2, hb2⟩, ⟨z2, hc2⟩, ⟨w2, hd2⟩⟩ := hQ
  refine ⟨by rw [det_mul, dP, dQ]; lib_ring,
    ⟨K.add (K.add x1 x2) (K.mul N (K.add (K.mul x1 x2) (K.mul y1 z2))), ?_⟩,
    ⟨K.add (K.add y1 y2) (K.mul N (K.add (K.mul x1 y2) (K.mul y1 w2))), ?_⟩,
    ⟨K.add (K.add z1 z2) (K.mul N (K.add (K.mul z1 x2) (K.mul w1 z2))), ?_⟩,
    ⟨K.add (K.add w1 w2) (K.mul N (K.add (K.mul z1 y2) (K.mul w1 w2))), ?_⟩⟩
  · show K.add (K.mul P.m00 Q.m00) (K.mul P.m01 Q.m10) = _
    rw [ha1, hb1, ha2, hc2]; lib_ring
  · show K.add (K.mul P.m00 Q.m01) (K.mul P.m01 Q.m11) = _
    rw [ha1, hb1, hb2, hd2]; lib_ring
  · show K.add (K.mul P.m10 Q.m00) (K.mul P.m11 Q.m10) = _
    rw [hc1, hd1, ha2, hc2]; lib_ring
  · show K.add (K.mul P.m10 Q.m01) (K.mul P.m11 Q.m11) = _
    rw [hc1, hd1, hb2, hd2]; lib_ring

theorem gam_adj {M : M2 R} (h : Gam K N M) : Gam K N (adj2 K M) := by
  obtain ⟨d, ha, ⟨y, hb⟩, ⟨z, hc⟩, hd⟩ := h
  refine ⟨by rw [det_adj]; exact d, hd, ⟨K.neg y, ?_⟩, ⟨K.neg z, ?_⟩, ha⟩
  · show K.neg M.m01 = _
    rw [hb]; lib_ring
  · show K.neg M.m10 = _
    rw [hc]; lib_ring

/-- **Gamma(N) is normal**: P M P⁻¹ ∈ Gamma(N) for det P = 1 (P⁻¹ = adj P). -/
theorem gam_conj (P : M2 R) (hP : LibHamSplit.det2 K P = K.one) {M : M2 R} (h : Gam K N M) :
    Gam K N (mmul K (mmul K P M) (adj2 K P)) := by
  obtain ⟨dM, ⟨x, ha⟩, ⟨y, hb⟩, ⟨z, hc⟩, ⟨w, hd⟩⟩ := h
  have hP' : K.add (K.mul P.m00 P.m11) (K.neg (K.mul P.m01 P.m10)) = K.one := hP
  refine ⟨by rw [det_mul, det_mul, det_adj, hP, dM]; lib_ring,
    ⟨K.add (K.mul (K.add (K.mul P.m00 x) (K.mul P.m01 z)) P.m11)
      (K.neg (K.mul (K.add (K.mul P.m00 y) (K.mul P.m01 w)) P.m10)), ?_⟩,
    ⟨K.add (K.neg (K.mul (K.add (K.mul P.m00 x) (K.mul P.m01 z)) P.m01))
      (K.mul (K.add (K.mul P.m00 y) (K.mul P.m01 w)) P.m00), ?_⟩,
    ⟨K.add (K.mul (K.add (K.mul P.m10 x) (K.mul P.m11 z)) P.m11)
      (K.neg (K.mul (K.add (K.mul P.m10 y) (K.mul P.m11 w)) P.m10)), ?_⟩,
    ⟨K.add (K.neg (K.mul (K.add (K.mul P.m10 x) (K.mul P.m11 z)) P.m01))
      (K.mul (K.add (K.mul P.m10 y) (K.mul P.m11 w)) P.m00), ?_⟩⟩
  · show K.add (K.mul (K.add (K.mul P.m00 M.m00) (K.mul P.m01 M.m10)) P.m11)
      (K.mul (K.add (K.mul P.m00 M.m01) (K.mul P.m01 M.m11)) (K.neg P.m10)) = _
    rw [ha, hb, hc, hd]
    calc _ = K.add (K.add (K.mul P.m00 P.m11) (K.neg (K.mul P.m01 P.m10)))
          (K.mul N (K.add (K.mul (K.add (K.mul P.m00 x) (K.mul P.m01 z)) P.m11)
            (K.neg (K.mul (K.add (K.mul P.m00 y) (K.mul P.m01 w)) P.m10)))) := by lib_ring
      _ = _ := by rw [hP']
  · show K.add (K.mul (K.add (K.mul P.m00 M.m00) (K.mul P.m01 M.m10)) (K.neg P.m01))
      (K.mul (K.add (K.mul P.m00 M.m01) (K.mul P.m01 M.m11)) P.m00) = _
    rw [ha, hb, hc, hd]; lib_ring
  · show K.add (K.mul (K.add (K.mul P.m10 M.m00) (K.mul P.m11 M.m10)) P.m11)
      (K.mul (K.add (K.mul P.m10 M.m01) (K.mul P.m11 M.m11)) (K.neg P.m10)) = _
    rw [ha, hb, hc, hd]; lib_ring
  · show K.add (K.mul (K.add (K.mul P.m10 M.m00) (K.mul P.m11 M.m10)) (K.neg P.m01))
      (K.mul (K.add (K.mul P.m10 M.m01) (K.mul P.m11 M.m11)) P.m00) = _
    rw [ha, hb, hc, hd]
    calc _ = K.add (K.add (K.mul P.m00 P.m11) (K.neg (K.mul P.m01 P.m10)))
          (K.mul N (K.add (K.neg (K.mul (K.add (K.mul P.m10 x) (K.mul P.m11 z)) P.m01))
            (K.mul (K.add (K.mul P.m10 y) (K.mul P.m11 w)) P.m00))) := by lib_ring
      _ = _ := by rw [hP']

/-- Homogeneous action (z, w) ↦ (a z + b w, c z + d w). -/
def act (M : M2 R) (v : R × R) : R × R :=
  (K.add (K.mul M.m00 v.1) (K.mul M.m01 v.2), K.add (K.mul M.m10 v.1) (K.mul M.m11 v.2))

/-- Automorphy factor j(M, (z, w)) = c z + d w. -/
def jf (M : M2 R) (v : R × R) : R := (act K M v).2

theorem act_mul (P Q : M2 R) (v : R × R) : act K (mmul K P Q) v = act K P (act K Q v) := by
  have e1 : (act K (mmul K P Q) v).1 = (act K P (act K Q v)).1 := by simp only [act, mmul]; lib_ring
  have e2 : (act K (mmul K P Q) v).2 = (act K P (act K Q v)).2 := by simp only [act, mmul]; lib_ring
  exact Prod.ext e1 e2

/-- **Cocycle**: j(PQ, v) = j(P, Qv). -/
theorem j_cocycle (P Q : M2 R) (v : R × R) : jf K (mmul K P Q) v = jf K P (act K Q v) := by
  unfold jf; rw [act_mul]

/-- On Gamma_0(N), j(M, (z, w)) ≡ d w mod N. -/
theorem g0_j {M : M2 R} (h : G0 K N M) (v : R × R) : cong K N (jf K M v) (K.mul M.m11 v.2) := by
  obtain ⟨_, k, hk⟩ := h
  refine ⟨K.mul k v.1, ?_⟩
  show K.add (K.mul M.m10 v.1) (K.mul M.m11 v.2) = _
  rw [hk]; lib_ring

/-- Gamma_0(N) preserves {(z, w) : N | w}. -/
theorem g0_line {M : M2 R} (h : G0 K N M) (v : R × R) (hv : dv K N v.2) : dv K N (act K M v).2 := by
  obtain ⟨_, k, hk⟩ := h
  obtain ⟨m, hm⟩ := hv
  refine ⟨K.add (K.mul k v.1) (K.mul M.m11 m), ?_⟩
  show K.add (K.mul M.m10 v.1) (K.mul M.m11 v.2) = _
  rw [hk, hm]; lib_ring

end LibGamma0

#print axioms LibGamma0.det_adj
#print axioms LibGamma0.g0_one
#print axioms LibGamma0.g0_mul
#print axioms LibGamma0.g0_adj
#print axioms LibGamma0.g0_e12
#print axioms LibGamma0.g0_negI
#print axioms LibGamma0.g0_d_mul
#print axioms LibGamma0.g0_ad
#print axioms LibGamma0.g0_adj_d
#print axioms LibGamma0.g1_a
#print axioms LibGamma0.g1_mul
#print axioms LibGamma0.g1_adj
#print axioms LibGamma0.g1_g0
#print axioms LibGamma0.gam_g1
#print axioms LibGamma0.gam_mul
#print axioms LibGamma0.gam_adj
#print axioms LibGamma0.gam_conj
#print axioms LibGamma0.act_mul
#print axioms LibGamma0.j_cocycle
#print axioms LibGamma0.g0_j
#print axioms LibGamma0.g0_line
