/-
  lib/HeckeSum.lean — T46 shared library: the Hecke operator T_n f = Σ_{AD = n, 0 ≤ B < D} f|[[A, B], [0, D]]
  preserves invariance under SL_2(ℤ), for any additive right action (slash) f ↦ f|M of integer matrices.
  Representatives are triples x = (A, B, D) in the box {0..n+1}³ weighted by validB; right multiplication by γ is
  turned into the Boolean relation rB (U_x γ adj U_y ≡ 0 mod n + 1) and the sum is reindexed with lib/RelSum.
    rel_of_rB        rB x y ⇒ ∃ γ', det γ' = 1 ∧ U_x γ = γ' U_y
    rB_of_rel        valid x, y and U_x γ = γ' U_y, det γ' = 1 ⇒ rB x y
    count_x, count_y each valid x (resp. y) has exactly one partner in the box
    hecke_inv        f|γ = f for all γ ∈ SL_2(ℤ) ⇒ (T_n f)|γ = T_n f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeAct
import lib.IntDvdB
import lib.HeckeBox

namespace LibHeckeSum
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSL2ZInv LibHeckeRep LibHeckeUniq LibHeckeAct
  LibSum LibSemi LibLegSum LibRelSum LibHeckeBox LibGamma0

abbrev Tri := Nat × Nat × Nat

def Ut (x : Tri) : M2 Int := U x.1 x.2.1 x.2.2

def validB (n : Nat) (x : Tri) : Bool := Nat.beq (x.1 * x.2.2) (n + 1) && Nat.blt x.2.1 x.2.2

def Emat (γ : M2 Int) (x y : Tri) : M2 Int := mmul Z (mmul Z (Ut x) γ) (adj2 Z (Ut y))

def divAll (m : Nat) (E : M2 Int) : Bool := LibIntDvdB.idvB m E.m00 && (LibIntDvdB.idvB m E.m01 && (LibIntDvdB.idvB m E.m10 && LibIntDvdB.idvB m E.m11))

def rB (n : Nat) (γ : M2 Int) (x y : Tri) : Bool := validB n x && (validB n y && divAll (n + 1) (Emat γ x y))

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
theorem and_mk {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by rw [ha, hb]; rfl

theorem valid_spec {n : Nat} {x : Tri} (h : validB n x = true) : x.1 * x.2.2 = n + 1 ∧ x.2.1 < x.2.2 :=
  ⟨Nat.eq_of_beq_eq_true (and_l h), Nat.le_of_ble_eq_true (and_r h)⟩

theorem valid_mk {n : Nat} {x : Tri} (h1 : x.1 * x.2.2 = n + 1) (h2 : x.2.1 < x.2.2) : validB n x = true :=
  and_mk (by rw [h1]; exact LibMod.beq_self _) (Nat.ble_eq_true_of_le h2)

theorem pos_l {A D m : Nat} (h : A * D = m + 1) : 0 < A := by
  cases A with
  | zero => exact Nat.noConfusion ((Nat.zero_mul D).symm.trans h)
  | succ a => exact Nat.succ_le_succ (Nat.zero_le a)

theorem pos_r {A D m : Nat} (h : A * D = m + 1) : 0 < D := by
  cases D with
  | zero => exact Nat.noConfusion ((Nat.mul_zero A).symm.trans h)
  | succ d => exact Nat.succ_le_succ (Nat.zero_le d)

theorem cancel (_c : Int) (A : Nat) (hA : 0 < A) (u v : Int) (h : Z.mul u (A : Int) = Z.mul v (A : Int)) : u = v := by
  have := c_zero (Z.add u (Z.neg v)) A hA (by
    calc Z.mul (Z.add u (Z.neg v)) (A : Int) = Z.add (Z.mul u (A : Int)) (Z.neg (Z.mul v (A : Int))) := by lib_ring
      _ = Z.zero := by rw [h]; lib_ring)
  calc u = Z.add (Z.add u (Z.neg v)) v := by lib_ring
    _ = v := by rw [this]; lib_ring

theorem rel_of_rB {n : Nat} {γ : M2 Int} {x y : Tri} (hγ : det2 Z γ = Z.one) (h : rB n γ x y = true) :
    ∃ γ' : M2 Int, det2 Z γ' = Z.one ∧ mmul Z (Ut x) γ = mmul Z γ' (Ut y) := by
  have hvx := valid_spec (and_l h)
  have hvy := valid_spec (and_l (and_r h))
  have hd := and_r (and_r h)
  obtain ⟨k0, h0⟩ := LibIntDvdB.idvB_sound _ _ (and_l hd)
  obtain ⟨k1, h1⟩ := LibIntDvdB.idvB_sound _ _ (and_l (and_r hd))
  obtain ⟨k2, h2⟩ := LibIntDvdB.idvB_sound _ _ (and_l (and_r (and_r hd)))
  obtain ⟨k3, h3⟩ := LibIntDvdB.idvB_sound _ _ (and_r (and_r (and_r hd)))
  obtain ⟨A, B, D⟩ := y
  obtain ⟨hAD, _⟩ := hvy
  have hA := pos_l hAD
  have hD := pos_r hAD
  have hm : ((n + 1 : Nat) : Int) = Z.mul (A : Int) (D : Int) := by rw [← hAD, Int.natCast_mul]; rfl
  unfold Emat at h0 h1 h2 h3
  generalize hP : mmul Z (Ut x) γ = P at h0 h1 h2 h3
  obtain ⟨p0, p1, p2, p3⟩ := P
  have e0 : Z.mul p0 (D : Int) = Z.mul (Z.mul k0 (A : Int)) (D : Int) := by
    have : Z.add (Z.mul p0 (D : Int)) (Z.mul p1 (Z.neg Z.zero)) = Z.mul ((n + 1 : Nat) : Int) k0 := h0
    rw [hm] at this; rw [← show Z.add (Z.mul p0 (D : Int)) (Z.mul p1 (Z.neg Z.zero)) = Z.mul p0 (D : Int) by lib_ring, this]
    lib_ring
  have q0 : p0 = Z.mul k0 (A : Int) := cancel 0 D hD _ _ e0
  have e2 : Z.mul p2 (D : Int) = Z.mul (Z.mul k2 (A : Int)) (D : Int) := by
    have : Z.add (Z.mul p2 (D : Int)) (Z.mul p3 (Z.neg Z.zero)) = Z.mul ((n + 1 : Nat) : Int) k2 := h2
    rw [hm] at this; rw [← show Z.add (Z.mul p2 (D : Int)) (Z.mul p3 (Z.neg Z.zero)) = Z.mul p2 (D : Int) by lib_ring, this]
    lib_ring
  have q2 : p2 = Z.mul k2 (A : Int) := cancel 0 D hD _ _ e2
  have e1 : Z.mul p1 (A : Int) = Z.mul (Z.add (Z.mul k0 (B : Int)) (Z.mul k1 (D : Int))) (A : Int) := by
    have : Z.add (Z.mul p0 (Z.neg (B : Int))) (Z.mul p1 (A : Int)) = Z.mul ((n + 1 : Nat) : Int) k1 := h1
    rw [hm, q0] at this
    calc Z.mul p1 (A : Int) = Z.add (Z.add (Z.mul (Z.mul k0 (A : Int)) (Z.neg (B : Int))) (Z.mul p1 (A : Int)))
          (Z.mul (Z.mul k0 (A : Int)) (B : Int)) := by lib_ring
      _ = _ := by rw [this]; lib_ring
  have q1 := cancel 0 A hA _ _ e1
  have e3 : Z.mul p3 (A : Int) = Z.mul (Z.add (Z.mul k2 (B : Int)) (Z.mul k3 (D : Int))) (A : Int) := by
    have : Z.add (Z.mul p2 (Z.neg (B : Int))) (Z.mul p3 (A : Int)) = Z.mul ((n + 1 : Nat) : Int) k3 := h3
    rw [hm, q2] at this
    calc Z.mul p3 (A : Int) = Z.add (Z.add (Z.mul (Z.mul k2 (A : Int)) (Z.neg (B : Int))) (Z.mul p3 (A : Int)))
          (Z.mul (Z.mul k2 (A : Int)) (B : Int)) := by lib_ring
      _ = _ := by rw [this]; lib_ring
  have q3 := cancel 0 A hA _ _ e3
  have heq : (⟨p0, p1, p2, p3⟩ : M2 Int) = mmul Z ⟨k0, k1, k2, k3⟩ (Ut (A, B, D)) := by
    apply m2_ext
    · show p0 = Z.add (Z.mul k0 (A : Int)) (Z.mul k1 Z.zero); rw [q0]; lib_ring
    · show p1 = Z.add (Z.mul k0 (B : Int)) (Z.mul k1 (D : Int)); exact q1
    · show p2 = Z.add (Z.mul k2 (A : Int)) (Z.mul k3 Z.zero); rw [q2]; lib_ring
    · show p3 = Z.add (Z.mul k2 (B : Int)) (Z.mul k3 (D : Int)); exact q3
  refine ⟨⟨k0, k1, k2, k3⟩, ?_, heq⟩
  -- determinant: det P = (n+1) det γ = (n+1), det P = det γ' (n+1)
  have hdP : det2 Z (mmul Z (Ut x) γ) = Z.mul (A : Int) (D : Int) := by
    rw [det_mul, hγ]
    show Z.mul (det2 Z (U x.1 x.2.1 x.2.2)) Z.one = _
    rw [det_U, (valid_spec (and_l h)).1, hm]; lib_ring
  rw [hP, heq, det_mul] at hdP
  have hdU : det2 Z (Ut (A, B, D)) = Z.mul (A : Int) (D : Int) := by
    show Z.add (Z.mul (A : Int) (D : Int)) (Z.neg (Z.mul (B : Int) Z.zero)) = _; lib_ring
  rw [hdU] at hdP
  have hAD' : 0 < A * D := by rw [hAD]; exact Nat.succ_le_succ (Nat.zero_le n)
  refine cancel 0 (A * D) hAD' _ _ ?_
  rw [Int.natCast_mul]
  calc Z.mul (det2 Z ⟨k0, k1, k2, k3⟩) (Z.mul (A : Int) (D : Int)) = Z.mul (A : Int) (D : Int) := hdP
    _ = Z.mul Z.one (Z.mul (A : Int) (D : Int)) := by lib_ring

theorem adjU (A B D : Nat) : mmul Z (adj2 Z (U A B D)) (U A B D) =
    ⟨Z.mul (A : Int) (D : Int), Z.zero, Z.zero, Z.mul (A : Int) (D : Int)⟩ := by
  apply m2_ext <;> (simp only [mmul, adj2, U]; lib_ring)

theorem rB_of_rel {n : Nat} {γ γ' : M2 Int} {x y : Tri} (hx : validB n x = true) (hy : validB n y = true)
    (e : mmul Z (Ut x) γ = mmul Z γ' (Ut y)) : rB n γ x y = true := by
  refine and_mk hx (and_mk hy ?_)
  have hm : ((n + 1 : Nat) : Int) = Z.mul (y.1 : Int) (y.2.2 : Int) := by
    rw [← (valid_spec hy).1, Int.natCast_mul]; rfl
  have hE : Emat γ x y = mmul Z γ' (mmul Z (Ut y) (adj2 Z (Ut y))) := by
    unfold Emat; rw [e, mmul_assoc]
  have hU : mmul Z (Ut y) (adj2 Z (Ut y)) = ⟨((n + 1 : Nat) : Int), Z.zero, Z.zero, ((n + 1 : Nat) : Int)⟩ := by
    rw [hm]; show mmul Z (U y.1 y.2.1 y.2.2) (adj2 Z (U y.1 y.2.1 y.2.2)) = _
    apply m2_ext <;> (simp only [mmul, adj2, U]; lib_ring)
  rw [hE, hU]
  have hp : 0 < n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  obtain ⟨g0, g1, g2, g3⟩ := γ'
  refine and_mk (LibIntDvdB.idvB_complete _ hp _ ⟨g0, ?_⟩) (and_mk (LibIntDvdB.idvB_complete _ hp _ ⟨g1, ?_⟩)
    (and_mk (LibIntDvdB.idvB_complete _ hp _ ⟨g2, ?_⟩) (LibIntDvdB.idvB_complete _ hp _ ⟨g3, ?_⟩))) <;>
  (simp only [mmul]; lib_ring)

theorem gen_det1 {M : M2 Int} (h : Gen M) : det2 Z M = Z.one := gen_det h

theorem le_of_mul {A D m : Nat} (h : A * D = m) (hD : 0 < D) : A ≤ m := h ▸ Nat.le_mul_of_pos_right A hD

theorem le_of_mul' {A D m : Nat} (h : A * D = m) (hA : 0 < A) : D ≤ m := by
  rw [Nat.mul_comm] at h; exact le_of_mul h hA

theorem in_box {n : Nat} {y : Tri} (hy : validB n y = true) : y.1 < n + 2 ∧ y.2.1 < n + 2 ∧ y.2.2 < n + 2 := by
  obtain ⟨hAD, hB⟩ := valid_spec hy
  have hA := pos_l hAD
  have hD := pos_r hAD
  exact ⟨Nat.lt_succ_of_le (le_of_mul hAD hD),
    Nat.lt_of_lt_of_le hB (Nat.le_succ_of_le (le_of_mul' hAD hA)), Nat.lt_succ_of_le (le_of_mul' hAD hA)⟩

theorem count_x (n : Nat) (γ : M2 Int) (hγ : det2 Z γ = Z.one) (x : Tri) (hx : validB n x = true) {R : Type} (K : CSemi R) :
    sum K (fun y => indK K (rB n γ x y)) (box (n + 2)) = K.one := by
  obtain ⟨g, hg, A', B', D', hAD', hB', e0⟩ := hecke_move n x.1 x.2.1 x.2.2 (valid_spec hx).1 γ hγ
  have e : mmul Z (Ut x) γ = mmul Z g (Ut (A', B', D')) := e0
  have hy0 : validB n (A', B', D') = true := valid_mk hAD' hB'
  have pt : ∀ y, rB n γ x y = decide (y = (A', B', D')) := fun y => by
    cases hr : rB n γ x y with
    | true =>
      obtain ⟨g1, hg1, e1⟩ := rel_of_rB hγ hr
      have hvy := valid_spec (and_l (and_r hr))
      -- U_y = adj g1 · g · U_y0
      have e2 : Ut y = mmul Z (mmul Z (adj2 Z g1) g) (Ut (A', B', D')) := by
        rw [mmul_assoc, ← e, e1, ← mmul_assoc, LibGamma0Coset.adj_mul_self Z g1 hg1, id_mul]
      have hdet : det2 Z (mmul Z (adj2 Z g1) g) = Z.one := by
        rw [det_mul, LibGamma0.det_adj, hg1, gen_det hg]; lib_ring
      obtain ⟨y1, y2, y3⟩ := y
      obtain ⟨u1, u2, u3⟩ := hecke_unique _ hdet A' B' D' y1 y2 y3 (pos_l hAD') hB' hvy.2 e2.symm
      subst u1; subst u2; subst u3
      exact (decide_eq_true rfl).symm
    | false =>
      refine (decide_eq_false (fun he => ?_)).symm
      subst he
      rw [rB_of_rel hx hy0 e] at hr
      exact Bool.noConfusion hr
  rw [sum_ext K _ _ (fun y => by rw [pt y])]
  have hb := in_box hy0
  exact onehot_box K (n + 2) A' B' D' hb.1 hb.2.1 hb.2.2

theorem count_y (n : Nat) (γ : M2 Int) (hγ : det2 Z γ = Z.one) (y : Tri) (hy : validB n y = true) {R : Type} (K : CSemi R) :
    sum K (fun x => indK K (rB n γ x y)) (box (n + 2)) = K.one := by
  have hγa : det2 Z (adj2 Z γ) = Z.one := by rw [LibGamma0.det_adj]; exact hγ
  obtain ⟨g, hg, A', B', D', hAD', hB', e⟩ := hecke_move n y.1 y.2.1 y.2.2 (valid_spec hy).1 (adj2 Z γ) hγa
  have hx0 : validB n (A', B', D') = true := valid_mk hAD' hB'
  -- U_x0 γ = adj g · U_y
  have e0 : mmul Z (Ut (A', B', D')) γ = mmul Z (adj2 Z g) (Ut y) := by
    have : Ut (A', B', D') = mmul Z (adj2 Z g) (mmul Z (Ut y) (adj2 Z γ)) := by
      show U A' B' D' = mmul Z (adj2 Z g) (mmul Z (U y.1 y.2.1 y.2.2) (adj2 Z γ))
      rw [e, ← mmul_assoc, LibGamma0Coset.adj_mul_self Z g (gen_det hg), id_mul]
    rw [this, mmul_assoc, mmul_assoc, LibGamma0Coset.adj_mul_self Z γ hγ]
    congr 1
    obtain ⟨a, b, c, d⟩ := Ut y
    apply m2_ext <;> (simp only [mmul, id2]; lib_ring)
  have hga : det2 Z (adj2 Z g) = Z.one := by rw [LibGamma0.det_adj]; exact gen_det hg
  have pt : ∀ x, rB n γ x y = decide (x = (A', B', D')) := fun x => by
    cases hr : rB n γ x y with
    | true =>
      obtain ⟨g1, hg1, e1⟩ := rel_of_rB hγ hr
      have hvx := valid_spec (and_l hr)
      obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨u1, u2, u3⟩ := hecke_move_inj n x1 x2 x3 A' B' D' hvx.1 hvx.2 hAD' hB' γ g1 (adj2 Z g) (Ut y)
        hγ hg1 hga e1 e0
      subst u1; subst u2; subst u3
      exact (decide_eq_true rfl).symm
    | false =>
      refine (decide_eq_false (fun he => ?_)).symm
      subst he
      rw [rB_of_rel hx0 hy e0] at hr
      exact Bool.noConfusion hr
  rw [sum_ext K _ _ (fun x => by rw [pt x])]
  have hb := in_box hx0
  exact onehot_box K (n + 2) A' B' D' hb.1 hb.2.1 hb.2.2

section slash
variable {F : Type} (KF : CSemi F) (sl : F → M2 Int → F)
  (hmul : ∀ f P Q, sl f (mmul Z P Q) = sl (sl f P) Q)
  (hadd : ∀ a b M, sl (KF.add a b) M = KF.add (sl a M) (sl b M)) (hzero : ∀ M, sl KF.zero M = KF.zero)

/-- The Hecke operator T_(n+1) f = Σ_{AD = n+1, 0 ≤ B < D} f|[[A, B], [0, D]]. -/
def Tn (n : Nat) (f : F) : F := sum KF (fun x => KF.mul (indK KF (validB n x)) (sl f (Ut x))) (box (n + 2))

include hadd hzero in
theorem sl_sum {A : Type} (g : A → F) (M : M2 Int) : ∀ l : List A, sl (sum KF g l) M = sum KF (fun a => sl (g a) M) l
  | [] => hzero M
  | a :: l => by
    show sl (KF.add (g a) (sum KF g l)) M = KF.add (sl (g a) M) (sum KF (fun a => sl (g a) M) l)
    rw [hadd, sl_sum g M l]

include hzero in
theorem sl_ind (b : Bool) (a : F) (M : M2 Int) : sl (KF.mul (indK KF b) a) M = KF.mul (indK KF b) (sl a M) := by
  cases b with
  | false => show sl (KF.mul KF.zero a) M = KF.mul KF.zero (sl a M); rw [KF.zero_mul, KF.zero_mul, hzero]
  | true => show sl (KF.mul KF.one a) M = KF.mul KF.one (sl a M); rw [KF.one_mul, KF.one_mul]

include hmul hadd hzero in
/-- **T_n preserves SL_2(ℤ)-invariance.** -/
theorem hecke_inv (n : Nat) (f : F) (hf : ∀ γ, LibHamSplit.det2 Z γ = Z.one → sl f γ = f) (γ : M2 Int) (hγ : det2 Z γ = Z.one) :
    sl (Tn KF sl n f) γ = Tn KF sl n f := by
  unfold Tn
  rw [sl_sum KF sl hadd hzero]
  rw [sum_ext KF _ _ (fun x => by rw [sl_ind KF sl hzero, ← hmul])]
  refine rel_sum' KF (rB n γ) (box (n + 2)) (box (n + 2)) _ _ (fun x => ?_) (fun y => ?_) (fun x y hr => ?_)
  · cases hv : validB n x with
    | true => rw [count_x n γ hγ x hv KF, KF.one_mul]
    | false =>
      show KF.mul _ (KF.mul KF.zero _) = KF.mul KF.zero _
      rw [KF.zero_mul, mul_zero' KF]
  · cases hv : validB n y with
    | true => rw [count_y n γ hγ y hv KF, KF.one_mul]
    | false =>
      show KF.mul _ (KF.mul KF.zero _) = KF.mul KF.zero _
      rw [KF.zero_mul, mul_zero' KF]
  · obtain ⟨g1, hg1, e1⟩ := rel_of_rB hγ hr
    rw [and_l hr, and_l (and_r hr), e1, hmul, hf g1 hg1]
end slash

end LibHeckeSum

#print axioms LibHeckeSum.and_l
#print axioms LibHeckeSum.and_r
#print axioms LibHeckeSum.and_mk
#print axioms LibHeckeSum.valid_spec
#print axioms LibHeckeSum.valid_mk
#print axioms LibHeckeSum.pos_l
#print axioms LibHeckeSum.pos_r
#print axioms LibHeckeSum.cancel
#print axioms LibHeckeSum.rel_of_rB
#print axioms LibHeckeSum.adjU
#print axioms LibHeckeSum.rB_of_rel
#print axioms LibHeckeSum.gen_det1
#print axioms LibHeckeSum.le_of_mul
#print axioms LibHeckeSum.le_of_mul'
#print axioms LibHeckeSum.in_box
#print axioms LibHeckeSum.count_x
#print axioms LibHeckeSum.count_y
#print axioms LibHeckeSum.sl_sum
#print axioms LibHeckeSum.sl_ind
#print axioms LibHeckeSum.hecke_inv
