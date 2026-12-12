/-
  lib/HeckeMul.lean — T46 shared library: T_m T_n = T_mn for coprime m, n on SL_2(ℤ)-invariant functions of lattice
  bases (lib/HeckeLattice). With m = m' + 1, n = n' + 1 and m n = N' + 1:
    (T_m (T_n f))(ω) = Σ_x Σ_y f(U_y U_x ω),   U_y U_x = [[A_y A_x, A_y B_x + B_y D_x], [0, D_y D_x]],
  and the pairs (x, y) correspond one-to-one to the representatives z of m n through the Boolean relation prodRel
  (A = A_y A_x, D = D_y D_x, D | A_y B_x + B_y D_x − B), by lib/HeckeMulAr; then U_y U_x = T^b U_z.
    prodRel_spec, prodRel_mk    the relation and its unfolding
    pair_count                  every valid pair has exactly one partner z
    rep_count                   every valid z has exactly one partner pair       (cop m n)
    hecke_mul_T, hecke_mul      f invariant under all T^b (e.g. SL_2(ℤ)- or Gamma_0(N)-invariant) ⇒ T_m (T_n f) = T_mn f   (cop m n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeLattice
import lib.HeckeMulAr

namespace LibHeckeMul
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeBox
  LibHeckeSum LibHeckeLattice LibGamma0 LibHeckeMulAr LibCRTList LibCopDiv

def prodRel (m' n' N' : Nat) (p : Tri × Tri) (z : Tri) : Bool :=
  validB m' p.1 && (validB n' p.2 && (validB N' z && (Nat.beq (p.2.1 * p.1.1) z.1 && (Nat.beq (p.2.2.2 * p.1.2.2) z.2.2 &&
    LibIntDvdB.idvB z.2.2 (Z.add (Z.add (Z.mul (p.2.1 : Int) (p.1.2.1 : Int)) (Z.mul (p.2.2.1 : Int) (p.1.2.2 : Int)))
      (Z.neg (z.2.1 : Int)))))))

theorem prodRel_spec {m' n' N' : Nat} {x y z : Tri} (h : prodRel m' n' N' (x, y) z = true) :
    validB m' x = true ∧ validB n' y = true ∧ validB N' z = true ∧ y.1 * x.1 = z.1 ∧ y.2.2 * x.2.2 = z.2.2 ∧
      dv Z (z.2.2 : Int) (Z.add (Z.add (Z.mul (y.1 : Int) (x.2.1 : Int)) (Z.mul (y.2.1 : Int) (x.2.2 : Int))) (Z.neg (z.2.1 : Int))) :=
  ⟨and_l h, and_l (and_r h), and_l (and_r (and_r h)), Nat.eq_of_beq_eq_true (and_l (and_r (and_r (and_r h)))),
   Nat.eq_of_beq_eq_true (and_l (and_r (and_r (and_r (and_r h))))),
   LibIntDvdB.idvB_sound _ _ (and_r (and_r (and_r (and_r (and_r h)))))⟩

theorem prodRel_mk {m' n' N' : Nat} {x y z : Tri} (h1 : validB m' x = true) (h2 : validB n' y = true)
    (h3 : validB N' z = true) (hA : y.1 * x.1 = z.1) (hD : y.2.2 * x.2.2 = z.2.2)
    (hB : dv Z (z.2.2 : Int) (Z.add (Z.add (Z.mul (y.1 : Int) (x.2.1 : Int)) (Z.mul (y.2.1 : Int) (x.2.2 : Int))) (Z.neg (z.2.1 : Int)))) :
    prodRel m' n' N' (x, y) z = true := by
  have hz : 0 < z.2.2 := pos_r (valid_spec h3).1
  refine and_mk h1 (and_mk h2 (and_mk h3 (and_mk ?_ (and_mk ?_ (LibIntDvdB.idvB_complete _ hz _ hB)))))
  · show Nat.beq (y.1 * x.1) z.1 = true; rw [hA]; exact LibMod.beq_self _
  · show Nat.beq (y.2.2 * x.2.2) z.2.2 = true; rw [hD]; exact LibMod.beq_self _

theorem valid_prod {m' n' N' : Nat} (hN : (m' + 1) * (n' + 1) = N' + 1) {x y : Tri}
    (hx : validB m' x = true) (hy : validB n' y = true) (B : Nat) (hB : B < y.2.2 * x.2.2) :
    validB N' (y.1 * x.1, B, y.2.2 * x.2.2) = true := by
  refine valid_mk ?_ hB
  show y.1 * x.1 * (y.2.2 * x.2.2) = N' + 1
  rw [← hN, ← (valid_spec hx).1, ← (valid_spec hy).1]; lib_nat

/-- Every valid pair has exactly one partner. -/
theorem pair_count {R : Type} (K : CSemi R) (m' n' N' : Nat) (hN : (m' + 1) * (n' + 1) = N' + 1) (x y : Tri)
    (hx : validB m' x = true) (hy : validB n' y = true) :
    sum K (fun z => indK K (prodRel m' n' N' (x, y) z)) (box (N' + 2)) = K.one := by
  have hD : 0 < y.2.2 * x.2.2 := by
    have := Nat.mul_le_mul (pos_r (valid_spec hy).1) (pos_r (valid_spec hx).1); exact this
  obtain ⟨k, B0, hB0, hk⟩ := LibHeckeRep.red_b
    (Z.add (Z.mul (y.1 : Int) (x.2.1 : Int)) (Z.mul (y.2.1 : Int) (x.2.2 : Int))) (y.2.2 * x.2.2) hD
  have hz0 := valid_prod hN hx hy B0 hB0
  have pt : ∀ z, prodRel m' n' N' (x, y) z = decide (z = (y.1 * x.1, B0, y.2.2 * x.2.2)) := fun z => by
    cases hr : prodRel m' n' N' (x, y) z with
    | true =>
      obtain ⟨_, _, hvz, hA, hDz, t, ht⟩ := prodRel_spec hr
      obtain ⟨A, B, D⟩ := z
      dsimp only at hA hDz ht hvz
      subst hA; subst hDz
      have hBz := (valid_spec hvz).2
      have eB : B = B0 := LibGamma0Coset.diff_zero _ B B0 hBz hB0 ⟨Z.add (Z.neg t) (Z.neg k), by
        rw [← hk]
        calc Z.add (B : Int) (Z.neg (Z.add (Z.add (Z.mul (y.1 : Int) (x.2.1 : Int)) (Z.mul (y.2.1 : Int) (x.2.2 : Int)))
              (Z.mul k ((y.2.2 * x.2.2 : Nat) : Int))))
            = Z.add (Z.neg (Z.add (Z.add (Z.mul (y.1 : Int) (x.2.1 : Int)) (Z.mul (y.2.1 : Int) (x.2.2 : Int))) (Z.neg (B : Int))))
                (Z.neg (Z.mul k ((y.2.2 * x.2.2 : Nat) : Int))) := by lib_ring
          _ = Z.mul ((y.2.2 * x.2.2 : Nat) : Int) (Z.add (Z.neg t) (Z.neg k)) := by rw [ht]; lib_ring⟩
      subst eB
      exact (decide_eq_true rfl).symm
    | false =>
      refine (decide_eq_false (fun he => ?_)).symm
      subst he
      rw [prodRel_mk hx hy hz0 rfl rfl ⟨Z.neg k, by
        show _ = Z.mul ((y.2.2 * x.2.2 : Nat) : Int) (Z.neg k)
        rw [← hk]; lib_ring⟩] at hr
      exact Bool.noConfusion hr
  rw [sum_ext K _ _ (fun z => by rw [pt z])]
  have hb := in_box hz0
  exact onehot_box K (N' + 2) _ _ _ hb.1 hb.2.1 hb.2.2

theorem onehot_pairs {R : Type} (K : CSemi R) (M N : Nat) (x0 y0 : Tri)
    (hx : x0.1 < M ∧ x0.2.1 < M ∧ x0.2.2 < M) (hy : y0.1 < N ∧ y0.2.1 < N ∧ y0.2.2 < N) :
    sum K (fun p => indK K (decide (p = (x0, y0)))) (pairL (box M) (box N)) = K.one := by
  rw [sum_pairL]
  rw [sum_ext K _ (fun x => K.mul (indK K (decide (x = x0))) (sum K (fun y => indK K (decide (y = y0))) (box N)))
    (fun x => by rw [mul_sum]; exact sum_ext K _ _ (fun y => ind_pair K x x0 y y0) (box N))]
  rw [sum_ext K _ _ (fun x => by rw [onehot_box K N _ _ _ hy.1 hy.2.1 hy.2.2, mul_one' K])]
  exact onehot_box K M _ _ _ hx.1 hx.2.1 hx.2.2

/-- Every valid representative of m n has exactly one partner pair. -/
theorem rep_count {R : Type} (K : CSemi R) (m' n' N' : Nat) (hN : (m' + 1) * (n' + 1) = N' + 1)
    (hc : cop (m' + 1) (n' + 1)) (z : Tri) (hz : validB N' z = true) :
    sum K (fun p => indK K (prodRel m' n' N' p z)) (pairL (box (m' + 2)) (box (n' + 2))) = K.one := by
  have hm : 0 < m' + 1 := Nat.succ_le_succ (Nat.zero_le m')
  have hn : 0 < n' + 1 := Nat.succ_le_succ (Nat.zero_le n')
  obtain ⟨A, B, D⟩ := z
  obtain ⟨hAD, hBD⟩ := valid_spec hz
  dsimp only at hAD hBD
  obtain ⟨Ax, Dx, Ay, Dy, h1, h2, h3, h4⟩ := split_exists (m' + 1) (n' + 1) A D hm hn hc (by rw [hAD, hN])
  have hDx : 0 < Dx := pos_r h1
  have hDy : 0 < Dy := pos_r h2
  have hcop : cop Ay Dx := cop_sub (cop_symm hc) ⟨Dy, h2.symm⟩ ⟨Ax, by rw [← h1, Nat.mul_comm]⟩
  obtain ⟨Bx, By, hBx, hBy, hcrt⟩ := crt_exists Ay Dx Dy hDx hDy hcop B
  have hx0 : validB m' (Ax, Bx, Dx) = true := valid_mk h1 hBx
  have hy0 : validB n' (Ay, By, Dy) = true := valid_mk h2 hBy
  have pt : ∀ p, prodRel m' n' N' p (A, B, D) = decide (p = ((Ax, Bx, Dx), (Ay, By, Dy))) := fun p => by
    cases hr : prodRel m' n' N' p (A, B, D) with
    | true =>
      obtain ⟨⟨ax, bx, dx⟩, ⟨ay, by', dy⟩⟩ := p
      obtain ⟨hvx, hvy, _, hA, hD, hdv⟩ := prodRel_spec hr
      obtain ⟨g1, gb1⟩ := valid_spec hvx
      obtain ⟨g2, gb2⟩ := valid_spec hvy
      dsimp only at g1 gb1 g2 gb2 hA hD hdv
      have c1 := split_canon (m' + 1) (n' + 1) ax dx ay dy hm hn hc g1 g2
      have c0 := split_canon (m' + 1) (n' + 1) Ax Dx Ay Dy hm hn hc h1 h2
      rw [hA] at c1; rw [h3] at c0
      have eax : ax = Ax := c1.1.trans c0.1.symm
      have eay : ay = Ay := c1.2.trans c0.2.symm
      subst eax; subst eay
      have edx : dx = Dx := Nat.eq_of_mul_eq_mul_left (pos_l g1) (g1.trans h1.symm)
      have edy : dy = Dy := Nat.eq_of_mul_eq_mul_left (pos_l g2) (g2.trans h2.symm)
      subst edx; subst edy
      have hdv' : dv Z ((dy * dx : Nat) : Int) (Z.add (Z.add (Z.mul (ay : Int) (bx : Int)) (Z.mul (by' : Int) (dx : Int)))
          (Z.neg (Z.add (Z.mul (ay : Int) (Bx : Int)) (Z.mul (By : Int) (dx : Int))))) := by
        obtain ⟨t1, ht1⟩ := hdv
        obtain ⟨t2, ht2⟩ := hcrt
        rw [hD] at ht2 ⊢
        refine ⟨Z.add t1 (Z.neg t2), ?_⟩
        calc _ = Z.add (Z.add (Z.add (Z.mul (ay : Int) (bx : Int)) (Z.mul (by' : Int) (dx : Int))) (Z.neg (B : Int)))
              (Z.neg (Z.add (Z.add (Z.mul (ay : Int) (Bx : Int)) (Z.mul (By : Int) (dx : Int))) (Z.neg (B : Int)))) := by lib_ring
          _ = _ := by rw [ht1, ht2]; lib_ring
      obtain ⟨eb1, eb2⟩ := crt_unique ay dx dy bx by' Bx By hcop hDx gb1 hBx gb2 hBy hdv'
      subst eb1; subst eb2
      exact (decide_eq_true rfl).symm
    | false =>
      refine (decide_eq_false (fun he => ?_)).symm
      subst he
      rw [prodRel_mk hx0 hy0 hz h3 h4 (by rw [← h4]; exact hcrt)] at hr
      exact Bool.noConfusion hr
  rw [sum_ext K _ _ (fun p => by rw [pt p])]
  exact onehot_pairs K _ _ _ _ (in_box hx0) (in_box hy0)

section
variable {V : Type} (K : CRing V)

theorem e12_U (b : Int) (A B D : Nat) (B' : Int)
    (h : Z.add (B' : Int) (Z.neg (B : Int)) = Z.mul (D : Int) b) :
    mmul Z (e12 Z b) (LibHeckeAct.U A B D) = ⟨(A : Int), B', Z.zero, (D : Int)⟩ := by
  apply m2_ext
  · show Z.add (Z.mul Z.one (A : Int)) (Z.mul b Z.zero) = (A : Int); lib_ring
  · show Z.add (Z.mul Z.one (B : Int)) (Z.mul b (D : Int)) = B'
    calc _ = Z.add (Z.add (Z.mul (D : Int) b) (B : Int)) Z.zero := by lib_ring
      _ = _ := by rw [← h]; lib_ring
  · show Z.add (Z.mul Z.zero (A : Int)) (Z.mul Z.one Z.zero) = Z.zero; lib_ring
  · show Z.add (Z.mul Z.zero (B : Int)) (Z.mul Z.one (D : Int)) = (D : Int); lib_ring

/-- **Multiplicativity of Hecke operators**, needing only invariance of f under the translations T^b. -/
theorem hecke_mul_T (m' n' N' : Nat) (hN : (m' + 1) * (n' + 1) = N' + 1) (hc : cop (m' + 1) (n' + 1))
    (f : V × V → V) (hfT : ∀ b ω, f (actC K (e12 Z b) ω) = f ω) (ω : V × V) :
    Tlat K m' (fun w => Tlat K n' f w) ω = Tlat K N' f ω := by
  unfold Tlat
  -- the left side as a sum over pairs
  have eL : sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB m' x))
      (sum (toSemi K) (fun y => K.mul (indK (toSemi K) (validB n' y)) (f (actC K (Ut y) (actC K (Ut x) ω)))) (box (n' + 2))))
      (box (m' + 2))
      = sum (toSemi K) (fun p : Tri × Tri => K.mul (indK (toSemi K) (validB m' p.1))
          (K.mul (indK (toSemi K) (validB n' p.2)) (f (actC K (mmul Z (Ut p.2) (Ut p.1)) ω))))
          (pairL (box (m' + 2)) (box (n' + 2))) := by
    rw [sum_pairL]
    refine sum_ext (toSemi K) _ _ (fun x => ?_) _
    rw [show K.mul (indK (toSemi K) (validB m' x)) _ = (toSemi K).mul (indK (toSemi K) (validB m' x)) _ from rfl, mul_sum]
    exact sum_ext (toSemi K) _ _ (fun y => by
      show K.mul _ (K.mul _ (f (actC K (Ut y) (actC K (Ut x) ω)))) = K.mul _ (K.mul _ (f (actC K (mmul Z (Ut y) (Ut x)) ω)))
      rw [actC_mul]) _
  rw [eL]
  refine rel_sum' (toSemi K) (fun p z => prodRel m' n' N' p z) _ _ _ _ (fun p => ?_) (fun z => ?_) (fun p z hr => ?_)
  · obtain ⟨x, y⟩ := p
    cases hvx : validB m' x with
    | false =>
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _
      lib_ring
    | true =>
      cases hvy : validB n' y with
      | false =>
        show K.mul _ (K.mul K.one (K.mul K.zero _)) = K.mul K.one (K.mul K.zero _)
        lib_ring
      | true =>
        rw [pair_count (toSemi K) m' n' N' hN x y hvx hvy]; exact (toSemi K).one_mul _
  · cases hvz : validB N' z with
    | false =>
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _
      lib_ring
    | true => rw [rep_count (toSemi K) m' n' N' hN hc z hvz]; exact (toSemi K).one_mul _
  · obtain ⟨x, y⟩ := p
    obtain ⟨hvx, hvy, hvz, hA, hD, b, hb⟩ := prodRel_spec hr
    rw [hvx, hvy, hvz]
    show K.mul K.one (K.mul K.one _) = K.mul K.one _
    have hm : mmul Z (Ut y) (Ut x) = mmul Z (e12 Z b) (Ut z) := by
      obtain ⟨A, B, D⟩ := z
      dsimp only at hA hD hb
      show mmul Z (Ut y) (Ut x) = mmul Z (e12 Z b) (LibHeckeAct.U A B D)
      rw [e12_U b A B D (Z.add (Z.mul (y.1 : Int) (x.2.1 : Int)) (Z.mul (y.2.1 : Int) (x.2.2 : Int))) hb]
      apply m2_ext
      · show Z.add (Z.mul (y.1 : Int) (x.1 : Int)) (Z.mul (y.2.1 : Int) Z.zero) = (A : Int)
        rw [← hA, Int.natCast_mul]; show _ = Z.mul _ _; lib_ring
      · show Z.add (Z.mul (y.1 : Int) (x.2.1 : Int)) (Z.mul (y.2.1 : Int) (x.2.2 : Int)) = _
        rfl
      · show Z.add (Z.mul Z.zero (x.1 : Int)) (Z.mul (y.2.2 : Int) Z.zero) = Z.zero; lib_ring
      · show Z.add (Z.mul Z.zero (x.2.1 : Int)) (Z.mul (y.2.2 : Int) (x.2.2 : Int)) = (D : Int)
        rw [← hD, Int.natCast_mul]; show _ = Z.mul _ _; lib_ring
    rw [hm, actC_mul, hfT b]; lib_ring

/-- **Multiplicativity of Hecke operators**: T_m (T_n f) = T_mn f for coprime m, n. -/
theorem hecke_mul (m' n' N' : Nat) (hN : (m' + 1) * (n' + 1) = N' + 1) (hc : cop (m' + 1) (n' + 1))
    (f : V × V → V) (hf : ∀ γ, LibHamSplit.det2 Z γ = Z.one → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Tlat K m' (fun w => Tlat K n' f w) ω = Tlat K N' f ω :=
  hecke_mul_T K m' n' N' hN hc f (fun b ω => hf _ (det_e12 Z b) ω) ω
end

end LibHeckeMul

#print axioms LibHeckeMul.prodRel_spec
#print axioms LibHeckeMul.prodRel_mk
#print axioms LibHeckeMul.valid_prod
#print axioms LibHeckeMul.pair_count
#print axioms LibHeckeMul.onehot_pairs
#print axioms LibHeckeMul.rep_count
#print axioms LibHeckeMul.e12_U
#print axioms LibHeckeMul.hecke_mul_T
#print axioms LibHeckeMul.hecke_mul
