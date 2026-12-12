/-
  lib/TlatTnFricke.lean — T46 shared library: the Hecke operator T_n commutes with the Fricke involution W_N on
  Gamma_0(N)-invariant lattice functions when (n, N) = 1. For a representative U_x = [[A, B], [0, D]] (A D = n)
    W_N U_x = M_x W_N,     M_x = [[D, 0], [−N B, A]],
  so T_n (f ∘ W_N)(ω) = Σ_x f(M_x (W_N ω)). The matrices M_x are a second system of representatives of
  Gamma_0(N) \ {det n}: M_x = g U_y with g ∈ Gamma_0(N) for exactly one y, and the relation
  "n divides every entry of M_x adj(U_y)" is symmetric in x, y because n is prime to N.
    mx_W                    W_N U_x = M_x W_N
    rel_of_div, div_of_rel  n | entries of P adj U_y  ↔  P = g U_y with det g = 1  (det P = n)
    g0_of_rel               such a g lies in Gamma_0(N) when P = M_x
    rF_symm                 the relation is symmetric
    count_F                 each valid x has exactly one partner y
    tn_fricke               T_n (f ∘ W_N) = (T_n f) ∘ W_N
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTnComm
import lib.TlatFricke

namespace LibTlatTnFricke
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeLattice
  LibGamma0 LibHeckeAct LibHeckeSum LibHeckeBox LibHeckeRep LibHeckeUniq LibTlatFricke

/-- M_x = [[D, 0], [−N B, A]] for x = (A, B, D). -/
def Mx (N : Nat) (x : Tri) : M2 Int := ⟨(x.2.2 : Int), Z.zero, Z.neg (Z.mul (N : Int) (x.2.1 : Int)), (x.1 : Int)⟩

def Ep (N : Nat) (x y : Tri) : M2 Int := mmul Z (Mx N x) (adj2 Z (Ut y))

def rF (n N : Nat) (x y : Tri) : Bool := validB n x && (validB n y && divAll (n + 1) (Ep N x y))

theorem mx_W (N : Nat) (x : Tri) : mmul Z (W (N : Int)) (Ut x) = mmul Z (Mx N x) (W (N : Int)) := by
  obtain ⟨A, B, D⟩ := x
  apply m2_ext
  · show Z.add (Z.mul Z.zero (A : Int)) (Z.mul (Z.neg Z.one) Z.zero)
      = Z.add (Z.mul (D : Int) Z.zero) (Z.mul Z.zero (N : Int)); lib_ring
  · show Z.add (Z.mul Z.zero (B : Int)) (Z.mul (Z.neg Z.one) (D : Int))
      = Z.add (Z.mul (D : Int) (Z.neg Z.one)) (Z.mul Z.zero Z.zero); lib_ring
  · show Z.add (Z.mul (N : Int) (A : Int)) (Z.mul Z.zero Z.zero)
      = Z.add (Z.mul (Z.neg (Z.mul (N : Int) (B : Int))) Z.zero) (Z.mul (A : Int) (N : Int)); lib_ring
  · show Z.add (Z.mul (N : Int) (B : Int)) (Z.mul Z.zero (D : Int))
      = Z.add (Z.mul (Z.neg (Z.mul (N : Int) (B : Int))) (Z.neg Z.one)) (Z.mul (A : Int) Z.zero); lib_ring

theorem det_Mx {n N : Nat} {x : Tri} (hx : validB n x = true) : det2 Z (Mx N x) = ((n + 1 : Nat) : Int) := by
  obtain ⟨A, B, D⟩ := x
  have hAD := (valid_spec hx).1
  show Z.add (Z.mul (D : Int) (A : Int)) (Z.neg (Z.mul Z.zero (Z.neg (Z.mul (N : Int) (B : Int))))) = _
  rw [show ((n + 1 : Nat) : Int) = Z.mul (A : Int) (D : Int) by rw [← hAD]; rfl]; lib_ring

/-- **Divisibility gives a factorisation**: det P = n + 1 and n + 1 divides every entry of P adj(U_y) ⇒ P = g U_y. -/
theorem rel_of_div {n : Nat} {y : Tri} (P : M2 Int) (hP : det2 Z P = ((n + 1 : Nat) : Int)) (hy : validB n y = true)
    (hd : divAll (n + 1) (mmul Z P (adj2 Z (Ut y))) = true) :
    ∃ g : M2 Int, det2 Z g = Z.one ∧ P = mmul Z g (Ut y) := by
  obtain ⟨k0, h0⟩ := LibIntDvdB.idvB_sound _ _ (and_l hd)
  obtain ⟨k1, h1⟩ := LibIntDvdB.idvB_sound _ _ (and_l (and_r hd))
  obtain ⟨k2, h2⟩ := LibIntDvdB.idvB_sound _ _ (and_l (and_r (and_r hd)))
  obtain ⟨k3, h3⟩ := LibIntDvdB.idvB_sound _ _ (and_r (and_r (and_r hd)))
  obtain ⟨A, B, D⟩ := y
  obtain ⟨hAD, _⟩ := valid_spec hy
  have hA := pos_l hAD
  have hD := pos_r hAD
  have hm : ((n + 1 : Nat) : Int) = Z.mul (A : Int) (D : Int) := by rw [← hAD]; rfl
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
  have hdP := hP
  rw [heq, det_mul] at hdP
  have hdU : det2 Z (Ut (A, B, D)) = Z.mul (A : Int) (D : Int) := by
    show Z.add (Z.mul (A : Int) (D : Int)) (Z.neg (Z.mul (B : Int) Z.zero)) = _; lib_ring
  rw [hdU, hm] at hdP
  have hAD' : 0 < A * D := by rw [hAD]; exact Nat.succ_le_succ (Nat.zero_le n)
  refine cancel 0 (A * D) hAD' _ _ ?_
  show Z.mul (det2 Z ⟨k0, k1, k2, k3⟩) (Z.mul (A : Int) (D : Int)) = Z.mul Z.one (Z.mul (A : Int) (D : Int))
  rw [hdP]; lib_ring

/-- **A factorisation gives divisibility.** -/
theorem div_of_rel {n : Nat} {y : Tri} (P g : M2 Int) (hy : validB n y = true) (e : P = mmul Z g (Ut y)) :
    divAll (n + 1) (mmul Z P (adj2 Z (Ut y))) = true := by
  have hm : ((n + 1 : Nat) : Int) = Z.mul (y.1 : Int) (y.2.2 : Int) := by
    rw [← (valid_spec hy).1]; rfl
  have hU : mmul Z (Ut y) (adj2 Z (Ut y)) = ⟨((n + 1 : Nat) : Int), Z.zero, Z.zero, ((n + 1 : Nat) : Int)⟩ := by
    rw [hm]; show mmul Z (U y.1 y.2.1 y.2.2) (adj2 Z (U y.1 y.2.1 y.2.2)) = _
    apply m2_ext <;> (simp only [mmul, adj2, U]; lib_ring)
  rw [e, mmul_assoc, hU]
  have hp : 0 < n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  obtain ⟨g0, g1, g2, g3⟩ := g
  refine and_mk (LibIntDvdB.idvB_complete _ hp _ ⟨g0, ?_⟩) (and_mk (LibIntDvdB.idvB_complete _ hp _ ⟨g1, ?_⟩)
    (and_mk (LibIntDvdB.idvB_complete _ hp _ ⟨g2, ?_⟩) (LibIntDvdB.idvB_complete _ hp _ ⟨g3, ?_⟩))) <;>
  (simp only [mmul]; lib_ring)

/-- (n + 1) is prime to N, written u (n + 1) + v N = 1; then (n + 1) | N e ⇒ (n + 1) | e. -/
theorem idvB_N (n N : Nat) (u v : Int) (huv : Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v (N : Int)) = Z.one)
    (e : Int) : LibIntDvdB.idvB (n + 1) (Z.mul (N : Int) e) = LibIntDvdB.idvB (n + 1) e := by
  have hp : 0 < n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  cases h1 : LibIntDvdB.idvB (n + 1) e with
  | true =>
    obtain ⟨k, hk⟩ := LibIntDvdB.idvB_sound _ _ h1
    exact LibIntDvdB.idvB_complete _ hp _ ⟨Z.mul (N : Int) k, by rw [hk]; lib_ring⟩
  | false =>
    cases h2 : LibIntDvdB.idvB (n + 1) (Z.mul (N : Int) e) with
    | false => rfl
    | true =>
      obtain ⟨k, hk⟩ := LibIntDvdB.idvB_sound _ _ h2
      have := LibIntDvdB.idvB_complete (n + 1) hp e ⟨Z.add (Z.mul u e) (Z.mul v k), by
        calc e = Z.mul (Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v (N : Int))) e := by rw [huv]; lib_ring
          _ = Z.add (Z.mul (Z.mul u ((n + 1 : Nat) : Int)) e) (Z.mul v (Z.mul (N : Int) e)) := by lib_ring
          _ = Z.add (Z.mul (Z.mul u ((n + 1 : Nat) : Int)) e) (Z.mul v (Z.mul ((n + 1 : Nat) : Int) k)) := by rw [hk]
          _ = _ := by lib_ring⟩
      rw [h1] at this; exact Bool.noConfusion this

theorem swap_mid (a b c d : Bool) : (a && (b && (c && d))) = (a && (c && (b && d))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- **The relation is symmetric** when n + 1 is prime to N. -/
theorem rF_symm (n N : Nat) (u v : Int) (huv : Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v (N : Int)) = Z.one)
    (x y : Tri) : rF n N x y = rF n N y x := by
  obtain ⟨A, B, D⟩ := x
  obtain ⟨A', B', D'⟩ := y
  have e0 : (Ep N (A, B, D) (A', B', D')).m00 = (Ep N (A', B', D') (A, B, D)).m00 := by
    show Z.add (Z.mul (D : Int) (D' : Int)) (Z.mul Z.zero Z.zero) = Z.add (Z.mul (D' : Int) (D : Int)) (Z.mul Z.zero Z.zero)
    lib_ring
  have e3 : (Ep N (A, B, D) (A', B', D')).m11 = (Ep N (A', B', D') (A, B, D)).m11 := by
    show Z.add (Z.mul (Z.neg (Z.mul (N : Int) (B : Int))) (Z.neg (B' : Int))) (Z.mul (A : Int) (A' : Int))
      = Z.add (Z.mul (Z.neg (Z.mul (N : Int) (B' : Int))) (Z.neg (B : Int))) (Z.mul (A' : Int) (A : Int))
    lib_ring
  -- off-diagonal: −D B' against −N B' D
  have e1 : LibIntDvdB.idvB (n + 1) (Ep N (A, B, D) (A', B', D')).m01
      = LibIntDvdB.idvB (n + 1) (Ep N (A', B', D') (A, B, D)).m10 := by
    show LibIntDvdB.idvB (n + 1) (Z.add (Z.mul (D : Int) (Z.neg (B' : Int))) (Z.mul Z.zero (A' : Int)))
      = LibIntDvdB.idvB (n + 1) (Z.add (Z.mul (Z.neg (Z.mul (N : Int) (B' : Int))) (D : Int)) (Z.mul (A' : Int) Z.zero))
    rw [show Z.add (Z.mul (Z.neg (Z.mul (N : Int) (B' : Int))) (D : Int)) (Z.mul (A' : Int) Z.zero)
        = Z.mul (N : Int) (Z.add (Z.mul (D : Int) (Z.neg (B' : Int))) (Z.mul Z.zero (A' : Int))) by lib_ring,
      idvB_N n N u v huv]
  have e2 : LibIntDvdB.idvB (n + 1) (Ep N (A, B, D) (A', B', D')).m10
      = LibIntDvdB.idvB (n + 1) (Ep N (A', B', D') (A, B, D)).m01 := by
    show LibIntDvdB.idvB (n + 1) (Z.add (Z.mul (Z.neg (Z.mul (N : Int) (B : Int))) (D' : Int)) (Z.mul (A : Int) Z.zero))
      = LibIntDvdB.idvB (n + 1) (Z.add (Z.mul (D' : Int) (Z.neg (B : Int))) (Z.mul Z.zero (A : Int)))
    rw [show Z.add (Z.mul (Z.neg (Z.mul (N : Int) (B : Int))) (D' : Int)) (Z.mul (A : Int) Z.zero)
        = Z.mul (N : Int) (Z.add (Z.mul (D' : Int) (Z.neg (B : Int))) (Z.mul Z.zero (A : Int))) by lib_ring,
      idvB_N n N u v huv]
  show (validB n (A, B, D) && (validB n (A', B', D') && divAll (n + 1) (Ep N (A, B, D) (A', B', D'))))
    = (validB n (A', B', D') && (validB n (A, B, D) && divAll (n + 1) (Ep N (A', B', D') (A, B, D))))
  unfold divAll
  rw [e0, e3, e1, e2, swap_mid (LibIntDvdB.idvB (n + 1) (Ep N (A', B', D') (A, B, D)).m00)]
  cases validB n (A, B, D) <;> cases validB n (A', B', D') <;> rfl

/-- The factor g of M_x = g U_y lies in Gamma_0(N). -/
theorem g0_of_rel (n N : Nat) (u v : Int) (huv : Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v (N : Int)) = Z.one)
    (x y : Tri) (hy : validB n y = true) (g : M2 Int) (hg : det2 Z g = Z.one) (e : Mx N x = mmul Z g (Ut y)) :
    G0 Z (N : Int) g := by
  refine ⟨hg, ?_⟩
  obtain ⟨A', B', D'⟩ := y
  have hAD := (valid_spec hy).1
  have hc : Z.neg (Z.mul (N : Int) (x.2.1 : Int)) = Z.mul g.m10 (A' : Int) := by
    have := congrArg M2.m10 e
    calc Z.neg (Z.mul (N : Int) (x.2.1 : Int)) = (Mx N x).m10 := rfl
      _ = Z.add (Z.mul g.m10 (A' : Int)) (Z.mul g.m11 Z.zero) := this
      _ = _ := by lib_ring
  -- u (n+1) + v N = 1 with n + 1 = A' D'
  have hn : ((n + 1 : Nat) : Int) = Z.mul (A' : Int) (D' : Int) := by rw [← hAD]; rfl
  refine ⟨Z.add (Z.neg (Z.mul (Z.mul u (D' : Int)) (x.2.1 : Int))) (Z.mul v g.m10), ?_⟩
  calc g.m10 = Z.mul g.m10 (Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v (N : Int))) := by rw [huv]; lib_ring
    _ = Z.add (Z.mul (Z.mul u (D' : Int)) (Z.mul g.m10 (A' : Int))) (Z.mul (N : Int) (Z.mul v g.m10)) := by
        rw [hn]; lib_ring
    _ = Z.add (Z.mul (Z.mul u (D' : Int)) (Z.neg (Z.mul (N : Int) (x.2.1 : Int)))) (Z.mul (N : Int) (Z.mul v g.m10)) := by
        rw [hc]
    _ = _ := by lib_ring

/-- **Each valid x has exactly one partner.** -/
theorem count_F (n N : Nat) (x : Tri) (hx : validB n x = true) {R : Type} (K : CSemi R) :
    sum K (fun y => indK K (rF n N x y)) (box (n + 2)) = K.one := by
  obtain ⟨γ, hγ, A', B', D', e0, hAD', hB'⟩ := hecke_rep (Mx N x) n (det_Mx hx)
  have hγ1 : det2 Z γ = Z.one := gen_det1 hγ
  have hg0 : det2 Z (adj2 Z γ) = Z.one := by rw [LibGamma0.det_adj]; exact hγ1
  have e : Mx N x = mmul Z (adj2 Z γ) (Ut (A', B', D')) := by
    show Mx N x = mmul Z (adj2 Z γ) ⟨(A' : Int), (B' : Int), Z.zero, (D' : Int)⟩
    rw [← e0, ← mmul_assoc, LibGamma0Coset.adj_mul_self Z γ hγ1, id_mul]
  have hy0 : validB n (A', B', D') = true := valid_mk hAD' hB'
  have pt : ∀ y, rF n N x y = decide (y = (A', B', D')) := fun y => by
    cases hr : rF n N x y with
    | true =>
      have hvy := valid_spec (and_l (and_r hr))
      obtain ⟨g1, hg1, e1⟩ := rel_of_div (Mx N x) (det_Mx hx) (and_l (and_r hr)) (and_r (and_r hr))
      have e2 : mmul Z (mmul Z (adj2 Z g1) (adj2 Z γ)) (Ut (A', B', D')) = Ut y := by
        rw [mmul_assoc, ← e, e1, ← mmul_assoc, LibGamma0Coset.adj_mul_self Z g1 hg1, id_mul]
      have hdet : det2 Z (mmul Z (adj2 Z g1) (adj2 Z γ)) = Z.one := by
        rw [det_mul, LibGamma0.det_adj, hg1, hg0]; lib_ring
      obtain ⟨y1, y2, y3⟩ := y
      obtain ⟨u1, u2, u3⟩ := hecke_unique _ hdet A' B' D' y1 y2 y3 (pos_l hAD') hB' hvy.2 e2
      subst u1; subst u2; subst u3
      exact (decide_eq_true rfl).symm
    | false =>
      refine (decide_eq_false (fun he => ?_)).symm
      subst he
      have : rF n N x (A', B', D') = true := and_mk hx (and_mk hy0 (div_of_rel (Mx N x) (adj2 Z γ) hy0 e))
      rw [hr] at this
      exact Bool.noConfusion this
  rw [sum_ext K _ _ (fun y => by rw [pt y])]
  have hb := in_box hy0
  exact onehot_box K (n + 2) A' B' D' hb.1 hb.2.1 hb.2.2

section
variable {V : Type} (K : CRing V)

/-- **T_n commutes with W_N** on Gamma_0(N)-invariant f, for (n + 1, N) = 1. -/
theorem tn_fricke (n N : Nat) (u v : Int) (huv : Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v (N : Int)) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (N : Int) γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Tlat K n (fun w => f (actC K (W (N : Int)) w)) ω = Tlat K n f (actC K (W (N : Int)) ω) := by
  show sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB n x)) (f (actC K (W (N : Int)) (actC K (Ut x) ω)))) (box (n + 2))
    = sum (toSemi K) (fun y => K.mul (indK (toSemi K) (validB n y)) (f (actC K (Ut y) (actC K (W (N : Int)) ω)))) (box (n + 2))
  have lhs : ∀ x, f (actC K (W (N : Int)) (actC K (Ut x) ω)) = f (actC K (Mx N x) (actC K (W (N : Int)) ω)) := fun x => by
    rw [← actC_mul, ← actC_mul, mx_W]
  rw [sum_ext (toSemi K) _ _ (fun x => by rw [lhs x])]
  refine rel_sum' (toSemi K) (rF n N) (box (n + 2)) (box (n + 2)) _ _ (fun x => ?_) (fun y => ?_) (fun x y h => ?_)
  · cases hx : validB n x with
    | true => rw [count_F n N x hx]; show K.mul K.one _ = _; lib_ring
    | false =>
      rw [show indK (toSemi K) false = K.zero from rfl]
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _; lib_ring
  · cases hy : validB n y with
    | true =>
      rw [sum_ext (toSemi K) _ _ (fun x => by rw [rF_symm n N u v huv x y]), count_F n N y hy]
      show K.mul K.one _ = _; lib_ring
    | false =>
      rw [show indK (toSemi K) false = K.zero from rfl]
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _; lib_ring
  · have hx := and_l h
    have hy := and_l (and_r h)
    obtain ⟨g, hg, e⟩ := rel_of_div (Mx N x) (det_Mx hx) hy (and_r (and_r h))
    have hg0 := g0_of_rel n N u v huv x y hy g hg e
    show K.mul (indK (toSemi K) (validB n x)) _ = K.mul (indK (toSemi K) (validB n y)) _
    rw [hx, hy, e, actC_mul, hf g hg0]
end

end LibTlatTnFricke

#print axioms LibTlatTnFricke.mx_W
#print axioms LibTlatTnFricke.det_Mx
#print axioms LibTlatTnFricke.rel_of_div
#print axioms LibTlatTnFricke.div_of_rel
#print axioms LibTlatTnFricke.idvB_N
#print axioms LibTlatTnFricke.swap_mid
#print axioms LibTlatTnFricke.rF_symm
#print axioms LibTlatTnFricke.g0_of_rel
#print axioms LibTlatTnFricke.count_F
#print axioms LibTlatTnFricke.tn_fricke
