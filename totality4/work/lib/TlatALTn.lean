/-
  lib/TlatALTn.lean — T46 shared library: the Hecke operator T_n commutes with an Atkin–Lehner matrix W_Q
  (lib/TlatAL; N = Q M, Q a x w − y M z = 1 written with entries a, b, c, d) on Gamma_0(N)-invariant lattice
  functions when (n, N) = 1. This generalises lib/TlatTnFricke (W_N).
  For a representative U_X = [[A, B], [0, D]] the matrix P_X = W_Q U_X adj(W_Q) / Q is integral (lib/TlatAL.gq with
  lower left 0) and W_Q U_X = P_X W_Q. The relation "n divides every entry of P_X adj(U_Y)" pairs each X with exactly
  one Y (as in lib/TlatTnFricke, any P of determinant n works). Instead of a symmetry, a duality with the adjoint
  W'_Q = adj(W_Q) (again an Atkin–Lehner matrix, W'_Q W_Q = Q I) pairs each Y with exactly one X:
  P_X = g U_Y with g ∈ Gamma_0(N) gives Q P'_Y = Q g' U_X, and Q cancels.
    Wm, Wd, Px, relW       W_Q, its adjoint, P_X and the relation
    px_move, det_Px        W_Q U_X = P_X W_Q, det P_X = n
    count_P                any P of determinant n: exactly one Y with n | P adj(U_Y)
    g0_P                   P = g U_Y, N | P_10, (n, N) = 1 ⇒ g ∈ Gamma_0(N)
    wd_wm, sq_cancel       W'_Q W_Q = Q I; P (Q I) = P' (Q I) ⇒ P = P'
    dual_imp, rel_dual     the relation for W_Q at (X, Y) equals the relation for W'_Q at (Y, X)
    tn_al                  T_n (f ∘ W_Q) = (T_n f) ∘ W_Q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatAL2
import lib.TlatTnFricke

namespace LibTlatALTn
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeLattice
  LibGamma0 LibHeckeAct LibHeckeSum LibHeckeBox LibHeckeRep LibHeckeUniq LibTlatAL LibTlatTnFricke

/-- W_Q = [[Q a, b], [Q M c, Q d]]. -/
def Wm (Q : Nat) (M a b c d : Int) : M2 Int := WQ (Q : Int) M a b c d
/-- P_X = W_Q U_X adj(W_Q) / Q. -/
def Px (Q : Nat) (M a b c d : Int) (X : Tri) : M2 Int := gq (Q : Int) M a b c d (X.1 : Int) (X.2.1 : Int) Z.zero (X.2.2 : Int)
def relW (n Q : Nat) (M a b c d : Int) (X Y : Tri) : Bool :=
  validB n X && (validB n Y && divAll (n + 1) (mmul Z (Px Q M a b c d X) (adj2 Z (Ut Y))))

theorem ut_form (Q : Nat) (M : Int) (X : Tri) :
    Ut X = (⟨(X.1 : Int), (X.2.1 : Int), Z.mul (Z.mul (Q : Int) M) Z.zero, (X.2.2 : Int)⟩ : M2 Int) := by
  apply m2_ext
  · rfl
  · rfl
  · show Z.zero = Z.mul (Z.mul (Q : Int) M) Z.zero; lib_ring
  · rfl

theorem px_move (Q : Nat) (M a b c d : Int) (h : sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c) = Z.one)
    (X : Tri) : mmul Z (Wm Q M a b c d) (Ut X) = mmul Z (Px Q M a b c d X) (Wm Q M a b c d) := by
  rw [ut_form Q M X]; exact al_move (Q : Int) M a b c d _ _ _ _ h

theorem det_Px (n Q : Nat) (M a b c d : Int) (h : sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c) = Z.one)
    {X : Tri} (hx : validB n X = true) : det2 Z (Px Q M a b c d X) = ((n + 1 : Nat) : Int) := by
  have hm : ((n + 1 : Nat) : Int) = Z.mul (X.1 : Int) (X.2.2 : Int) := by rw [← (valid_spec hx).1]; rfl
  show Z.add (Z.mul (Px Q M a b c d X).m00 (Px Q M a b c d X).m11)
    (Z.neg (Z.mul (Px Q M a b c d X).m01 (Px Q M a b c d X).m10)) = _
  calc _ = Z.mul (Z.mul (sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c))
              (sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c)))
            (Z.add (Z.mul (X.1 : Int) (X.2.2 : Int)) (Z.neg (Z.mul (X.2.1 : Int) (Z.mul (Z.mul (Q : Int) M) Z.zero)))) := by
          simp only [Px, gq]; lib_ring
    _ = _ := by rw [h, hm]; lib_ring

/-- **Any P of determinant n + 1 has exactly one partner Y.** -/
theorem count_P (n : Nat) (P : M2 Int) (hP : det2 Z P = ((n + 1 : Nat) : Int)) {R : Type} (K : CSemi R) :
    sum K (fun y => indK K (validB n y && divAll (n + 1) (mmul Z P (adj2 Z (Ut y))))) (box (n + 2)) = K.one := by
  obtain ⟨γ, hγ, A', B', D', e0, hAD', hB'⟩ := hecke_rep P n hP
  have hγ1 : det2 Z γ = Z.one := gen_det1 hγ
  have hg0 : det2 Z (adj2 Z γ) = Z.one := by rw [LibGamma0.det_adj]; exact hγ1
  have e : P = mmul Z (adj2 Z γ) (Ut (A', B', D')) := by
    show P = mmul Z (adj2 Z γ) ⟨(A' : Int), (B' : Int), Z.zero, (D' : Int)⟩
    rw [← e0, ← mmul_assoc, LibGamma0Coset.adj_mul_self Z γ hγ1, id_mul]
  have hy0 : validB n (A', B', D') = true := valid_mk hAD' hB'
  have pt : ∀ y, (validB n y && divAll (n + 1) (mmul Z P (adj2 Z (Ut y)))) = decide (y = (A', B', D')) := fun y => by
    cases hr : (validB n y && divAll (n + 1) (mmul Z P (adj2 Z (Ut y)))) with
    | true =>
      have hvy := valid_spec (and_l hr)
      obtain ⟨g1, hg1, e1⟩ := rel_of_div P hP (and_l hr) (and_r hr)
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
      have : (validB n (A', B', D') && divAll (n + 1) (mmul Z P (adj2 Z (Ut (A', B', D'))))) = true :=
        and_mk hy0 (div_of_rel P (adj2 Z γ) hy0 e)
      rw [hr] at this
      exact Bool.noConfusion this
  rw [sum_ext K _ _ (fun y => by rw [pt y])]
  have hb := in_box hy0
  exact onehot_box K (n + 2) A' B' D' hb.1 hb.2.1 hb.2.2

theorem count_W (n Q : Nat) (M a b c d : Int) (h : sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c) = Z.one)
    (X : Tri) (hx : validB n X = true) {R : Type} (K : CSemi R) :
    sum K (fun y => indK K (relW n Q M a b c d X y)) (box (n + 2)) = K.one := by
  have e : ∀ y, relW n Q M a b c d X y = (validB n y && divAll (n + 1) (mmul Z (Px Q M a b c d X) (adj2 Z (Ut y)))) :=
    fun y => by show (validB n X && _) = _; rw [hx]; rfl
  rw [sum_ext K _ _ (fun y => by rw [e y])]
  exact count_P n _ (det_Px n Q M a b c d h hx) K

/-- **The factor lies in Gamma_0(N)** when N divides the lower left entry of P and (n + 1, N) = 1. -/
theorem g0_P (n : Nat) (Nn t u v : Int) (huv : Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v Nn) = Z.one)
    (P : M2 Int) (hP : P.m10 = Z.mul Nn t) (y : Tri) (hy : validB n y = true) (g : M2 Int) (hg : det2 Z g = Z.one)
    (e : P = mmul Z g (Ut y)) : G0 Z Nn g := by
  refine ⟨hg, ?_⟩
  obtain ⟨A', B', D'⟩ := y
  have hAD := (valid_spec hy).1
  have hc : Z.mul Nn t = Z.mul g.m10 (A' : Int) := by
    have := congrArg M2.m10 e
    calc Z.mul Nn t = P.m10 := hP.symm
      _ = Z.add (Z.mul g.m10 (A' : Int)) (Z.mul g.m11 Z.zero) := this
      _ = _ := by lib_ring
  have hn : ((n + 1 : Nat) : Int) = Z.mul (A' : Int) (D' : Int) := by rw [← hAD]; rfl
  refine ⟨Z.add (Z.mul (Z.mul u (D' : Int)) t) (Z.mul v g.m10), ?_⟩
  calc g.m10 = Z.mul g.m10 (Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v Nn)) := by rw [huv]; lib_ring
    _ = Z.add (Z.mul (Z.mul u (D' : Int)) (Z.mul g.m10 (A' : Int))) (Z.mul Nn (Z.mul v g.m10)) := by rw [hn]; lib_ring
    _ = Z.add (Z.mul (Z.mul u (D' : Int)) (Z.mul Nn t)) (Z.mul Nn (Z.mul v g.m10)) := by rw [hc]
    _ = _ := by lib_ring

/-- The scalar matrix Q I. -/
def sQ (Q : Nat) : M2 Int := ⟨(Q : Int), Z.zero, Z.zero, (Q : Int)⟩

/-- W'_Q W_Q = Q I with W'_Q = adj(W_Q) = [[Q d, −b], [−Q M c, Q a]]. -/
theorem wd_wm (Q : Nat) (M a b c d : Int) (h : sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c) = Z.one) :
    mmul Z (Wm Q M d (Z.neg b) (Z.neg c) a) (Wm Q M a b c d) = sQ Q := by
  apply m2_ext
  · show Z.add (Z.mul (Z.mul (Q : Int) d) (Z.mul (Q : Int) a)) (Z.mul (Z.neg b) (Z.mul (Z.mul (Q : Int) M) c)) = (Q : Int)
    calc _ = Z.mul (Q : Int) (sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c)) := by lib_ring
      _ = _ := by rw [h]; lib_ring
  · show Z.add (Z.mul (Z.mul (Q : Int) d) b) (Z.mul (Z.neg b) (Z.mul (Q : Int) d)) = Z.zero; lib_ring
  · show Z.add (Z.mul (Z.mul (Z.mul (Q : Int) M) (Z.neg c)) (Z.mul (Q : Int) a))
        (Z.mul (Z.mul (Q : Int) a) (Z.mul (Z.mul (Q : Int) M) c)) = Z.zero; lib_ring
  · show Z.add (Z.mul (Z.mul (Z.mul (Q : Int) M) (Z.neg c)) b) (Z.mul (Z.mul (Q : Int) a) (Z.mul (Q : Int) d)) = (Q : Int)
    calc _ = Z.mul (Q : Int) (sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c)) := by lib_ring
      _ = _ := by rw [h]; lib_ring

theorem sq_right (Q : Nat) (P : M2 Int) :
    mmul Z P (sQ Q) = ⟨Z.mul P.m00 (Q : Int), Z.mul P.m01 (Q : Int), Z.mul P.m10 (Q : Int), Z.mul P.m11 (Q : Int)⟩ := by
  apply m2_ext <;> (simp only [mmul, sQ]; lib_ring)

theorem sq_comm (Q : Nat) (P : M2 Int) : mmul Z (sQ Q) P = mmul Z P (sQ Q) := by
  apply m2_ext <;> (simp only [mmul, sQ]; lib_ring)

theorem sq_cancel (Q : Nat) (hQ : 0 < Q) (P P' : M2 Int) (e : mmul Z P (sQ Q) = mmul Z P' (sQ Q)) : P = P' := by
  rw [sq_right, sq_right] at e
  apply m2_ext
  · exact cancel 0 Q hQ _ _ (congrArg M2.m00 e)
  · exact cancel 0 Q hQ _ _ (congrArg M2.m01 e)
  · exact cancel 0 Q hQ _ _ (congrArg M2.m10 e)
  · exact cancel 0 Q hQ _ _ (congrArg M2.m11 e)

theorem dual_h (Q : Nat) (M a b c d : Int) (h : sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c) = Z.one) :
    sub Z (Z.mul (Z.mul (Q : Int) d) a) (Z.mul (Z.mul (Z.neg b) M) (Z.neg c)) = Z.one :=
  calc _ = sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c) := by unfold sub; lib_ring
    _ = Z.one := h

/-- **Duality**: the W_Q relation at (X, Y) implies the W'_Q relation at (Y, X). -/
theorem dual_imp (n Q : Nat) (hQ : 0 < Q) (M a b c d u v : Int)
    (h : sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c) = Z.one)
    (huv : Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v (Z.mul (Q : Int) M)) = Z.one)
    (X Y : Tri) (hr : relW n Q M a b c d X Y = true) : relW n Q M d (Z.neg b) (Z.neg c) a Y X = true := by
  have hx := and_l hr
  have hy := and_l (and_r hr)
  obtain ⟨g, hg, e⟩ := rel_of_div (Px Q M a b c d X) (det_Px n Q M a b c d h hx) hy (and_r (and_r hr))
  have hg0 : G0 Z (Z.mul (Q : Int) M) g :=
    g0_P n (Z.mul (Q : Int) M) _ u v huv (Px Q M a b c d X) rfl Y hy g hg e
  obtain ⟨g00, g01, g10, g11⟩ := g
  obtain ⟨k, hk⟩ := hg0.2
  have hk' : g10 = Z.mul (Z.mul (Q : Int) M) k := hk
  have hag : adj2 Z (⟨g00, g01, g10, g11⟩ : M2 Int) = ⟨g11, Z.neg g01, Z.mul (Z.mul (Q : Int) M) (Z.neg k), g00⟩ := by
    apply m2_ext
    · rfl
    · rfl
    · show Z.neg g10 = Z.mul (Z.mul (Q : Int) M) (Z.neg k); rw [hk']; lib_ring
    · rfl
  have hd := dual_h Q M a b c d h
  have hdag : G0 Z (Z.mul (Q : Int) M) (⟨g11, Z.neg g01, Z.mul (Z.mul (Q : Int) M) (Z.neg k), g00⟩ : M2 Int) := by
    refine ⟨?_, ⟨Z.neg k, rfl⟩⟩
    rw [← hag, LibGamma0.det_adj]; exact hg
  have hmove := al_move (Q : Int) M d (Z.neg b) (Z.neg c) a g11 (Z.neg g01) (Z.neg k) g00 hd
  have hg2 := (al_g0 (Q : Int) M d (Z.neg b) (Z.neg c) a g11 (Z.neg g01) (Z.neg k) g00 hd hdag).1
  have eY : Ut Y = mmul Z (adj2 Z ⟨g00, g01, g10, g11⟩) (Px Q M a b c d X) := by
    rw [e, ← mmul_assoc, LibGamma0Coset.adj_mul_self Z _ hg, id_mul]
  rw [hag] at eY
  have key : mmul Z (Px Q M d (Z.neg b) (Z.neg c) a Y) (sQ Q)
      = mmul Z (mmul Z (gq (Q : Int) M d (Z.neg b) (Z.neg c) a g11 (Z.neg g01) (Z.neg k) g00) (Ut X)) (sQ Q) := by
    calc mmul Z (Px Q M d (Z.neg b) (Z.neg c) a Y) (sQ Q)
        = mmul Z (Px Q M d (Z.neg b) (Z.neg c) a Y) (mmul Z (Wm Q M d (Z.neg b) (Z.neg c) a) (Wm Q M a b c d)) := by
          rw [wd_wm Q M a b c d h]
      _ = mmul Z (mmul Z (Px Q M d (Z.neg b) (Z.neg c) a Y) (Wm Q M d (Z.neg b) (Z.neg c) a)) (Wm Q M a b c d) := by
          rw [mmul_assoc]
      _ = mmul Z (mmul Z (Wm Q M d (Z.neg b) (Z.neg c) a) (Ut Y)) (Wm Q M a b c d) := by
          rw [px_move Q M d (Z.neg b) (Z.neg c) a hd Y]
      _ = mmul Z (mmul Z (Wm Q M d (Z.neg b) (Z.neg c) a) (mmul Z ⟨g11, Z.neg g01, Z.mul (Z.mul (Q : Int) M) (Z.neg k), g00⟩
            (Px Q M a b c d X))) (Wm Q M a b c d) := by rw [← eY]
      _ = mmul Z (mmul Z (Wm Q M d (Z.neg b) (Z.neg c) a) ⟨g11, Z.neg g01, Z.mul (Z.mul (Q : Int) M) (Z.neg k), g00⟩)
            (mmul Z (Px Q M a b c d X) (Wm Q M a b c d)) := by rw [mmul_assoc, mmul_assoc, mmul_assoc]
      _ = mmul Z (mmul Z (Wm Q M d (Z.neg b) (Z.neg c) a) ⟨g11, Z.neg g01, Z.mul (Z.mul (Q : Int) M) (Z.neg k), g00⟩)
            (mmul Z (Wm Q M a b c d) (Ut X)) := by rw [px_move Q M a b c d h X]
      _ = mmul Z (mmul Z (gq (Q : Int) M d (Z.neg b) (Z.neg c) a g11 (Z.neg g01) (Z.neg k) g00)
            (Wm Q M d (Z.neg b) (Z.neg c) a)) (mmul Z (Wm Q M a b c d) (Ut X)) := by
          show mmul Z (mmul Z (WQ (Q : Int) M d (Z.neg b) (Z.neg c) a) _) _ = _
          rw [hmove]; rfl
      _ = mmul Z (gq (Q : Int) M d (Z.neg b) (Z.neg c) a g11 (Z.neg g01) (Z.neg k) g00)
            (mmul Z (mmul Z (Wm Q M d (Z.neg b) (Z.neg c) a) (Wm Q M a b c d)) (Ut X)) := by
          rw [mmul_assoc, ← mmul_assoc Z (Wm Q M d (Z.neg b) (Z.neg c) a)]
      _ = mmul Z (gq (Q : Int) M d (Z.neg b) (Z.neg c) a g11 (Z.neg g01) (Z.neg k) g00) (mmul Z (sQ Q) (Ut X)) := by
          rw [wd_wm Q M a b c d h]
      _ = _ := by rw [sq_comm, ← mmul_assoc]
  have e' := sq_cancel Q hQ _ _ key
  exact and_mk hy (and_mk hx (div_of_rel _ _ hx e'))

theorem nn (b : Int) : Z.neg (Z.neg b) = b := by lib_ring

/-- **The relation for W_Q at (X, Y) equals the relation for W'_Q at (Y, X).** -/
theorem rel_dual (n Q : Nat) (hQ : 0 < Q) (M a b c d u v : Int)
    (h : sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c) = Z.one)
    (huv : Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v (Z.mul (Q : Int) M)) = Z.one) (X Y : Tri) :
    relW n Q M a b c d X Y = relW n Q M d (Z.neg b) (Z.neg c) a Y X := by
  cases h1 : relW n Q M a b c d X Y with
  | true => exact (dual_imp n Q hQ M a b c d u v h huv X Y h1).symm
  | false =>
    cases h2 : relW n Q M d (Z.neg b) (Z.neg c) a Y X with
    | false => rfl
    | true =>
      have := dual_imp n Q hQ M d (Z.neg b) (Z.neg c) a u v (dual_h Q M a b c d h) huv Y X h2
      rw [nn, nn] at this
      rw [h1] at this; exact Bool.noConfusion this

section
variable {V : Type} (K : CRing V)

/-- **T_n commutes with W_Q** on Gamma_0(N)-invariant f, N = Q M, for (n + 1, N) = 1. -/
theorem tn_al (n Q : Nat) (hQ : 0 < Q) (M a b c d u v : Int)
    (h : sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c) = Z.one)
    (huv : Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v (Z.mul (Q : Int) M)) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (Z.mul (Q : Int) M) γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Tlat K n (fun w => f (actC K (Wm Q M a b c d) w)) ω = Tlat K n f (actC K (Wm Q M a b c d) ω) := by
  show sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB n x)) (f (actC K (Wm Q M a b c d) (actC K (Ut x) ω)))) (box (n + 2))
    = sum (toSemi K) (fun y => K.mul (indK (toSemi K) (validB n y)) (f (actC K (Ut y) (actC K (Wm Q M a b c d) ω)))) (box (n + 2))
  have lhs : ∀ x, f (actC K (Wm Q M a b c d) (actC K (Ut x) ω))
      = f (actC K (Px Q M a b c d x) (actC K (Wm Q M a b c d) ω)) := fun x => by
    rw [← actC_mul, ← actC_mul, px_move Q M a b c d h]
  rw [sum_ext (toSemi K) _ _ (fun x => by rw [lhs x])]
  refine rel_sum' (toSemi K) (relW n Q M a b c d) (box (n + 2)) (box (n + 2)) _ _ (fun x => ?_) (fun y => ?_) (fun x y hr => ?_)
  · cases hx : validB n x with
    | true => rw [count_W n Q M a b c d h x hx]; show K.mul K.one _ = _; lib_ring
    | false =>
      rw [show indK (toSemi K) false = K.zero from rfl]
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _; lib_ring
  · cases hy : validB n y with
    | true =>
      rw [sum_ext (toSemi K) _ _ (fun x => by rw [rel_dual n Q hQ M a b c d u v h huv x y]),
        count_W n Q M d (Z.neg b) (Z.neg c) a (dual_h Q M a b c d h) y hy]
      show K.mul K.one _ = _; lib_ring
    | false =>
      rw [show indK (toSemi K) false = K.zero from rfl]
      show K.mul _ (K.mul K.zero _) = K.mul K.zero _; lib_ring
  · have hx := and_l hr
    have hy := and_l (and_r hr)
    obtain ⟨g, hg, e⟩ := rel_of_div (Px Q M a b c d x) (det_Px n Q M a b c d h hx) hy (and_r (and_r hr))
    have hg0 := g0_P n (Z.mul (Q : Int) M) _ u v huv (Px Q M a b c d x) rfl y hy g hg e
    show K.mul (indK (toSemi K) (validB n x)) _ = K.mul (indK (toSemi K) (validB n y)) _
    rw [hx, hy, e, actC_mul, hf g hg0]
end

end LibTlatALTn

#print axioms LibTlatALTn.ut_form
#print axioms LibTlatALTn.px_move
#print axioms LibTlatALTn.det_Px
#print axioms LibTlatALTn.count_P
#print axioms LibTlatALTn.count_W
#print axioms LibTlatALTn.g0_P
#print axioms LibTlatALTn.wd_wm
#print axioms LibTlatALTn.sq_right
#print axioms LibTlatALTn.sq_comm
#print axioms LibTlatALTn.sq_cancel
#print axioms LibTlatALTn.dual_h
#print axioms LibTlatALTn.dual_imp
#print axioms LibTlatALTn.nn
#print axioms LibTlatALTn.rel_dual
#print axioms LibTlatALTn.tn_al
