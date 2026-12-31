/-
  lib/G61R2Defs.lean — T46 shared library (G1374k, L1–L2): the G61 r = 2 certificate as a Lean sum, and its nonnegativity.

  N = n+1, Q_i = A_iA_(N−i) etc. come later; here:
    peval l u v w     Σ_(c,i,j,k) ∈ l  c · u^i v^j w^k   (u, v, w natural numbers cast into R)
    P0L … P5L          the six coefficient polynomials of work/certs/g61_r2/CERT.txt (PD interior / a = 1 / a+b = N, DD likewise)
    alpha, beta        piecewise coefficients (decide indicators, no if)
    dl A a b           A_a A_b − A_(a−1) A_(b+1)
    rhs A N            Σ_(a,b ≤ N) [1 ≤ a ≤ b ≤ N] alpha · A_(N−b)A_(N−a) dl a b + [1 ≤ a ≤ b, a+b ≤ N, b+1 ≤ N] beta · dl a b · dl (N−b) (N−a)
    rhs_nn             A ≥ 0 log-concave (Inner) ⇒ rhs ≥ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GridSym8
import lib.DPFin
import lib.LCHeat
import lib.SelfConvNB1

namespace LibG61R2
open DetChain LibRing LibSum LibSemi YMChain LibPascalLC LibGridSym8

variable {R : Type} (K : CRing R) (O : ORing K)

def term (t : Nat × Nat × Nat × Nat) (u v w : Nat) : R :=
  K.mul (castN K t.1) (K.mul (pw K (castN K u) t.2.1) (K.mul (pw K (castN K v) t.2.2.1) (pw K (castN K w) t.2.2.2)))

def peval : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → R
  | [], _, _, _ => K.zero
  | t :: l, u, v, w => K.add (term K t u v w) (peval l u v w)

theorem pw_nn (a : R) (ha : O.le K.zero a) : ∀ n, O.le K.zero (pw K a n)
  | 0 => by
    have h := LibLCHeat.castN_nonneg K O 1
    exact congr_le K O rfl (by show K.add K.one K.zero = K.one; lib_ring) h
  | n + 1 => by
    show O.le K.zero (K.mul (pw K a n) a)
    exact O.mul_nonneg _ _ (pw_nn a ha n) ha

theorem add_nn (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) :=
  congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)

theorem peval_nn : ∀ (l : List (Nat × Nat × Nat × Nat)) (u v w : Nat), O.le K.zero (peval K l u v w)
  | [], _, _, _ => O.le_refl _
  | t :: l, u, v, w => by
    show O.le K.zero (K.add (term K t u v w) (peval K l u v w))
    apply add_nn K O _ _ _ (peval_nn l u v w)
    unfold term
    have c := LibLCHeat.castN_nonneg K O
    exact O.mul_nonneg _ _ (c _) (O.mul_nonneg _ _ (pw_nn K O _ (c _) _) (O.mul_nonneg _ _ (pw_nn K O _ (c _) _) (pw_nn K O _ (c _) _)))

theorem ind_nn (b : Bool) : O.le K.zero (ind K b) := by
  cases b
  · exact O.le_refl _
  · have h := LibLCHeat.castN_nonneg K O 1
    exact congr_le K O rfl (by show K.add K.one K.zero = K.one; lib_ring) h

theorem ind_mul_nn (b : Bool) (x : R) (h : b = true → O.le K.zero x) : O.le K.zero (K.mul (ind K b) x) := by
  cases b
  · exact congr_le K O rfl (by show K.zero = K.mul K.zero x; lib_ring) (O.le_refl K.zero)
  · exact congr_le K O rfl (by show x = K.mul K.one x; lib_ring) (h rfl)

def P0L : List (Nat × Nat × Nat × Nat) := [(342, 0, 0, 0), (32, 0, 0, 1), (98, 0, 0, 2), (468, 0, 1, 0), (48, 0, 1, 2), (142, 0, 2, 0), (8, 0, 3, 0), (504, 1, 0, 0), (16, 1, 0, 1), (72, 1, 0, 2), (668, 1, 1, 0), (24, 1, 1, 2), (184, 1, 2, 0), (12, 1, 3, 0), (262, 2, 0, 0), (12, 2, 0, 2), (328, 2, 1, 0), (72, 2, 2, 0), (4, 2, 3, 0), (56, 3, 0, 0), (64, 3, 1, 0), (8, 3, 2, 0), (4, 4, 0, 0), (4, 4, 1, 0)]
def P1L : List (Nat × Nat × Nat × Nat) := [(48, 0, 0, 0), (16, 0, 0, 1), (38, 0, 0, 2), (68, 0, 1, 0), (24, 0, 1, 2), (22, 0, 2, 0)]
def P2L : List (Nat × Nat × Nat × Nat) := [(750, 0, 0, 0), (572, 0, 1, 0), (94, 0, 2, 0), (1136, 1, 0, 0), (768, 1, 1, 0), (96, 1, 2, 0), (620, 2, 0, 0), (336, 2, 1, 0), (24, 2, 2, 0), (144, 3, 0, 0), (48, 3, 1, 0), (12, 4, 0, 0)]
def P3L : List (Nat × Nat × Nat × Nat) := [(10968, 0, 0, 0), (11540, 0, 0, 1), (4254, 0, 0, 2), (632, 0, 0, 3), (32, 0, 0, 4), (6396, 0, 1, 0), (6112, 0, 1, 1), (1928, 0, 1, 2), (224, 0, 1, 3), (8, 0, 1, 4), (1138, 0, 2, 0), (968, 0, 2, 1), (240, 0, 2, 2), (16, 0, 2, 3), (64, 0, 3, 0), (48, 0, 3, 1), (8, 0, 3, 2), (20708, 1, 0, 0), (17812, 1, 0, 1), (5288, 1, 0, 2), (612, 1, 0, 3), (24, 1, 0, 4), (10836, 1, 1, 0), (8080, 1, 1, 1), (1924, 1, 1, 2), (160, 1, 1, 3), (4, 1, 1, 4), (1752, 1, 2, 0), (1092, 1, 2, 1), (184, 1, 2, 2), (8, 1, 2, 3), (96, 1, 3, 0), (48, 1, 3, 1), (4, 1, 3, 2), (15980, 2, 0, 0), (10644, 2, 0, 1), (2332, 2, 0, 2), (180, 2, 0, 3), (4, 2, 0, 4), (7244, 2, 1, 0), (3872, 2, 1, 1), (592, 2, 1, 2), (24, 2, 1, 3), (1008, 2, 2, 0), (400, 2, 2, 1), (32, 2, 2, 2), (48, 2, 3, 0), (12, 2, 3, 1), (6456, 3, 0, 0), (3088, 3, 0, 1), (432, 3, 0, 2), (16, 3, 0, 3), (2384, 3, 1, 0), (800, 3, 1, 1), (56, 3, 1, 2), (256, 3, 2, 0), (48, 3, 2, 1), (8, 3, 3, 0), (1440, 4, 0, 0), (436, 4, 0, 1), (28, 4, 0, 2), (384, 4, 1, 0), (60, 4, 1, 1), (24, 4, 2, 0), (168, 5, 0, 0), (24, 5, 0, 1), (24, 5, 1, 0), (8, 6, 0, 0)]
def P4L : List (Nat × Nat × Nat × Nat) := [(90, 0, 0, 0), (412, 0, 0, 1), (414, 0, 0, 2), (136, 0, 0, 3), (12, 0, 0, 4), (72, 0, 1, 0), (332, 0, 1, 1), (300, 0, 1, 2), (72, 0, 1, 3), (4, 0, 1, 4), (14, 0, 2, 0), (76, 0, 2, 1), (64, 0, 2, 2), (8, 0, 2, 3), (4, 0, 3, 1), (4, 0, 3, 2)]
def P5L : List (Nat × Nat × Nat × Nat) := [(1842, 0, 0, 0), (1208, 0, 1, 0), (246, 0, 2, 0), (16, 0, 3, 0), (4264, 1, 0, 0), (2558, 1, 1, 0), (486, 1, 2, 0), (32, 1, 3, 0), (4024, 2, 0, 0), (2122, 2, 1, 0), (350, 2, 2, 0), (20, 2, 3, 0), (1968, 3, 0, 0), (852, 3, 1, 0), (108, 3, 2, 0), (4, 3, 3, 0), (524, 4, 0, 0), (164, 4, 1, 0), (12, 4, 2, 0), (72, 5, 0, 0), (12, 5, 1, 0), (4, 6, 0, 0)]

def alpha (N a b : Nat) : R :=
  K.add (K.mul (ind K (decide (a = 1))) (peval K P1L 0 (b - 1) (N - b)))
    (K.add (K.mul (K.mul (ind K (decide (a ≠ 1))) (ind K (decide (a + b = N)))) (peval K P2L (a - 2) (b - a) 0))
      (K.mul (K.mul (ind K (decide (a ≠ 1))) (ind K (decide (a + b ≠ N)))) (peval K P0L (a - 2) (b - a) (N - b))))

def beta (N a b : Nat) : R :=
  K.add (K.mul (ind K (decide (a = 1))) (peval K P4L 0 (b - 1) (N - 1 - b)))
    (K.add (K.mul (K.mul (ind K (decide (a ≠ 1))) (ind K (decide (a + b = N)))) (peval K P5L (a - 2) (b - a) 0))
      (K.mul (K.mul (ind K (decide (a ≠ 1))) (ind K (decide (a + b ≠ N)))) (peval K P3L (a - 2) (b - a) (N - a - b - 1))))

theorem alpha_nn (N a b : Nat) : O.le K.zero (alpha K N a b) := by
  unfold alpha
  have i := ind_nn K O
  have p := peval_nn K O
  exact add_nn K O _ _ (O.mul_nonneg _ _ (i _) (p _ _ _ _))
    (add_nn K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (i _) (i _)) (p _ _ _ _)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (i _) (i _)) (p _ _ _ _)))

theorem beta_nn (N a b : Nat) : O.le K.zero (beta K N a b) := by
  unfold beta
  have i := ind_nn K O
  have p := peval_nn K O
  exact add_nn K O _ _ (O.mul_nonneg _ _ (i _) (p _ _ _ _))
    (add_nn K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (i _) (i _)) (p _ _ _ _)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (i _) (i _)) (p _ _ _ _)))

def dl (A : Nat → R) (a b : Nat) : R := sub K (K.mul (A a) (A b)) (K.mul (A (a - 1)) (A (b + 1)))

theorem dl_nn (A : Nat → R) (hi : LibDPFin.Inner K O A) (a b : Nat) (h1 : 1 ≤ a) (h2 : a ≤ b) : O.le K.zero (dl K A a b) := by
  obtain ⟨a', ha⟩ := LibMacMahon.exists_add h1
  obtain ⟨w, hw⟩ := LibMacMahon.exists_add h2
  have h := hi a' 1 w
  have h3 := O.add_le_add _ _ _ _ h (O.le_refl (K.neg (K.mul (A a') (A (a' + 1 + 1 + w)))))
  unfold dl sub
  rw [hw, ha, show 1 + a' - 1 = a' from LibMacMahon.sub_left' 1 a', show 1 + a' = a' + 1 by lib_nat,
    show a' + 1 + w + 1 = a' + 1 + 1 + w by lib_nat]
  exact congr_le K O (by lib_ring) (by lib_ring) h3

def pdTerm (A : Nat → R) (N a b : Nat) : R :=
  K.mul (K.mul (ind K (decide (1 ≤ a))) (K.mul (ind K (decide (a ≤ b))) (ind K (decide (b ≤ N)))))
    (K.mul (alpha K N a b) (K.mul (K.mul (A (N - b)) (A (N - a))) (dl K A a b)))

def ddTerm (A : Nat → R) (N a b : Nat) : R :=
  K.mul (K.mul (ind K (decide (1 ≤ a))) (K.mul (ind K (decide (a ≤ b))) (K.mul (ind K (decide (a + b ≤ N))) (ind K (decide (b + 1 ≤ N))))))
    (K.mul (beta K N a b) (K.mul (dl K A a b) (dl K A (N - b) (N - a))))

def rhs (A : Nat → R) (N : Nat) : R :=
  sum (toSemi K) (fun a => sum (toSemi K) (fun b => K.add (pdTerm K A N a b) (ddTerm K A N a b)) (rng (N + 1))) (rng (N + 1))

theorem pdTerm_nn (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) (N a b : Nat) :
    O.le K.zero (pdTerm K A N a b) := by
  unfold pdTerm
  rw [show ∀ x y z w : R, K.mul (K.mul x (K.mul y z)) w = K.mul x (K.mul y (K.mul z w)) from fun _ _ _ _ => by lib_ring]
  apply ind_mul_nn K O _ _ (fun h1 => ?_)
  apply ind_mul_nn K O _ _ (fun h2 => ?_)
  apply ind_mul_nn K O _ _ (fun _ => ?_)
  exact O.mul_nonneg _ _ (alpha_nn K O N a b) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (h0 _) (h0 _))
    (dl_nn K O A hi a b (of_decide_eq_true h1) (of_decide_eq_true h2)))

theorem ddTerm_nn (A : Nat → R) (hi : LibDPFin.Inner K O A) (N a b : Nat) :
    O.le K.zero (ddTerm K A N a b) := by
  unfold ddTerm
  rw [show ∀ x y z u w : R, K.mul (K.mul x (K.mul y (K.mul z u))) w = K.mul x (K.mul y (K.mul z (K.mul u w))) from fun _ _ _ _ _ => by lib_ring]
  apply ind_mul_nn K O _ _ (fun h1 => ?_)
  apply ind_mul_nn K O _ _ (fun h2 => ?_)
  apply ind_mul_nn K O _ _ (fun h3 => ?_)
  apply ind_mul_nn K O _ _ (fun h4 => ?_)
  have e1 : 1 ≤ a := of_decide_eq_true h1
  have e2 : a ≤ b := of_decide_eq_true h2
  have e3 : a + b ≤ N := of_decide_eq_true h3
  have e4 : b + 1 ≤ N := of_decide_eq_true h4
  obtain ⟨k, hk⟩ := LibMacMahon.exists_add e3
  -- N − b = a + k ≥ 1, N − a = b + k, and N − b ≤ N − a
  have s1 : N - b = a + k := by rw [hk, show a + b + k = b + (a + k) by lib_nat]; exact LibMacMahon.sub_left' b (a + k)
  have s2 : N - a = b + k := by rw [hk, Nat.add_assoc]; exact LibMacMahon.sub_left' a (b + k)
  have d2 := dl_nn K O A hi (N - b) (N - a) (by rw [s1]; exact Nat.le_trans e1 (Nat.le_add_right a k))
    (by rw [s1, s2]; exact Nat.add_le_add_right e2 k)
  exact O.mul_nonneg _ _ (beta_nn K O N a b) (O.mul_nonneg _ _ (dl_nn K O A hi a b e1 e2) d2)

theorem rhs_nn (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) (N : Nat) :
    O.le K.zero (rhs K A N) := by
  unfold rhs
  exact LibSelfConvNB1.sum_nn K O _ _ (fun a _ => LibSelfConvNB1.sum_nn K O _ _ (fun b _ =>
    add_nn K O _ _ (pdTerm_nn K O A h0 hi N a b) (ddTerm_nn K O A hi N a b)))

end LibG61R2

#print axioms LibG61R2.peval_nn
#print axioms LibG61R2.alpha_nn
#print axioms LibG61R2.beta_nn
#print axioms LibG61R2.dl_nn
#print axioms LibG61R2.pdTerm_nn
#print axioms LibG61R2.ddTerm_nn
#print axioms LibG61R2.rhs_nn

#print axioms LibG61R2.pw_nn
#print axioms LibG61R2.add_nn
#print axioms LibG61R2.ind_nn
#print axioms LibG61R2.ind_mul_nn
