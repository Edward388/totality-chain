/-
  ym/B3Box — T45, G56e-4b3: order-side lemmas for the uniform cover of the j ≥ 1 telescoping condition in
  α = E/N, t = N·x, ε′ = 1/N, written without division through the atoms 32E : N, Tv = 2000·N·x : 1, 1000 : N.
  Cell:  l₁N ≤ 32E ≤ (l₁+d₁)N,  l₂ ≤ Tv ≤ l₂+d₂,  l₃N ≤ 1000 ≤ (l₃+d₃)N.
  Region: 8(N − E)x ≤ 3 (jx ≤ 3/8), z = E·N·x ≤ 8, x ≤ 1/100.
  On a cell z lies between p₁/q₁ = l₁l₂·1000/(64000(l₃+d₃)) and p₂/q₂ = (l₁+d₁)(l₂+d₂)·1000/(64000·l₃) (or 8);
  the condition Q_reg + z·R is affine in z, so a leaf is two Bernstein checks (PolyLin.lin3) and PolyLin.interp.
  Lean 4 core only, no axioms.
-/
import ym.PolyLin

namespace B3Box

open DetChain LibRing SU2Char

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

def Tv (N x : R) : R := K.mul (cN K 2000) (K.mul N x)
def Z (E N x : R) : R := K.mul (K.mul E N) x

structure Cell (E N x : R) (l1 d1 l2 d2 l3 d3 : Nat) : Prop where
  a0 : O.le (K.mul (cN K l1) N) (K.mul (cN K 32) E)
  a1 : O.le (K.mul (cN K 32) E) (K.mul (cN K (l1 + d1)) N)
  b0 : O.le (cN K l2) (Tv K N x)
  b1 : O.le (Tv K N x) (cN K (l2 + d2))
  c0 : O.le (K.mul (cN K l3) N) (cN K 1000)
  c1 : O.le (cN K 1000) (K.mul (cN K (l3 + d3)) N)

structure Reg (E N x : R) : Prop where
  hN : YMChain.Pos K O N
  hE : O.le K.zero E
  hx : O.le K.zero x
  rj : O.le (K.mul (K.add (K.mul (cN K 32) N) (K.neg (K.mul (cN K 32) E))) (Tv K N x)) (K.mul (cN K 24000) N)
  rz : O.le (Z K E N x) (cN K 8)
  rx : O.le (K.mul (cN K 1000) (Tv K N x)) (K.mul (cN K 20000) N)

theorem mul_mono (a b c d : R) (ha : O.le K.zero a) (hc : O.le K.zero c) (hab : O.le a b) (hcd : O.le c d) :
    O.le (K.mul a c) (K.mul b d) := by
  have hb := O.le_trans _ _ _ ha hab
  have t1 := O.mul_le_mul_right _ _ _ hab hc
  have t2 := O.mul_le_mul_right _ _ _ hcd hb
  rw [K.mul_comm c b, K.mul_comm d b] at t2
  exact O.le_trans _ _ _ t1 t2

theorem cancelN (N a b : R) (hN : YMChain.Pos K O N) (h : O.le (K.mul N a) (K.mul N b)) : O.le a b := by
  apply O.pos_cancel _ _ N hN.1 hN.2
  rw [K.mul_comm a N, K.mul_comm b N]
  exact h

/-! ## caps of t on a cell (same shape as B2Box: (k·P)·B ≤ M·P) -/

theorem qj (E N x : R) (h1 : O.le K.zero K.one) (Rg : Reg K O E N x) (l1 d1 l2 d2 l3 d3 s : Nat) (hs : l1 + d1 + s = 32)
    (C : Cell K O E N x l1 d1 l2 d2 l3 d3) :
    O.le (K.mul (K.mul (cN K s) N) (Tv K N x)) (K.mul (cN K 24000) N) := by
  have c32 : cN K 32 = K.add (cN K (l1 + d1)) (cN K s) := by rw [← cN_add, hs]
  have a := B2Box.sub_nn K O _ _ C.a1
  have b := O.add_le_add _ _ _ _ a (O.le_refl (K.mul (cN K s) N))
  have e1 : K.add K.zero (K.mul (cN K s) N) = K.mul (cN K s) N := K.zero_add _
  have e2 : K.add (K.add (K.mul (cN K (l1 + d1)) N) (K.neg (K.mul (cN K 32) E))) (K.mul (cN K s) N) =
      K.add (K.mul (cN K 32) N) (K.neg (K.mul (cN K 32) E)) := by
    rw [c32]; generalize cN K (l1 + d1) = p; generalize cN K s = q; lib_ring
  rw [e1, e2] at b
  have hB0 : O.le K.zero (Tv K N x) := O.le_trans _ _ _ (B2Box.cN_nn K O h1 l2) C.b0
  exact O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ b hB0) Rg.rj

theorem qx (E N x : R) (h1 : O.le K.zero K.one) (Rg : Reg K O E N x) (l1 d1 l2 d2 l3 d3 : Nat)
    (C : Cell K O E N x l1 d1 l2 d2 l3 d3) :
    O.le (K.mul (K.mul (cN K l3) N) (Tv K N x)) (K.mul (cN K 20000) N) := by
  have hB0 : O.le K.zero (Tv K N x) := O.le_trans _ _ _ (B2Box.cN_nn K O h1 l2) C.b0
  exact O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ C.c0 hB0) Rg.rx

/-! ## z on a cell -/

theorem zlo (E N x : R) (h1 : O.le K.zero K.one) (Rg : Reg K O E N x) (l1 d1 l2 d2 l3 d3 p1 q1 : Nat)
    (hp : l1 * l2 * 1000 = p1) (hq : 64000 * (l3 + d3) = q1) (C : Cell K O E N x l1 d1 l2 d2 l3 d3) :
    O.le (cN K p1) (K.mul (cN K q1) (Z K E N x)) := by
  have m1 := mul_mono K O _ _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 l1) Rg.hN.1) (B2Box.cN_nn K O h1 l2) C.a0 C.b0
  have hX : O.le K.zero (K.mul (K.mul (cN K l1) N) (cN K l2)) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 l1) Rg.hN.1) (B2Box.cN_nn K O h1 l2)
  have m2 := mul_mono K O _ _ _ _ hX (B2Box.cN_nn K O h1 1000) m1 C.c1
  apply cancelN K O N _ _ Rg.hN
  have e1 : K.mul (K.mul (K.mul (cN K l1) N) (cN K l2)) (cN K 1000) = K.mul N (cN K p1) := by
    rw [← hp, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
    generalize cN K l1 = u; generalize cN K l2 = v; generalize cN K 1000 = w; lib_ring
  have e2 : K.mul (K.mul (K.mul (cN K 32) E) (Tv K N x)) (K.mul (cN K (l3 + d3)) N) =
      K.mul N (K.mul (cN K q1) (Z K E N x)) := by
    rw [← hq, SU2CharExp.cN_mul, show cN K 64000 = K.mul (cN K 32) (cN K 2000) from SU2CharExp.cN_mul K 32 2000]
    unfold Tv Z
    generalize cN K (l3 + d3) = u; generalize cN K 32 = a; generalize cN K 2000 = b; lib_ring
  rw [e1, e2] at m2
  exact m2

theorem zhi (E N x : R) (h1 : O.le K.zero K.one) (Rg : Reg K O E N x) (l1 d1 l2 d2 l3 d3 p2 q2 : Nat)
    (hp : (l1 + d1) * (l2 + d2) * 1000 = p2) (hq : 64000 * l3 = q2) (C : Cell K O E N x l1 d1 l2 d2 l3 d3) :
    O.le (K.mul (cN K q2) (Z K E N x)) (cN K p2) := by
  have hE32 : O.le K.zero (K.mul (cN K 32) E) := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 32) Rg.hE
  have hT : O.le K.zero (Tv K N x) := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2000) (O.mul_nonneg _ _ Rg.hN.1 Rg.hx)
  have m1 := mul_mono K O _ _ _ _ hE32 hT C.a1 C.b1
  have hX : O.le K.zero (K.mul (K.mul (cN K 32) E) (Tv K N x)) := O.mul_nonneg _ _ hE32 hT
  have m2 := mul_mono K O _ _ _ _ hX (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 l3) Rg.hN.1) m1 C.c0
  apply cancelN K O N _ _ Rg.hN
  have e1 : K.mul (K.mul (K.mul (cN K 32) E) (Tv K N x)) (K.mul (cN K l3) N) = K.mul N (K.mul (cN K q2) (Z K E N x)) := by
    rw [← hq, SU2CharExp.cN_mul, show cN K 64000 = K.mul (cN K 32) (cN K 2000) from SU2CharExp.cN_mul K 32 2000]
    unfold Tv Z
    generalize cN K l3 = u; generalize cN K 32 = a; generalize cN K 2000 = b; lib_ring
  have e2 : K.mul (K.mul (K.mul (cN K (l1 + d1)) N) (cN K (l2 + d2))) (cN K 1000) = K.mul N (cN K p2) := by
    rw [← hp, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
    generalize cN K (l1 + d1) = u; generalize cN K (l2 + d2) = v; generalize cN K 1000 = w; lib_ring
  rw [e1, e2] at m2
  exact m2

/-- z ≤ 8 in the same form -/
theorem zhi8 (E N x : R) (Rg : Reg K O E N x) : O.le (K.mul (cN K 1) (Z K E N x)) (cN K 8) := by
  have e : K.mul (cN K 1) (Z K E N x) = Z K E N x := by
    show K.mul (K.add K.one K.zero) (Z K E N x) = Z K E N x
    generalize Z K E N x = z; lib_ring
  rw [e]; exact Rg.rz

/-- **empty cell** from z: p₁ ≤ q₁z, z ≤ 8 and 8·q₁ < p₁ is impossible. -/
theorem zout (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (z : R) (p1 q1 δ : Nat) (hlo : O.le (cN K p1) (K.mul (cN K q1) z))
    (hz : O.le z (cN K 8)) (hw : 8 * q1 + 1 + δ = p1) : False := by
  have t1 := O.mul_le_mul_right _ _ _ hz (B2Box.cN_nn K O h1 q1)
  have t1' : O.le (K.mul (cN K q1) z) (K.mul (cN K 8) (cN K q1)) := by rw [K.mul_comm (cN K q1) z]; exact t1
  have t2 := O.le_trans _ _ _ hlo t1'
  have e : cN K p1 = K.add (K.add K.one (K.mul (cN K 8) (cN K q1))) (cN K δ) := by
    rw [← hw, cN_add K (8 * q1 + 1) δ, show cN K (8 * q1 + 1) = K.add K.one (cN K (8 * q1)) from rfl, SU2CharExp.cN_mul]
  rw [e] at t2
  have s := O.add_le_add _ _ _ _ t2 (O.le_refl (K.neg (K.add (K.mul (cN K 8) (cN K q1)) (cN K δ))))
  have e1 : K.add (K.add (K.add K.one (K.mul (cN K 8) (cN K q1))) (cN K δ)) (K.neg (K.add (K.mul (cN K 8) (cN K q1)) (cN K δ))) = K.one := by
    generalize K.mul (cN K 8) (cN K q1) = a; generalize cN K δ = b; lib_ring
  have e2 : K.add (K.mul (cN K 8) (cN K q1)) (K.neg (K.add (K.mul (cN K 8) (cN K q1)) (cN K δ))) = K.neg (cN K δ) := by
    generalize K.mul (cN K 8) (cN K q1) = a; generalize cN K δ = b; lib_ring
  rw [e1, e2] at s
  -- 1 ≤ −δ ≤ 0
  have s2 := O.add_le_add _ _ _ _ s (B2Box.cN_nn K O h1 δ)
  have e3 : K.add (K.neg (cN K δ)) (cN K δ) = K.zero := by generalize cN K δ = b; lib_ring
  have e4 : K.add K.one K.zero = K.one := add_zero' K _
  rw [e3, e4] at s2
  exact h10 (O.le_antisymm _ _ s2 h1)

/-! ## splits and caps -/

theorem splitA {P : Prop} (E N x : R) (l1 d1 l2 d2 l3 d3 m da db : Nat) (hm : l1 + da = m) (hd : m + db = l1 + d1)
    (C : Cell K O E N x l1 d1 l2 d2 l3 d3)
    (k1 : Cell K O E N x l1 da l2 d2 l3 d3 → P) (k2 : Cell K O E N x m db l2 d2 l3 d3 → P) : P := by
  cases O.le_total (K.mul (cN K 32) E) (K.mul (cN K m) N) with
  | inl h => exact k1 ⟨C.a0, (by rw [hm]; exact h), C.b0, C.b1, C.c0, C.c1⟩
  | inr h => exact k2 ⟨h, (by rw [hd]; exact C.a1), C.b0, C.b1, C.c0, C.c1⟩

theorem splitB {P : Prop} (E N x : R) (l1 d1 l2 d2 l3 d3 m da db : Nat) (hm : l2 + da = m) (hd : m + db = l2 + d2)
    (C : Cell K O E N x l1 d1 l2 d2 l3 d3)
    (k1 : Cell K O E N x l1 d1 l2 da l3 d3 → P) (k2 : Cell K O E N x l1 d1 m db l3 d3 → P) : P := by
  cases O.le_total (Tv K N x) (cN K m) with
  | inl h => exact k1 ⟨C.a0, C.a1, C.b0, (by rw [hm]; exact h), C.c0, C.c1⟩
  | inr h => exact k2 ⟨C.a0, C.a1, h, (by rw [hd]; exact C.b1), C.c0, C.c1⟩

theorem splitC {P : Prop} (E N x : R) (l1 d1 l2 d2 l3 d3 m da db : Nat) (hm : l3 + da = m) (hd : m + db = l3 + d3)
    (C : Cell K O E N x l1 d1 l2 d2 l3 d3)
    (k1 : Cell K O E N x l1 d1 l2 d2 l3 da → P) (k2 : Cell K O E N x l1 d1 l2 d2 m db → P) : P := by
  cases O.le_total (cN K 1000) (K.mul (cN K m) N) with
  | inl h => exact k1 ⟨C.a0, C.a1, C.b0, C.b1, C.c0, (by rw [hm]; exact h)⟩
  | inr h => exact k2 ⟨C.a0, C.a1, C.b0, C.b1, h, (by rw [hd]; exact C.c1)⟩

theorem capB (E N x : R) (l1 d1 l2 d2 l3 d3 d2' : Nat) (C : Cell K O E N x l1 d1 l2 d2 l3 d3)
    (hw : O.le (Tv K N x) (cN K (l2 + d2'))) : Cell K O E N x l1 d1 l2 d2' l3 d3 :=
  ⟨C.a0, C.a1, C.b0, hw, C.c0, C.c1⟩

/-! ## a leaf -/

theorem boxnn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (E N x : R) (l1 e1 l2 e2 l3 e3 : Nat)
    (C : Cell K O E N x l1 (e1 + 1) l2 (e2 + 1) l3 (e3 + 1)) (T : List (List (List (Nat × Nat))))
    (hc : PolyBox.check l1 (e1 + 1) 11 l2 (e2 + 1) 13 l3 (e3 + 1) 11 T = true) :
    O.le K.zero (PolyBox.evNest K (K.mul (cN K 32) E) N (Tv K N x) K.one (cN K 1000) N 11 13 11 T) := by
  have m1 : ∀ c : R, K.mul c K.one = c := fun c => by rw [K.mul_comm]; exact K.one_mul c
  have b0 : O.le (K.mul (cN K l2) K.one) (Tv K N x) := by rw [m1]; exact C.b0
  have b1 : O.le (Tv K N x) (K.mul (cN K (l2 + (e2 + 1))) K.one) := by rw [m1]; exact C.b1
  have hb := PolyBox.box3_nn K O h1 _ _ _ _ _ _ _ _ _ _ _ _ l1 (e1 + 1) 11 l2 (e2 + 1) 13 l3 (e3 + 1) 11
    (B2Box.hX_gen K (K.mul (cN K 32) E) N l1) (B2Box.hAB_gen K (K.mul (cN K 32) E) N l1 (e1 + 1))
    (B2Box.hX_gen K (Tv K N x) K.one l2) (B2Box.hAB_gen K (Tv K N x) K.one l2 (e2 + 1))
    (B2Box.hX_gen K (cN K 1000) N l3) (B2Box.hAB_gen K (cN K 1000) N l3 (e3 + 1))
    (B2Box.sub_nn K O _ _ C.a0) (B2Box.sub_nn K O _ _ C.a1) (B2Box.sub_nn K O _ _ b0) (B2Box.sub_nn K O _ _ b1)
    (B2Box.sub_nn K O _ _ C.c0) (B2Box.sub_nn K O _ _ C.c1) T hc
  have hP := B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 e1) 11)
    (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 e2) 13)) (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 e3) 11)
  exact B2Box.nn_cancel K O _ _ hP hb

/-- **leaf**: two Bernstein checks at the end values of z and the interpolation in z. -/
theorem leaf (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (E N x : R) (l1 e1 l2 e2 l3 e3 : Nat)
    (C : Cell K O E N x l1 (e1 + 1) l2 (e2 + 1) l3 (e3 + 1)) (TQ TR : List (List (List (Nat × Nat))))
    (p1 q1 p2 q2 w : Nat) (hw : p1 * q2 + (w + 1) = p2 * q1)
    (hlo : O.le (cN K p1) (K.mul (cN K q1) (Z K E N x))) (hhi : O.le (K.mul (cN K q2) (Z K E N x)) (cN K p2))
    (hc1 : PolyBox.check l1 (e1 + 1) 11 l2 (e2 + 1) 13 l3 (e3 + 1) 11 (PolyLin.lin3 q1 p1 TQ TR) = true)
    (hc2 : PolyBox.check l1 (e1 + 1) 11 l2 (e2 + 1) 13 l3 (e3 + 1) 11 (PolyLin.lin3 q2 p2 TQ TR) = true) :
    O.le K.zero (K.add (PolyBox.evNest K (K.mul (cN K 32) E) N (Tv K N x) K.one (cN K 1000) N 11 13 11 TQ)
      (K.mul (Z K E N x) (PolyBox.evNest K (K.mul (cN K 32) E) N (Tv K N x) K.one (cN K 1000) N 11 13 11 TR))) := by
  have a := boxnn K O h1 h10 E N x l1 e1 l2 e2 l3 e3 C _ hc1
  have b := boxnn K O h1 h10 E N x l1 e1 l2 e2 l3 e3 C _ hc2
  rw [PolyLin.ev_lin3] at a b
  exact PolyLin.interp K O h1 h10 _ _ _ p1 q1 p2 q2 w hw hlo hhi a b

end B3Box

#print axioms B3Box.mul_mono
#print axioms B3Box.qj
#print axioms B3Box.qx
#print axioms B3Box.zlo
#print axioms B3Box.zhi
#print axioms B3Box.zhi8
#print axioms B3Box.zout
#print axioms B3Box.splitA
#print axioms B3Box.splitB
#print axioms B3Box.splitC
#print axioms B3Box.capB
#print axioms B3Box.boxnn
#print axioms B3Box.leaf
