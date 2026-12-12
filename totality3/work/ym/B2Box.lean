/-
  ym/B2Box — T45, G56e-4b2: the order-side lemmas for the box cover of the j ≥ 1 telescoping condition.
  A cell is a box in the scaled coordinates  a = 32E/N, b = 64N²x, c = 640/N, written without division:
      l₁N ≤ 32E ≤ (l₁+d₁)N,   l₂ ≤ B ≤ l₂+d₂ (B = 64N²x),   l₃N ≤ 640 ≤ (l₃+d₃)N.
  The region (ENx ≤ 8, (N−E)²x ≤ 9, x ≤ 1/100) is used, also without division, to cap b on a cell
  (clamp_gen) or to show a cell is empty (out_gen).  Splits along the three axes use O.le_total, and a leaf
  gives 0 ≤ evNest of the B2Data tensor from a kernel check (PolyBox.box3_nn).  Lean 4 core only, no axioms.
-/
import ym.B2Data
import ym.PolyBox

namespace B2Box

open DetChain LibRing SU2Char

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

def Bv (N x : R) : R := K.mul (cN K 64) (K.mul (K.mul N N) x)

structure Cell (E N x : R) (l1 d1 l2 d2 l3 d3 : Nat) : Prop where
  a0 : O.le (K.mul (cN K l1) N) (K.mul (cN K 32) E)
  a1 : O.le (K.mul (cN K 32) E) (K.mul (cN K (l1 + d1)) N)
  b0 : O.le (cN K l2) (Bv K N x)
  b1 : O.le (Bv K N x) (cN K (l2 + d2))
  c0 : O.le (K.mul (cN K l3) N) (cN K 640)
  c1 : O.le (cN K 640) (K.mul (cN K (l3 + d3)) N)

structure Reg (E N x : R) : Prop where
  hN : YMChain.Pos K O N
  ra : O.le (K.mul (K.mul (cN K 32) E) (Bv K N x)) (K.mul (cN K 16384) N)
  rj : O.le (K.mul (K.mul (K.add (K.mul (cN K 32) N) (K.neg (K.mul (cN K 32) E)))
      (K.add (K.mul (cN K 32) N) (K.neg (K.mul (cN K 32) E)))) (Bv K N x)) (K.mul (cN K 589824) (K.mul N N))
  rx : O.le (K.mul (K.mul (cN K 640) (cN K 640)) (Bv K N x)) (K.mul (cN K 262144) (K.mul N N))

/-! ## small order facts -/

theorem sub_nn (a b : R) (h : O.le a b) : O.le K.zero (K.add b (K.neg a)) := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
  rw [K.add_neg] at s
  exact s

theorem cN_nn (h1 : O.le K.zero K.one) : ∀ n, O.le K.zero (cN K n)
  | 0 => O.le_refl _
  | n + 1 => by
    have s := O.add_le_add _ _ _ _ h1 (cN_nn h1 n)
    rw [K.zero_add] at s
    exact s

theorem cN_le (h1 : O.le K.zero K.one) (a d : Nat) : O.le (cN K a) (cN K (a + d)) := by
  rw [cN_add]
  have s := O.add_le_add _ _ _ _ (O.le_refl (cN K a)) (cN_nn K O h1 d)
  rw [add_zero' K] at s
  exact s

theorem pos_succ (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (k : Nat) : YMChain.Pos K O (cN K (k + 1)) := by
  refine ⟨cN_nn K O h1 (k + 1), fun e => h10 (O.le_antisymm _ _ ?_ h1)⟩
  have s := O.add_le_add _ _ _ _ (O.le_refl K.one) (cN_nn K O h1 k)
  rw [add_zero' K] at s
  have s' : O.le K.one (cN K (k + 1)) := s
  rw [e] at s'
  exact s'

theorem pos_mul (a b : R) (ha : YMChain.Pos K O a) (hb : YMChain.Pos K O b) : YMChain.Pos K O (K.mul a b) :=
  ⟨O.mul_nonneg _ _ ha.1 hb.1, fun e => hb.2 (O.pos_mul_eq_zero a b ha.1 ha.2 e)⟩

theorem pos_pw (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a : R) (ha : YMChain.Pos K O a) :
    ∀ n, YMChain.Pos K O (pw K a n)
  | 0 => ⟨h1, h10⟩
  | n + 1 => pos_mul K O _ _ (pos_pw h1 h10 a ha n) ha

theorem nn_cancel (P y : R) (hP : YMChain.Pos K O P) (h : O.le K.zero (K.mul P y)) : O.le K.zero y := by
  apply O.pos_cancel _ _ P hP.1 hP.2
  have e1 : K.mul K.zero P = K.zero := by lib_ring
  rw [e1, K.mul_comm y P]
  exact h

/-- M·P ≤ (k·P)·W from M + δ = k·W. -/
theorem zle (h1 : O.le K.zero K.one) (M δ : Nat) (P : R) (k' W : Nat) (h : M + δ = (k' + 1) * W)
    (hP : O.le K.zero P) : O.le (K.mul (cN K M) P) (K.mul (K.mul (cN K (k' + 1)) P) (cN K W)) := by
  have t := O.mul_le_mul_right _ _ P (cN_le K O h1 M δ) hP
  rw [h, SU2CharExp.cN_mul] at t
  have e : K.mul (K.mul (cN K (k' + 1)) (cN K W)) P = K.mul (K.mul (cN K (k' + 1)) P) (cN K W) := by
    generalize cN K (k' + 1) = a; generalize cN K W = b; lib_ring
  rw [e] at t
  exact t

theorem clampQ (Q B Z : R) (W : Nat) (hQ : YMChain.Pos K O Q) (hB : O.le (K.mul Q B) Z)
    (hZ : O.le Z (K.mul Q (cN K W))) : O.le B (cN K W) := by
  apply O.pos_cancel _ _ Q hQ.1 hQ.2
  have t := O.le_trans _ _ _ hB hZ
  rw [K.mul_comm Q B, K.mul_comm Q (cN K W)] at t
  exact t

/-- **cap**: (k·P)·B ≤ M·P and M ≤ k·W give B ≤ W. -/
theorem clamp_gen (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (k' : Nat) (P B : R) (M W δ : Nat)
    (hP : YMChain.Pos K O P) (hQ : O.le (K.mul (K.mul (cN K (k' + 1)) P) B) (K.mul (cN K M) P))
    (hw : M + δ = (k' + 1) * W) : O.le B (cN K W) :=
  clampQ K O _ B _ W (pos_mul K O _ _ (pos_succ K O h1 h10 k') hP) hQ (zle K O h1 M δ P k' W hw hP.1)

/-- **empty cell**: (k·P)·B ≤ M·P, b₀ ≤ B and M < k·b₀ is impossible. -/
theorem out_gen (h1 : O.le K.zero K.one) (k' : Nat) (P B : R) (M b0 δ : Nat)
    (hP : YMChain.Pos K O P) (hB0 : O.le (cN K b0) B) (hQ : O.le (K.mul (K.mul (cN K (k' + 1)) P) B) (K.mul (cN K M) P))
    (hw : M + 1 + δ = (k' + 1) * b0) : False := by
  have hq0 : O.le K.zero (K.mul (cN K (k' + 1)) P) := O.mul_nonneg _ _ (cN_nn K O h1 _) hP.1
  have t1 := O.mul_le_mul_right _ _ _ hB0 hq0
  rw [K.mul_comm (cN K b0), K.mul_comm B] at t1
  have t2 := O.le_trans _ _ _ t1 hQ
  have t3 := zle K O h1 (M + 1) δ P k' b0 hw hP.1
  have t4 := O.le_trans _ _ _ t3 t2
  have s := O.add_le_add _ _ _ _ t4 (O.le_refl (K.neg (K.mul (cN K M) P)))
  have e1 : K.add (K.mul (cN K (M + 1)) P) (K.neg (K.mul (cN K M) P)) = P := by
    show K.add (K.mul (K.add K.one (cN K M)) P) (K.neg (K.mul (cN K M) P)) = P
    generalize cN K M = m; lib_ring
  rw [e1, K.add_neg] at s
  exact hP.2 (O.le_antisymm _ _ s hP.1)

/-! ## the three caps of b on a cell -/

theorem qa (E N x : R) (h1 : O.le K.zero K.one) (Rg : Reg K O E N x) (l1 d1 l2 d2 l3 d3 : Nat)
    (C : Cell K O E N x l1 d1 l2 d2 l3 d3) :
    O.le (K.mul (K.mul (cN K l1) N) (Bv K N x)) (K.mul (cN K 16384) N) := by
  have hB0 : O.le K.zero (Bv K N x) := O.le_trans _ _ _ (cN_nn K O h1 l2) C.b0
  exact O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ C.a0 hB0) Rg.ra

theorem sq_le (u v : R) (hu : O.le K.zero u) (h : O.le u v) : O.le (K.mul u u) (K.mul v v) := by
  have hv := O.le_trans _ _ _ hu h
  have t1 := O.mul_le_mul_right _ _ _ h hu
  have t2 := O.mul_le_mul_right _ _ _ h hv
  rw [K.mul_comm u v] at t2
  exact O.le_trans _ _ _ t1 t2

theorem qj (E N x : R) (h1 : O.le K.zero K.one) (Rg : Reg K O E N x) (l1 d1 l2 d2 l3 d3 s : Nat) (hs : l1 + d1 + s = 32)
    (C : Cell K O E N x l1 d1 l2 d2 l3 d3) :
    O.le (K.mul (K.mul (cN K (s * s)) (K.mul N N)) (Bv K N x)) (K.mul (cN K 589824) (K.mul N N)) := by
  have c32 : cN K 32 = K.add (cN K (l1 + d1)) (cN K s) := by rw [← cN_add, hs]
  have a := sub_nn K O _ _ C.a1
  have b := O.add_le_add _ _ _ _ a (O.le_refl (K.mul (cN K s) N))
  have e1 : K.add K.zero (K.mul (cN K s) N) = K.mul (cN K s) N := K.zero_add _
  have e2 : K.add (K.add (K.mul (cN K (l1 + d1)) N) (K.neg (K.mul (cN K 32) E))) (K.mul (cN K s) N) =
      K.add (K.mul (cN K 32) N) (K.neg (K.mul (cN K 32) E)) := by
    rw [c32]; generalize cN K (l1 + d1) = p; generalize cN K s = q; lib_ring
  rw [e1, e2] at b
  have hu0 : O.le K.zero (K.mul (cN K s) N) := O.mul_nonneg _ _ (cN_nn K O h1 s) Rg.hN.1
  have sq := sq_le K O _ _ hu0 b
  have hB0 : O.le K.zero (Bv K N x) := O.le_trans _ _ _ (cN_nn K O h1 l2) C.b0
  have t4 := O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ sq hB0) Rg.rj
  have e : K.mul (K.mul (cN K s) N) (K.mul (cN K s) N) = K.mul (cN K (s * s)) (K.mul N N) := by
    rw [SU2CharExp.cN_mul]; generalize cN K s = q; lib_ring
  rw [e] at t4
  exact t4

theorem qx (E N x : R) (h1 : O.le K.zero K.one) (Rg : Reg K O E N x) (l1 d1 l2 d2 l3 d3 : Nat)
    (C : Cell K O E N x l1 d1 l2 d2 l3 d3) :
    O.le (K.mul (K.mul (cN K (l3 * l3)) (K.mul N N)) (Bv K N x)) (K.mul (cN K 262144) (K.mul N N)) := by
  have hu0 : O.le K.zero (K.mul (cN K l3) N) := O.mul_nonneg _ _ (cN_nn K O h1 l3) Rg.hN.1
  have sq := sq_le K O _ _ hu0 C.c0
  have hB0 : O.le K.zero (Bv K N x) := O.le_trans _ _ _ (cN_nn K O h1 l2) C.b0
  have t4 := O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ sq hB0) Rg.rx
  have e : K.mul (K.mul (cN K l3) N) (K.mul (cN K l3) N) = K.mul (cN K (l3 * l3)) (K.mul N N) := by
    rw [SU2CharExp.cN_mul]; generalize cN K l3 = q; lib_ring
  rw [e] at t4
  exact t4

/-! ## splits and caps of cells -/

theorem splitA {P : Prop} (E N x : R) (l1 d1 l2 d2 l3 d3 m da db : Nat) (hm : l1 + da = m) (hd : m + db = l1 + d1)
    (C : Cell K O E N x l1 d1 l2 d2 l3 d3)
    (k1 : Cell K O E N x l1 da l2 d2 l3 d3 → P) (k2 : Cell K O E N x m db l2 d2 l3 d3 → P) : P := by
  cases O.le_total (K.mul (cN K 32) E) (K.mul (cN K m) N) with
  | inl h => exact k1 ⟨C.a0, (by rw [hm]; exact h), C.b0, C.b1, C.c0, C.c1⟩
  | inr h => exact k2 ⟨h, (by rw [hd]; exact C.a1), C.b0, C.b1, C.c0, C.c1⟩

theorem splitB {P : Prop} (E N x : R) (l1 d1 l2 d2 l3 d3 m da db : Nat) (hm : l2 + da = m) (hd : m + db = l2 + d2)
    (C : Cell K O E N x l1 d1 l2 d2 l3 d3)
    (k1 : Cell K O E N x l1 d1 l2 da l3 d3 → P) (k2 : Cell K O E N x l1 d1 m db l3 d3 → P) : P := by
  cases O.le_total (Bv K N x) (cN K m) with
  | inl h => exact k1 ⟨C.a0, C.a1, C.b0, (by rw [hm]; exact h), C.c0, C.c1⟩
  | inr h => exact k2 ⟨C.a0, C.a1, h, (by rw [hd]; exact C.b1), C.c0, C.c1⟩

theorem splitC {P : Prop} (E N x : R) (l1 d1 l2 d2 l3 d3 m da db : Nat) (hm : l3 + da = m) (hd : m + db = l3 + d3)
    (C : Cell K O E N x l1 d1 l2 d2 l3 d3)
    (k1 : Cell K O E N x l1 d1 l2 d2 l3 da → P) (k2 : Cell K O E N x l1 d1 l2 d2 m db → P) : P := by
  cases O.le_total (cN K 640) (K.mul (cN K m) N) with
  | inl h => exact k1 ⟨C.a0, C.a1, C.b0, C.b1, C.c0, (by rw [hm]; exact h)⟩
  | inr h => exact k2 ⟨C.a0, C.a1, C.b0, C.b1, h, (by rw [hd]; exact C.c1)⟩

theorem capB (E N x : R) (l1 d1 l2 d2 l3 d3 d2' : Nat) (C : Cell K O E N x l1 d1 l2 d2 l3 d3)
    (hw : O.le (Bv K N x) (cN K (l2 + d2'))) : Cell K O E N x l1 d1 l2 d2' l3 d3 :=
  ⟨C.a0, C.a1, C.b0, hw, C.c0, C.c1⟩

/-! ## a leaf: the kernel check gives 0 ≤ the tensor value -/

theorem hX_gen (X W : R) (l : Nat) : X = K.add (K.add X (K.neg (K.mul (cN K l) W))) (K.mul (cN K l) W) := by
  generalize cN K l = c; lib_ring

theorem hAB_gen (X W : R) (l d : Nat) :
    K.add (K.add X (K.neg (K.mul (cN K l) W))) (K.add (K.mul (cN K (l + d)) W) (K.neg X)) = K.mul (cN K d) W := by
  rw [cN_add]; generalize cN K l = c; generalize cN K d = e; lib_ring

theorem leaf (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (E N x : R) (l1 e1 l2 e2 l3 e3 : Nat)
    (C : Cell K O E N x l1 (e1 + 1) l2 (e2 + 1) l3 (e3 + 1))
    (hc : PolyBox.check l1 (e1 + 1) 11 l2 (e2 + 1) 13 l3 (e3 + 1) 24 B2Data.T = true) :
    O.le K.zero (PolyBox.evNest K (K.mul (cN K 32) E) N (Bv K N x) K.one (cN K 640) N 11 13 24 B2Data.T) := by
  have m1 : ∀ c : R, K.mul c K.one = c := fun c => by rw [K.mul_comm]; exact K.one_mul c
  have b0 : O.le (K.mul (cN K l2) K.one) (Bv K N x) := by rw [m1]; exact C.b0
  have b1 : O.le (Bv K N x) (K.mul (cN K (l2 + (e2 + 1))) K.one) := by rw [m1]; exact C.b1
  have hb := PolyBox.box3_nn K O h1 _ _ _ _ _ _ _ _ _ _ _ _ l1 (e1 + 1) 11 l2 (e2 + 1) 13 l3 (e3 + 1) 24
    (hX_gen K (K.mul (cN K 32) E) N l1) (hAB_gen K (K.mul (cN K 32) E) N l1 (e1 + 1))
    (hX_gen K (Bv K N x) K.one l2) (hAB_gen K (Bv K N x) K.one l2 (e2 + 1))
    (hX_gen K (cN K 640) N l3) (hAB_gen K (cN K 640) N l3 (e3 + 1))
    (sub_nn K O _ _ C.a0) (sub_nn K O _ _ C.a1) (sub_nn K O _ _ b0) (sub_nn K O _ _ b1)
    (sub_nn K O _ _ C.c0) (sub_nn K O _ _ C.c1) B2Data.T hc
  have hP := pos_mul K O _ _ (pos_mul K O _ _ (pos_pw K O h1 h10 _ (pos_succ K O h1 h10 e1) 11)
    (pos_pw K O h1 h10 _ (pos_succ K O h1 h10 e2) 13)) (pos_pw K O h1 h10 _ (pos_succ K O h1 h10 e3) 24)
  exact nn_cancel K O _ _ hP hb

end B2Box

#print axioms B2Box.cN_le
#print axioms B2Box.pos_succ
#print axioms B2Box.nn_cancel
#print axioms B2Box.clamp_gen
#print axioms B2Box.out_gen
#print axioms B2Box.qa
#print axioms B2Box.qj
#print axioms B2Box.qx
#print axioms B2Box.splitA
#print axioms B2Box.splitB
#print axioms B2Box.splitC
#print axioms B2Box.capB
#print axioms B2Box.leaf
