/-
  ym/CBMOdd — T45, G69b3 (odd N): CB-M at every odd N = 2Q+3 and (A) at every even n = 2Q+2,
  for every v-good list of every length.
    c_N^2 - c_{N-1} c_{N+1} - M_N^2 = 2 Phi(1,P) + 2 [Phi(0,P) + box(-1,P+1)] + (Mt(P,0) Mt(P+1,0) - Mt(P,1)^2),
  P = Q+1 (odd_id; a ring identity in the staircase atoms G and the tail correlations Mt), where
  box(-1,P+1) is the Cauchy–Binet value of the windows Hw(1,P+1), Hw(0,P+1). The chain kernel starting at
  g = -1 is dk0 + bkern(1,·) with dk0 given in closed form by the regions of CBMKern at g = 0 (dk0_a, dk0_bc),
  hence nonnegative; the last term is Lagrange's identity. Lean 4 core only, no axioms.
-/
import ym.CBMKern

namespace CBMOdd

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom

variable {R : Type} (K : DetChain.CRing R)

section
variable (X : List R)

abbrev W (i m : Nat) : R := RhoCD.Wn K (co K X) i m

/-- <y, tm(n+1, 0)> = Mt(n,1) + Mt(n+1,1) -/
theorem ip_tm_y00 (n NN : Nat) (h : X.length + n + 1 ≤ NN) :
    CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.wtm K X (n + 1) 0) NN
      = K.add (ReduceCBM.Mt K n 1 X) (ReduceCBM.Mt K (n + 1) 1 X) := by
  obtain ⟨d, hd⟩ := CBMEven.le_dest _ _ h
  rw [hd, show X.length + n + 1 + d = X.length + d + (n + 1) by lib_nat, CBMEven.ip_tm]
  rw [sumN_ext K _ (fun i => K.add (K.mul (co K X (i + n)) (co K X (i + n + 1)))
      (K.mul (co K X (i + (n + 1))) (co K X (i + (n + 1) + 1))))
    (fun i => by
      try dsimp only
      rw [VGoodTail.yv_eq]
      show K.mul (K.add (co K X (i + n)) (co K X (i + (n + 1) + 1))) (co K X (i + (n + 1) + 0)) = _
      show _ = K.add (K.mul (co K X (i + n)) (co K X (i + (n + 1) + 0))) (K.mul (co K X (i + (n + 1) + 0)) (co K X (i + (n + 1) + 1)))
      lib_ring), sumN_add K]
  rw [CBMEven.sum_mt K X n 1 _ (Nat.le_add_right _ _) _ (fun _ => rfl),
    CBMEven.sum_mt K X (n + 1) 1 _ (Nat.le_add_right _ _) _ (fun _ => rfl)]

/-- the Cauchy–Binet value of the box (-1, n) -/
def cbox0 (NN n : Nat) : R :=
  K.add (K.mul (CauchyBinet2.ip K (co K X) (CBMEven.whw K X 1 n) NN) (CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.whw K X 0 n) NN))
    (K.neg (K.mul (CauchyBinet2.ip K (co K X) (CBMEven.whw K X 0 n) NN) (CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.whw K X 1 n) NN)))

/-- **the odd identity**, N = 2Q+3 -/
theorem odd_id (Q : Nat) :
    LibRing.sub K (K.mul (cgc K X X (Q + 1 + (Q + 1) + 1)) (cgc K X X (Q + 1 + (Q + 1) + 1)))
        (K.mul (cgc K X X (Q + 1 + (Q + 1))) (cgc K X X (Q + 2 + (Q + 2))))
      = K.add (K.mul (ReduceCBM.Mt K (Q + 1) 1 X) (ReduceCBM.Mt K (Q + 1) 1 X))
          (K.add (K.add (CBMEven.cbsum K X (X.length + Q + 2) 1 (Q + 1)) (CBMEven.cbsum K X (X.length + Q + 2) 1 (Q + 1)))
            (K.add (K.add (K.add (CBMEven.cbsum K X (X.length + Q + 2) 0 (Q + 1)) (cbox0 K X (X.length + Q + 2) (Q + 2)))
                (K.add (CBMEven.cbsum K X (X.length + Q + 2) 0 (Q + 1)) (cbox0 K X (X.length + Q + 2) (Q + 2))))
              (K.add (K.mul (ReduceCBM.Mt K (Q + 1) 0 X) (ReduceCBM.Mt K (Q + 2) 0 X))
                (K.neg (K.mul (ReduceCBM.Mt K (Q + 1) 1 X) (ReduceCBM.Mt K (Q + 1) 1 X)))))) := by
  have hN : X.length + (Q + 1) ≤ X.length + Q + 2 := Nat.le_succ _
  have hN2 : X.length + (Q + 2) ≤ X.length + Q + 2 := Nat.le_refl _
  have c1 : cgc K X X (Q + 1 + (Q + 1) + 1) = K.add (CBMEven.sg K X 1 (Q + 2)) (CBMEven.sg K X 1 (Q + 2)) :=
    CBMEven.c_odd K X (Q + 1)
  have c0 : cgc K X X (Q + 1 + (Q + 1)) = K.add (CBMEven.sg K X 2 (Q + 1)) (CBMEven.sg K X 0 (Q + 2)) :=
    CBMEven.c_even K X (Q + 1)
  have c2 : cgc K X X (Q + 2 + (Q + 2)) = K.add (CBMEven.sg K X 2 (Q + 2)) (CBMEven.sg K X 0 (Q + 3)) :=
    CBMEven.c_even K X (Q + 2)
  rw [CBMEven.cbs_eq K X (Q + 1) 1 _ hN, CBMEven.cbs_eq K X (Q + 1) 0 _ hN, c1, c0, c2]
  unfold cbox0
  have x1 : CauchyBinet2.ip K (co K X) (CBMEven.whw K X 1 (Q + 2)) (X.length + Q + 2) = CBMEven.sg K X 1 (Q + 2) :=
    CBMEven.hw_x K X (Q + 2) 1 _ hN2
  have x0 : CauchyBinet2.ip K (co K X) (CBMEven.whw K X 0 (Q + 2)) (X.length + Q + 2) = CBMEven.sg K X 0 (Q + 2) :=
    CBMEven.hw_x K X (Q + 2) 0 _ hN2
  have y1 : CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.whw K X 1 (Q + 2)) (X.length + Q + 2)
      = K.add (CBMEven.sg K X 2 (Q + 1)) (CBMEven.sg K X 0 (Q + 3)) := CBMEven.hw_y K X (Q + 1) 0 _ hN2
  have y0 : CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.whw K X 0 (Q + 2)) (X.length + Q + 2)
      = K.add (K.add (CBMEven.sg K X 3 Q) (CBMEven.sg K X 1 (Q + 2)))
          (K.add (ReduceCBM.Mt K Q 1 X) (ReduceCBM.Mt K (Q + 1) 1 X)) := by
    have e3 : CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.whw K X 0 (Q + 2)) (X.length + Q + 2)
        = K.add (CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.whw K X 2 (Q + 1)) (X.length + Q + 2))
            (CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.wtm K X (Q + 1) 0) (X.length + Q + 2)) :=
      CBMEven.ip_add K (VGoodPair.yv K X) (CBMEven.whw K X 2 (Q + 1)) (CBMEven.wtm K X (Q + 1) 0) _
    have hy2 : CauchyBinet2.ip K (VGoodPair.yv K X) (CBMEven.whw K X 2 (Q + 1)) (X.length + Q + 2)
        = K.add (CBMEven.sg K X 3 Q) (CBMEven.sg K X 1 (Q + 2)) := CBMEven.hw_y K X Q 1 _ (Nat.le_succ _)
    rw [e3, hy2, ip_tm_y00 K X Q _ (Nat.le_succ _)]
  rw [x1, x0, y1, y0]
  -- staircase recursions (definitional)
  have g02 : CBMEven.sg K X 0 (Q + 2) = K.add (CBMEven.sg K X 2 (Q + 1)) (ReduceCBM.Mt K (Q + 1) 0 X) := rfl
  have g12 : CBMEven.sg K X 1 (Q + 2) = K.add (CBMEven.sg K X 3 (Q + 1)) (ReduceCBM.Mt K (Q + 1) 1 X) := rfl
  have g22 : CBMEven.sg K X 2 (Q + 2) = K.add (CBMEven.sg K X 4 (Q + 1)) (ReduceCBM.Mt K (Q + 1) 2 X) := rfl
  have g03 : CBMEven.sg K X 0 (Q + 3) = K.add (CBMEven.sg K X 2 (Q + 2)) (ReduceCBM.Mt K (Q + 2) 0 X) := rfl
  have g11 : CBMEven.sg K X 1 (Q + 1) = K.add (CBMEven.sg K X 3 Q) (ReduceCBM.Mt K Q 1 X) := rfl
  have p1 : CBMEven.cdp K X 1 (Q + 1) = K.add (K.mul (CBMEven.sg K X 3 (Q + 1)) (CBMEven.sg K X 1 (Q + 2)))
      (K.neg (K.mul (CBMEven.sg K X 2 (Q + 1)) (CBMEven.sg K X 2 (Q + 2)))) := rfl
  have p0 : CBMEven.cdp K X 0 (Q + 1) = K.add (K.mul (CBMEven.sg K X 2 (Q + 1)) (CBMEven.sg K X 0 (Q + 2)))
      (K.neg (K.mul (CBMEven.sg K X 1 (Q + 1)) (CBMEven.sg K X 1 (Q + 2)))) := rfl
  rw [p1, p0]
  rw [g03, g02, g12, g22, g11]
  unfold LibRing.sub
  lib_ring

/-! ### the chain kernel from g = -1 -/

/-- the kernel of the chain starting at the box (-1, n+1) -/
def k0 (n u v : Nat) : R :=
  K.add (Lagrange.minor K (CBMEven.whw K X 1 (n + 1)) (CBMEven.whw K X 0 (n + 1)) u v) (CBMEven.bkern K X 0 n u v)

def dk0 (n u v : Nat) : R := K.add (k0 K X n u v) (K.neg (CBMEven.bkern K X 1 n u v))

def inc0 (n u v : Nat) : R :=
  K.add (Lagrange.minor K (CBMEven.whw K X 1 (n + 2)) (CBMEven.wtm K X (n + 1) 0) u v)
    (K.neg (Lagrange.minor K (CBMEven.whw K X 2 (n + 1)) (CBMEven.wtm K X (n + 1) 1) u v))

theorem dk0_step (n u v : Nat) : dk0 K X (n + 1) u v = K.add (inc0 K X n u v) (CBMKern.dk K X 0 n u v) := by
  have b2 : CBMEven.bkern K X 1 (n + 1) u v
      = K.add (Lagrange.minor K (CBMEven.whw K X 3 (n + 1)) (CBMEven.whw K X 2 (n + 1)) u v)
          (CBMEven.bkern K X 2 n u v) := rfl
  have b3 : CBMKern.dk K X 0 n u v
      = K.add (CBMEven.bkern K X 0 (n + 1) u v) (K.neg (CBMEven.bkern K X 2 n u v)) := rfl
  have w1 : ∀ w, CBMEven.whw K X 1 (n + 2) w
      = K.add (CBMEven.whw K X 3 (n + 1) w) (CBMEven.wtm K X (n + 1) 1 w) := fun _ => rfl
  have w0 : ∀ w, CBMEven.whw K X 0 (n + 2) w
      = K.add (CBMEven.whw K X 2 (n + 1) w) (CBMEven.wtm K X (n + 1) 0 w) := fun _ => rfl
  show K.add (K.add (Lagrange.minor K (CBMEven.whw K X 1 (n + 2)) (CBMEven.whw K X 0 (n + 2)) u v)
      (CBMEven.bkern K X 0 (n + 1) u v)) (K.neg (CBMEven.bkern K X 1 (n + 1) u v)) = _
  rw [b2, b3]
  unfold inc0 Lagrange.minor
  rw [w1 u, w1 v, w0 u, w0 v]
  lib_ring

theorem dk0_a : ∀ (n u v : Nat), n ≤ u → u ≤ v →
    dk0 K X n u v = K.add (K.mul (co K X v) (W K X (u + 1) (n + 1))) (K.neg (K.mul (co K X u) (W K X (v + 1) (n + 1))))
  | 0, u, v, _, _ => by
    show K.add (K.add (K.add (K.mul (K.add K.zero (co K X (u + 1))) (K.add K.zero (co K X v)))
        (K.neg (K.mul (K.add K.zero (co K X (v + 1))) (K.add K.zero (co K X u))))) K.zero) (K.neg K.zero)
      = K.add (K.mul (co K X v) (K.add K.zero (co K X (u + 1)))) (K.neg (K.mul (co K X u) (K.add K.zero (co K X (v + 1)))))
    lib_ring
  | n + 1, u, v, hu, huv => by
    have hv : n + 1 ≤ v := Nat.le_trans hu huv
    rw [dk0_step, CBMKern.dk_a K X n 0 u v (Nat.le_of_succ_le hu) huv]
    unfold inc0 Lagrange.minor
    rw [CBMKern.whw_hi K X (n + 2) 1 u (Nat.succ_le_succ hu), CBMKern.whw_hi K X (n + 2) 1 v (Nat.succ_le_succ hv),
      CBMKern.whw_hi K X (n + 1) 2 u (Nat.le_succ_of_le hu), CBMKern.whw_hi K X (n + 1) 2 v (Nat.le_succ_of_le hv),
      CBMKern.tm_ge K X (n + 1) 0 u hu, CBMKern.tm_ge K X (n + 1) 0 v hv,
      CBMKern.tm_ge K X (n + 1) 1 u hu, CBMKern.tm_ge K X (n + 1) 1 v hv]
    show K.add (K.add (K.add (K.mul (W K X (u + 1) (n + 2)) (co K X v))
          (K.neg (K.mul (W K X (v + 1) (n + 2)) (co K X u))))
        (K.neg (K.add (K.mul (W K X (u + 2) (n + 1)) (co K X (v + 1)))
          (K.neg (K.mul (W K X (v + 2) (n + 1)) (co K X (u + 1)))))))
      (K.add (K.mul (co K X (v + 1)) (W K X (u + 2) (n + 1)))
        (K.neg (K.mul (co K X (u + 1)) (W K X (v + 2) (n + 1)))))
      = K.add (K.mul (co K X v) (W K X (u + 1) (n + 2))) (K.neg (K.mul (co K X u) (W K X (v + 1) (n + 2))))
    lib_ring

theorem dk0_bc (f u v : Nat) (huv : u < v) :
    (u + 1 + f ≤ v → dk0 K X (u + 1 + f) u v
      = K.add (K.mul (co K X v) (W K X (u + f + f + 3) (u + 1)))
          (K.neg (K.mul (co K X (u + f + 1)) (W K X (v + f + 2) (u + 1))))) ∧
    (v ≤ u + f → dk0 K X (u + 1 + f) u v = K.zero) := by
  cases f with
  | zero =>
    constructor
    · intro _
      show dk0 K X (u + 1) u v = _
      rw [dk0_step, CBMKern.dk_a K X u 0 u v (Nat.le_refl u) (Nat.le_of_lt huv)]
      unfold inc0 Lagrange.minor
      have b1 : CBMEven.whw K X 1 (u + 2) u = W K X (u + 3) (u + 1) :=
        (CBMKern.whw_tr K X 1 1 u).trans (CBMKern.whw_hi K X (u + 1) (1 + 1 + 1) u (Nat.le_refl _))
      rw [b1, CBMKern.whw_hi K X (u + 2) 1 v (Nat.succ_le_succ huv),
        CBMKern.whw_hi K X (u + 1) 2 u (Nat.le_refl _), CBMKern.whw_hi K X (u + 1) 2 v (Nat.succ_le_succ (Nat.le_of_lt huv)),
        CBMKern.tm_ge K X (u + 1) 0 v huv, CBMKern.tm_ge K X (u + 1) 1 v huv,
        show CBMEven.wtm K X (u + 1) 0 u = K.zero from CBMKern.tm_zero K X u 0 0,
        show CBMEven.wtm K X (u + 1) 1 u = K.zero from CBMKern.tm_zero K X u 0 1]
      show K.add (K.add (K.add (K.mul (W K X (u + 3) (u + 1)) (co K X v))
            (K.neg (K.mul (W K X (v + 1) (u + 2)) K.zero)))
          (K.neg (K.add (K.mul (W K X (u + 2) (u + 1)) (co K X (v + 1)))
            (K.neg (K.mul (W K X (v + 2) (u + 1)) K.zero)))))
        (K.add (K.mul (co K X (v + 1)) (W K X (u + 2) (u + 1)))
          (K.neg (K.mul (co K X (u + 1)) (W K X (v + 2) (u + 1)))))
        = K.add (K.mul (co K X v) (W K X (u + 3) (u + 1))) (K.neg (K.mul (co K X (u + 1)) (W K X (v + 2) (u + 1))))
      lib_ring
    · intro h
      exact absurd (Nat.lt_of_lt_of_le huv h) (Nat.lt_irrefl u)
  | succ f =>
    have hb := CBMKern.dk_bc K X f 0 u v huv
    have st : dk0 K X (u + 1 + (f + 1)) u v = K.add (inc0 K X (u + 1 + f) u v) (CBMKern.dk K X 0 (u + 1 + f) u v) :=
      dk0_step K X (u + 1 + f) u v
    have b1 : CBMEven.whw K X 1 (u + 1 + f + 2) u = W K X (u + f + f + 5) (u + 1) := by
      rw [show u + f + f + 5 = u + (1 + (f + 2) + (f + 2)) by lib_nat]
      exact (CBMKern.whw_tr K X (f + 2) 1 u).trans (CBMKern.whw_hi K X (u + 1) _ u (Nat.le_refl _))
    have b3 : CBMEven.whw K X 2 (u + 1 + f + 1) u = W K X (u + f + f + 4) (u + 1) := by
      rw [show u + f + f + 4 = u + (2 + (f + 1) + (f + 1)) by lib_nat]
      exact (CBMKern.whw_tr K X (f + 1) 2 u).trans (CBMKern.whw_hi K X (u + 1) _ u (Nat.le_refl _))
    have z1 : CBMEven.wtm K X (u + 1 + f + 1) 0 u = K.zero := by
      rw [show u + 1 + f + 1 = u + (f + 1) + 1 by lib_nat]; exact CBMKern.tm_zero K X u (f + 1) 0
    have z2 : CBMEven.wtm K X (u + 1 + f + 1) 1 u = K.zero := by
      rw [show u + 1 + f + 1 = u + (f + 1) + 1 by lib_nat]; exact CBMKern.tm_zero K X u (f + 1) 1
    constructor
    · intro h
      have h' : u + 1 + f + 1 ≤ v := h
      have ihc : CBMKern.dk K X 0 (u + 1 + f) u v
          = K.add (K.mul (co K X (v + 1)) (W K X (u + f + f + 4) (u + 1)))
              (K.neg (K.mul (co K X (u + f + 2)) (W K X (v + f + 3) (u + 1)))) := hb.1 (Nat.le_of_succ_le h')
      rw [st, ihc]
      unfold inc0 Lagrange.minor
      rw [b1, b3, z1, z2, CBMKern.whw_hi K X (u + 1 + f + 2) 1 v (Nat.succ_le_succ h'),
        CBMKern.whw_hi K X (u + 1 + f + 1) 2 v (Nat.le_succ_of_le h'),
        CBMKern.tm_ge K X (u + 1 + f + 1) 0 v h', CBMKern.tm_ge K X (u + 1 + f + 1) 1 v h',
        show u + (f + 1) + (f + 1) + 3 = u + f + f + 5 by lib_nat,
        show u + (f + 1) + 1 = u + f + 2 by lib_nat, show v + (f + 1) + 2 = v + f + 3 by lib_nat]
      show K.add (K.add (K.add (K.mul (W K X (u + f + f + 5) (u + 1)) (co K X v))
            (K.neg (K.mul (W K X (v + 1) (u + 1 + f + 2)) K.zero)))
          (K.neg (K.add (K.mul (W K X (u + f + f + 4) (u + 1)) (co K X (v + 1)))
            (K.neg (K.mul (W K X (v + 2) (u + 1 + f + 1)) K.zero)))))
        (K.add (K.mul (co K X (v + 1)) (W K X (u + f + f + 4) (u + 1)))
          (K.neg (K.mul (co K X (u + f + 2)) (W K X (v + f + 3) (u + 1)))))
        = K.add (K.mul (co K X v) (W K X (u + f + f + 5) (u + 1))) (K.neg (K.mul (co K X (u + f + 2)) (W K X (v + f + 3) (u + 1))))
      lib_ring
    · intro h
      obtain ⟨d, hd⟩ := CBMEven.le_dest v (u + (f + 1)) h
      have hz : u + 1 + f + 1 = v + d + 1 := by rw [← hd]; lib_nat
      have t1 : CBMEven.wtm K X (u + 1 + f + 1) 0 v = K.zero := by rw [hz]; exact CBMKern.tm_zero K X v d 0
      have t2 : CBMEven.wtm K X (u + 1 + f + 1) 1 v = K.zero := by rw [hz]; exact CBMKern.tm_zero K X v d 1
      rw [st]
      unfold inc0 Lagrange.minor
      rw [z1, z2, t1, t2]
      cases Nat.lt_or_ge v (u + 1 + f) with
      | inl hlt =>
        have hlt' : v < u + f + 1 := by rw [show u + f + 1 = u + 1 + f by lib_nat]; exact hlt
        rw [hb.2 (Nat.le_of_lt_succ hlt')]
        lib_ring
      | inr hge =>
        have e1 : CBMKern.dk K X 0 (u + 1 + f) u v
            = K.add (K.mul (co K X (v + 1)) (W K X (u + f + f + 4) (u + 1)))
                (K.neg (K.mul (co K X (u + f + 2)) (W K X (v + f + 3) (u + 1)))) := hb.1 hge
        obtain ⟨d', hd'⟩ := CBMEven.le_dest _ _ hge
        cases d' with
        | zero =>
          have hv : v = u + 1 + f := hd'
          rw [e1, hv, show u + 1 + f + 1 = u + f + 2 by lib_nat, show u + 1 + f + f + 3 = u + f + f + 4 by lib_nat]
          lib_ring
        | succ d'' =>
          have c1 := h
          rw [hd'] at c1
          have c2 : u + (f + 1) < u + 1 + f + (d'' + 1) := by
            rw [show u + 1 + f + (d'' + 1) = u + (f + 1) + d'' + 1 by lib_nat]
            exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
          exact absurd (Nat.lt_of_lt_of_le c2 c1) (Nat.lt_irrefl _)

/-- the chain from (-1, n+1) as a double sum -/
theorem chain0_dbl (NN n : Nat) :
    K.add (CBMEven.cbsum K X NN 0 n) (cbox0 K X NN (n + 1))
      = sumN K (fun j => sumN K (fun i => K.mul (Lagrange.minor K (co K X) (VGoodPair.yv K X) i j) (k0 K X n i j)) j) NN := by
  rw [CBMEven.cbs_dbl K X NN n 0]
  unfold cbox0
  rw [CauchyBinet2.cauchy_binet K (co K X) (VGoodPair.yv K X) (CBMEven.whw K X 1 (n + 1)) (CBMEven.whw K X 0 (n + 1)) NN]
  unfold CauchyBinet2.mm
  rw [← sumN_add K]
  apply sumN_ext K
  intro j
  try dsimp only
  rw [← sumN_add K]
  apply sumN_ext K
  intro i
  try dsimp only
  show _ = K.mul (Lagrange.minor K (co K X) (VGoodPair.yv K X) i j)
    (K.add (Lagrange.minor K (CBMEven.whw K X 1 (n + 1)) (CBMEven.whw K X 0 (n + 1)) i j) (CBMEven.bkern K X 0 n i j))
  lib_ring

end

/-! ### positivity -/

variable (O : ORing K)

theorem dk0_nn (X : List R) (hg : L1Full.Good K O X) (n u m : Nat) : O.le K.zero (dk0 K X n u (u + m + 1)) := by
  have huv : u < u + m + 1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  cases Nat.lt_or_ge u n with
  | inr hu =>
    rw [dk0_a K X n u (u + m + 1) hu (Nat.le_of_lt huv)]
    exact CBMKern.fs_nn2 K O X hg (n + 1) u (m + 1) 1 _ _ _ (by lib_nat) (by lib_nat) (by lib_nat)
  | inl hlt =>
    obtain ⟨f, hf⟩ := CBM2.lt_dest u n hlt
    rw [hf, show u + f + 1 = u + 1 + f by lib_nat]
    have hb := dk0_bc K X f u (u + m + 1) huv
    cases Nat.lt_or_ge (u + m + 1) (u + 1 + f) with
    | inl hv =>
      have hv' : u + m + 1 < u + f + 1 := by rw [show u + f + 1 = u + 1 + f by lib_nat]; exact hv
      rw [hb.2 (Nat.le_of_lt_succ hv')]
      exact O.le_refl _
    | inr hv =>
      rw [hb.1 hv]
      obtain ⟨d, hd⟩ := CBMEven.le_dest _ _ hv
      rw [hd]
      exact CBMKern.fs_nn2 K O X hg (u + 1) (u + f + 1) d (f + 2) _ _ _ (by lib_nat) (by lib_nat) (by lib_nat)

theorem k0_nn (X : List R) (hg : L1Full.Good K O X) (n u m : Nat) : O.le K.zero (k0 K X n u (u + m + 1)) := by
  have e : k0 K X n u (u + m + 1) = K.add (dk0 K X n u (u + m + 1)) (CBMEven.bkern K X 1 n u (u + m + 1)) := by
    unfold dk0; lib_ring
  rw [e]
  exact TopLC.add_nn K O _ _ (dk0_nn K O X hg n u m) (CBMKern.bk_nn K O X hg n 1 u m)

/-- a double sum against D with a kernel nonnegative above the diagonal is nonnegative -/
theorem dbl_nn (X : List R) (hg : L1Full.Good K O X) (kern : Nat → Nat → R)
    (hk : ∀ i m, O.le K.zero (kern i (i + m + 1))) (NN : Nat) :
    O.le K.zero (sumN K (fun j => sumN K (fun i => K.mul (Lagrange.minor K (co K X) (VGoodPair.yv K X) i j) (kern i j)) j) NN) := by
  apply CauchyBinet2.sum_nn K O
  intro j
  have t := Lagrange.sum_le_lt K O (fun _ => K.zero)
    (fun i => K.mul (Lagrange.minor K (co K X) (VGoodPair.yv K X) i j) (kern i j)) j
    (fun i hi => by
      obtain ⟨m, hm⟩ := CBM2.lt_dest i j hi
      subst hm
      exact O.mul_nonneg _ _ (VGoodTail.pair_all K O X hg i m) (hk i m))
  rw [CBM2.sum_zero] at t
  exact t

theorem lag_nn (X : List R) (Q : Nat) :
    O.le K.zero (K.add (K.mul (ReduceCBM.Mt K (Q + 1) 0 X) (ReduceCBM.Mt K (Q + 2) 0 X))
      (K.neg (K.mul (ReduceCBM.Mt K (Q + 1) 1 X) (ReduceCBM.Mt K (Q + 1) 1 X)))) := by
  rw [CBLib.mt_sum K (Q + 1) 0 X X.length (Nat.le_refl _), CBLib.mt_sum K (Q + 2) 0 X X.length (Nat.le_refl _),
    CBLib.mt_sum K (Q + 1) 1 X X.length (Nat.le_refl _)]
  have L := Lagrange.lagrange K (fun i => co K X (i + (Q + 1))) (fun i => co K X (i + (Q + 2))) X.length
  have hm : O.le K.zero (Lagrange.msq K (fun i => co K X (i + (Q + 1))) (fun i => co K X (i + (Q + 2))) X.length) :=
    CauchyBinet2.sum_nn K O _ (fun j => CauchyBinet2.sum_nn K O _ (fun i => CBLib.sq_nn K O _) j) _
  exact O.le_trans _ _ _ hm (TripleE.le_of_eq' K O _ _ L.symm)

/-- **CB-M at every odd N = 2Q+3**, every v-good list of every length -/
theorem cbm_odd (X : List R) (hg : L1Full.Good K O X) (Q : Nat) :
    O.le (K.mul (ReduceCBM.Mt K (Q + 1) 1 X) (ReduceCBM.Mt K (Q + 1) 1 X))
      (LibRing.sub K (K.mul (cgc K X X (Q + 1 + (Q + 1) + 1)) (cgc K X X (Q + 1 + (Q + 1) + 1)))
        (K.mul (cgc K X X (Q + 1 + (Q + 1))) (cgc K X X (Q + 2 + (Q + 2))))) := by
  rw [odd_id K X Q]
  have p1 : O.le K.zero (CBMEven.cbsum K X (X.length + Q + 2) 1 (Q + 1)) := by
    rw [CBMEven.cbs_dbl K X]
    exact dbl_nn K O X hg _ (fun i m => CBMKern.bk_nn K O X hg (Q + 1) 1 i m) _
  have p0' : O.le K.zero (K.add (CBMEven.cbsum K X (X.length + Q + 2) 0 (Q + 1)) (cbox0 K X (X.length + Q + 2) (Q + 1 + 1))) := by
    rw [chain0_dbl K X]
    exact dbl_nn K O X hg _ (fun i m => k0_nn K O X hg (Q + 1) i m) _
  have p0 : O.le K.zero (K.add (CBMEven.cbsum K X (X.length + Q + 2) 0 (Q + 1)) (cbox0 K X (X.length + Q + 2) (Q + 2))) := p0'
  have pl := lag_nn K O X Q
  have s := TopLC.add_nn K O _ _ (TopLC.add_nn K O _ _ p1 p1) (TopLC.add_nn K O _ _ (TopLC.add_nn K O _ _ p0 p0) pl)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.add_le_add _ _ _ _ (O.le_refl _) s)
  lib_ring

/-- **(A) at every even index n = 2Q+2**, every v-good list of every length -/
theorem a_even (X : List R) (hg : L1Full.Good K O X) (Q : Nat) :
    O.le (K.mul (LibRing.castN K ((Q + Q + 2 + 2) * (Q + Q + 2 + 2))) (K.mul (cgc K X X (Q + Q + 2)) (cgc K X X (Q + Q + 2 + 2))))
      (K.mul (LibRing.castN K ((Q + Q + 2 + 1) * (Q + Q + 2 + 3))) (K.mul (cgc K X X (Q + Q + 2 + 1)) (cgc K X X (Q + Q + 2 + 1)))) := by
  have h := cbm_odd K O X hg Q
  rw [show Q + 1 + (Q + 1) = Q + Q + 2 by lib_nat, show Q + 2 + (Q + 2) = Q + Q + 2 + 2 by lib_nat] at h
  exact ReduceCBM.a_of_cbm K O X hg (Q + Q + 2) (Q + 1) 1 (by decide) (by lib_nat) h

end CBMOdd

#print axioms CBMOdd.ip_tm_y00
#print axioms CBMOdd.odd_id
#print axioms CBMOdd.dk0_step
#print axioms CBMOdd.dk0_a
#print axioms CBMOdd.dk0_bc
#print axioms CBMOdd.chain0_dbl
#print axioms CBMOdd.dk0_nn
#print axioms CBMOdd.k0_nn
#print axioms CBMOdd.dbl_nn
#print axioms CBMOdd.lag_nn
#print axioms CBMOdd.cbm_odd
#print axioms CBMOdd.a_even
