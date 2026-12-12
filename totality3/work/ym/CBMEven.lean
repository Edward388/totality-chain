/-
  ym/CBMEven — T45, G69b3f: the CB-M identity for every even N = 2Q+2 and every list, as a telescoping sum.
  With the staircase sums G(k,n) = sum_{s<n} Mt(s, k + 2(n-1-s))  (G(k,0) = 0, G(k,n+1) = G(k+2,n) + Mt(n,k)):
    c_{2P} = G(2,P) + G(0,P+1),  c_{2P+1} = 2 G(1,P+1)                         (c_even, c_odd)
    c_N^2 - c_{N-1} c_{N+1} - M_N^2 = 4 Phi(0,P),   Phi(g,n) = G(g+2,n)G(g,n+1) - G(g+1,n)G(g+1,n+1).
  The bottom-truncated windows Hw(k,n)(u) = sum_{s<n, s<=u} x_{u+k+2(n-1-s)} have
    <x, Hw(k,n)> = G(k,n),  <y, Hw(k+1,n+1)> = G(k+2,n) + G(k,n+2)   (y = chi_1 x),
  so the Cauchy–Binet value of the box (g,n+1) is Phi(g,n+1) - Phi(g+1,n) and the boxes telescope:
    c_N^2 - c_{N-1} c_{N+1} - M_N^2 = 4 sum_{j<i} D(i,j) Kern(i,j)   (even_id, even_dbl).
  Hence CB-M at N = 2Q+2 follows from Kern >= 0 (cbm_even_of_kern). Lean 4 core only, no axioms.
-/
import ym.CBLib

namespace CBMEven

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom

variable {R : Type} (K : DetChain.CRing R)

/-! ### staircase sums -/

/-- sgf cdp k n = sum_{s<n} cdp s (k + 2(n-1-s)) -/
def sgf (φ : Nat → Nat → R) : Nat → Nat → R
  | _, 0 => K.zero
  | k, n + 1 => K.add (sgf φ (k + 2) n) (φ n k)

theorem gf_ext (φ ψ : Nat → Nat → R) (h : ∀ s e, φ s e = ψ s e) : ∀ (n k : Nat), sgf K φ k n = sgf K ψ k n
  | 0, _ => rfl
  | n + 1, k => by
    show K.add (sgf K φ (k + 2) n) (φ n k) = K.add (sgf K ψ (k + 2) n) (ψ n k)
    rw [gf_ext φ ψ h n (k + 2), h n k]

theorem gf_add (φ ψ : Nat → Nat → R) : ∀ (n k : Nat),
    sgf K (fun s e => K.add (φ s e) (ψ s e)) k n = K.add (sgf K φ k n) (sgf K ψ k n)
  | 0, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1, k => by
    show K.add (sgf K (fun s e => K.add (φ s e) (ψ s e)) (k + 2) n) (K.add (φ n k) (ψ n k))
      = K.add (K.add (sgf K φ (k + 2) n) (φ n k)) (K.add (sgf K ψ (k + 2) n) (ψ n k))
    rw [gf_add φ ψ n (k + 2)]
    lib_ring

/-- peel the s = 0 term -/
theorem gf_peel (φ : Nat → Nat → R) : ∀ (n k : Nat),
    sgf K φ k (n + 1) = K.add (φ 0 (k + n + n)) (sgf K (fun s e => φ (s + 1) e) k n)
  | 0, k => by
    show K.add K.zero (φ 0 k) = K.add (φ 0 k) K.zero
    lib_ring
  | n + 1, k => by
    show K.add (sgf K φ (k + 2) (n + 1)) (φ (n + 1) k)
      = K.add (φ 0 (k + (n + 1) + (n + 1))) (K.add (sgf K (fun s e => φ (s + 1) e) (k + 2) n) (φ (n + 1) k))
    rw [gf_peel φ n (k + 2), show k + 2 + n + n = k + (n + 1) + (n + 1) by lib_nat]
    lib_ring

/-- the product staircase of a sequence -/
def sff (f : Nat → R) (k n : Nat) : R := sgf K (fun s e => K.mul (f s) (f (s + e))) k n

theorem ff_succ (f : Nat → R) (k n : Nat) :
    sgf K (fun s e => K.mul (f (s + 1)) (f (s + 1 + e))) k n = sff K (fun i => f (i + 1)) k n := by
  unfold sff
  apply gf_ext K
  intro s e
  rw [show s + 1 + e = s + e + 1 by lib_nat]

theorem cs_odd : ∀ (P : Nat) (f : Nat → R), CBLib.cs K f (P + P + 1) = K.add (sff K f 1 (P + 1)) (sff K f 1 (P + 1))
  | 0, f => by
    show K.add (K.mul (f 0) (f 1)) (K.mul (f 0) (f 1))
      = K.add (K.add K.zero (K.mul (f 0) (f 1))) (K.add K.zero (K.mul (f 0) (f 1)))
    lib_ring
  | P + 1, f => by
    rw [show P + 1 + (P + 1) + 1 = P + P + 1 + 2 by lib_nat]
    show K.add (K.add (K.mul (f 0) (f (P + P + 1 + 2))) (K.mul (f 0) (f (P + P + 1 + 2))))
        (CBLib.cs K (fun i => f (i + 1)) (P + P + 1)) = _
    rw [cs_odd P (fun i => f (i + 1))]
    have e : sff K f 1 (P + 1 + 1) = K.add (K.mul (f 0) (f (P + P + 1 + 2))) (sff K (fun i => f (i + 1)) 1 (P + 1)) := by
      show sgf K (fun s e => K.mul (f s) (f (s + e))) 1 (P + 1 + 1) = _
      rw [gf_peel K _ (P + 1) 1, ff_succ K f 1 (P + 1), show 0 + (1 + (P + 1) + (P + 1)) = P + P + 1 + 2 by lib_nat]
    rw [e]
    lib_ring

theorem cs_even : ∀ (P : Nat) (f : Nat → R), CBLib.cs K f (P + P) = K.add (sff K f 2 P) (sff K f 0 (P + 1))
  | 0, f => by
    show K.mul (f 0) (f 0) = K.add K.zero (K.add K.zero (K.mul (f 0) (f 0)))
    lib_ring
  | P + 1, f => by
    rw [show P + 1 + (P + 1) = P + P + 2 by lib_nat]
    show K.add (K.add (K.mul (f 0) (f (P + P + 2))) (K.mul (f 0) (f (P + P + 2))))
        (CBLib.cs K (fun i => f (i + 1)) (P + P)) = _
    rw [cs_even P (fun i => f (i + 1))]
    have e2 : sff K f 2 (P + 1) = K.add (K.mul (f 0) (f (P + P + 2))) (sff K (fun i => f (i + 1)) 2 P) := by
      show sgf K (fun s e => K.mul (f s) (f (s + e))) 2 (P + 1) = _
      rw [gf_peel K _ P 2, ff_succ K f 2 P, show 0 + (2 + P + P) = P + P + 2 by lib_nat]
    have e0 : sff K f 0 (P + 1 + 1) = K.add (K.mul (f 0) (f (P + P + 2))) (sff K (fun i => f (i + 1)) 0 (P + 1)) := by
      show sgf K (fun s e => K.mul (f s) (f (s + e))) 0 (P + 1 + 1) = _
      rw [gf_peel K _ (P + 1) 0, ff_succ K f 0 (P + 1), show 0 + (0 + (P + 1) + (P + 1)) = P + P + 2 by lib_nat]
    rw [e2, e0]
    lib_ring

/-! ### the even and odd coefficients as staircases -/

section
variable (X : List R)

/-- G(k,n) = sum_{s<n} Mt(s, k + 2(n-1-s)) -/
def sg (k n : Nat) : R := sgf K (fun s e => ReduceCBM.Mt K s e X) k n

/-- one more row: G(k,n+1) = r_{k+2n} + G(k,n) - F(k,n) -/
theorem g_step (k n : Nat) :
    sg K X k (n + 1) = K.add (K.add (ReduceCBM.Mt K 0 (k + n + n) X) (sg K X k n)) (K.neg (sff K (co K X) k n)) := by
  unfold sg
  rw [gf_peel K _ n k]
  have h : sgf K (fun s e => ReduceCBM.Mt K s e X) k n
      = sgf K (fun s e => K.add (K.mul (co K X s) (co K X (s + e))) (ReduceCBM.Mt K (s + 1) e X)) k n :=
    gf_ext K _ _ (fun s e => CBLib.mt_step K s e X) n k
  rw [h, gf_add]
  unfold sff
  lib_ring

theorem c_even : ∀ (P : Nat), cgc K X X (P + P) = K.add (sg K X 2 P) (sg K X 0 (P + 1))
  | 0 => by
    have hc0 : cgc K X X 0 = Corr.rr K 0 X :=
      (CBM2.bil_ext K X _ _ (fun j k => Corr.cg0 j k)).trans (Corr.dist0_bil K X)
    show cgc K X X 0 = _
    rw [hc0, CBLib.rr_mt K 0 X]
    show _ = K.add K.zero (K.add K.zero (ReduceCBM.Mt K 0 0 X))
    lib_ring
  | P + 1 => by
    have st : K.add (cgc K X X (P + P + 2)) (RhoC.bil K X (fun j k => dl (P + P) (j + k)))
        = K.add (cgc K X X (P + P)) (RhoC.bil K X (fun j k => dl (P + P + 2) (dist j k))) := RhoC.cgc_step K X (P + P)
    have dd : RhoC.bil K X (fun j k => dl (P + P + 2) (dist j k))
        = K.add (Corr.rr K (P + P + 2) X) (Corr.rr K (P + P + 2) X) := Corr.dist_bil K (P + P + 1) X
    have cc : RhoC.bil K X (fun j k => dl (P + P) (j + k)) = CBLib.cs K (co K X) (P + P) := CBLib.conv_cs K (P + P) X
    rw [dd, cc, cs_even K P, c_even P, CBLib.rr_mt K (P + P + 2) X] at st
    have e := CBM2.eq_of_add K _ _ _ st
    rw [show P + 1 + (P + 1) = P + P + 2 by lib_nat, e, g_step K X 2 P, g_step K X 0 (P + 1),
      show 2 + P + P = P + P + 2 by lib_nat, show 0 + (P + 1) + (P + 1) = P + P + 2 by lib_nat]
    lib_ring

theorem c_odd : ∀ (P : Nat), cgc K X X (P + P + 1) = K.add (sg K X 1 (P + 1)) (sg K X 1 (P + 1))
  | 0 => by
    have hc1 : cgc K X X 1 = K.add (Corr.rr K 1 X) (Corr.rr K 1 X) :=
      (CBM2.bil_ext K X _ _ (fun j k => Corr.cg1 j k)).trans (Corr.dist_bil K 0 X)
    show cgc K X X 1 = _
    rw [hc1, CBLib.rr_mt K 1 X]
    show _ = K.add (K.add K.zero (ReduceCBM.Mt K 0 1 X)) (K.add K.zero (ReduceCBM.Mt K 0 1 X))
    lib_ring
  | P + 1 => by
    have st : K.add (cgc K X X (P + P + 1 + 2)) (RhoC.bil K X (fun j k => dl (P + P + 1) (j + k)))
        = K.add (cgc K X X (P + P + 1)) (RhoC.bil K X (fun j k => dl (P + P + 1 + 2) (dist j k))) :=
      RhoC.cgc_step K X (P + P + 1)
    have dd : RhoC.bil K X (fun j k => dl (P + P + 1 + 2) (dist j k))
        = K.add (Corr.rr K (P + P + 1 + 2) X) (Corr.rr K (P + P + 1 + 2) X) := Corr.dist_bil K (P + P + 2) X
    have cc : RhoC.bil K X (fun j k => dl (P + P + 1) (j + k)) = CBLib.cs K (co K X) (P + P + 1) :=
      CBLib.conv_cs K (P + P + 1) X
    rw [dd, cc, cs_odd K P, c_odd P, CBLib.rr_mt K (P + P + 1 + 2) X] at st
    have e := CBM2.eq_of_add K _ _ _ st
    rw [show P + 1 + (P + 1) + 1 = P + P + 1 + 2 by lib_nat, e, g_step K X 1 (P + 1),
      show 1 + (P + 1) + (P + 1) = P + P + 1 + 2 by lib_nat]
    lib_ring

/-! ### bottom-truncated windows -/

/-- wtm n k u = [n <= u] x_{u+k} -/
def wtm : Nat → Nat → Nat → R
  | 0, k, u => co K X (u + k)
  | _ + 1, _, 0 => K.zero
  | n + 1, k, u + 1 => wtm n (k + 1) u

theorem tm_hi : ∀ (n i k : Nat), wtm K X n k (i + n) = co K X (i + n + k)
  | 0, _, _ => rfl
  | n + 1, i, k => by
    show wtm K X n (k + 1) (i + n) = _
    rw [tm_hi n i (k + 1), show i + n + (k + 1) = i + (n + 1) + k by lib_nat]

/-- the lower part of the window inner product vanishes -/
theorem tm_low : ∀ (n : Nat) (f : Nat → R) (k : Nat), sumN K (fun u => K.mul (f u) (wtm K X n k u)) n = K.zero
  | 0, _, _ => rfl
  | n + 1, f, k => by
    rw [sumN_shift K]
    show K.add (K.mul (f 0) K.zero) (sumN K (fun u => K.mul (f (u + 1)) (wtm K X n (k + 1) u)) n) = K.zero
    rw [tm_low n (fun u => f (u + 1)) (k + 1)]
    lib_ring

theorem ip_tm (f : Nat → R) (n k m : Nat) :
    CauchyBinet2.ip K f (wtm K X n k) (m + n) = sumN K (fun i => K.mul (f (i + n)) (co K X (i + n + k))) m := by
  unfold CauchyBinet2.ip
  rw [CBLib.sumN_peel K _ n m, tm_low K X n f k]
  rw [sumN_ext K (fun i => K.mul (f (i + n)) (wtm K X n k (i + n))) (fun i => K.mul (f (i + n)) (co K X (i + n + k)))
    (fun i => by rw [tm_hi K X n i k]) m]
  lib_ring

theorem le_dest (a b : Nat) (h : a ≤ b) : ∃ d, b = a + d := by
  obtain ⟨d, hd⟩ := CBM2.lt_dest a (b + 1) (Nat.succ_le_succ h)
  exact ⟨d, Nat.succ.inj hd⟩

theorem sum_mt (s e m : Nat) (hm : X.length ≤ m) (g : Nat → R)
    (hg : ∀ i, g i = K.mul (co K X (i + s)) (co K X (i + s + e))) : sumN K g m = ReduceCBM.Mt K s e X := by
  rw [CBLib.mt_sum K s e X m hm]
  exact sumN_ext K _ _ hg m

theorem ip_tm_x (n k NN : Nat) (h : X.length + n ≤ NN) :
    CauchyBinet2.ip K (co K X) (wtm K X n k) NN = ReduceCBM.Mt K n k X := by
  obtain ⟨d, hd⟩ := le_dest _ _ h
  rw [hd, show X.length + n + d = X.length + d + n by lib_nat, ip_tm]
  exact sum_mt K X n k _ (Nat.le_add_right _ _) _ (fun _ => rfl)

theorem ip_tm_y0 (k NN : Nat) (h : X.length + 1 ≤ NN) :
    CauchyBinet2.ip K (VGoodPair.yv K X) (wtm K X 0 (k + 1)) NN
      = K.add (ReduceCBM.Mt K 0 (k + 2) X) (ReduceCBM.Mt K 1 k X) := by
  obtain ⟨d, hd⟩ := le_dest _ _ h
  rw [hd, show X.length + 1 + d = X.length + d + 1 + 0 by lib_nat, ip_tm]
  rw [sumN_ext K _ (fun i => K.add (K.mul (VGoodTail.cm K X i) (co K X (i + 0 + (k + 1))))
      (K.mul (co K X (i + 1)) (co K X (i + 1 + k))))
    (fun i => by
      try dsimp only
      rw [VGoodTail.yv_eq, show i + 0 + (k + 1) = i + 1 + k by lib_nat, Nat.add_zero]
      lib_ring), sumN_add K]
  have a1 : sumN K (fun i => K.mul (co K X (i + 1)) (co K X (i + 1 + k))) (X.length + d + 1)
      = ReduceCBM.Mt K 1 k X := sum_mt K X 1 k _ (Nat.le_succ_of_le (Nat.le_add_right _ _)) _ (fun _ => rfl)
  have a0 : sumN K (fun i => K.mul (VGoodTail.cm K X i) (co K X (i + 0 + (k + 1)))) (X.length + d + 1)
      = ReduceCBM.Mt K 0 (k + 2) X := by
    rw [sumN_shift K]
    show K.add (K.mul K.zero _) (sumN K (fun i => K.mul (co K X i) (co K X (i + 1 + 0 + (k + 1)))) (X.length + d)) = _
    have s0 := sum_mt K X 0 (k + 2) (X.length + d) (Nat.le_add_right _ _)
      (fun i => K.mul (co K X i) (co K X (i + 1 + 0 + (k + 1)))) (fun i => by
        show K.mul (co K X i) (co K X (i + 1 + 0 + (k + 1))) = K.mul (co K X (i + 0)) (co K X (i + 0 + (k + 2)))
        rw [show i + 1 + 0 + (k + 1) = i + 0 + (k + 2) by lib_nat]
        rfl)
    rw [s0]
    lib_ring
  rw [a0, a1]

theorem ip_tm_y (n k NN : Nat) (h : X.length + n + 1 ≤ NN) :
    CauchyBinet2.ip K (VGoodPair.yv K X) (wtm K X (n + 1) (k + 1)) NN
      = K.add (ReduceCBM.Mt K n (k + 2) X) (ReduceCBM.Mt K (n + 2) k X) := by
  obtain ⟨d, hd⟩ := le_dest _ _ h
  rw [hd, show X.length + n + 1 + d = X.length + d + (n + 1) by lib_nat, ip_tm]
  rw [sumN_ext K _ (fun i => K.add (K.mul (co K X (i + n)) (co K X (i + n + (k + 2))))
      (K.mul (co K X (i + (n + 2))) (co K X (i + (n + 2) + k))))
    (fun i => by
      try dsimp only
      rw [VGoodTail.yv_eq, show i + (n + 1) + (k + 1) = i + n + (k + 2) by lib_nat,
        show i + (n + 1) + 1 = i + (n + 2) by lib_nat, show i + n + (k + 2) = i + (n + 2) + k by lib_nat]
      show K.mul (K.add (co K X (i + n)) (co K X (i + (n + 2)))) (co K X (i + (n + 2) + k)) = _
      lib_ring), sumN_add K]
  rw [sum_mt K X n (k + 2) _ (Nat.le_add_right _ _) _ (fun _ => rfl),
    sum_mt K X (n + 2) k _ (Nat.le_add_right _ _) _ (fun _ => rfl)]

/-- the bottom-truncated window Hw(k,n) -/
def whw : Nat → Nat → Nat → R
  | _, 0 => fun _ => K.zero
  | k, n + 1 => fun u => K.add (whw (k + 2) n u) (wtm K X n k u)

theorem ip_add (f g h : Nat → R) : ∀ (NN : Nat),
    CauchyBinet2.ip K f (fun u => K.add (g u) (h u)) NN
      = K.add (CauchyBinet2.ip K f g NN) (CauchyBinet2.ip K f h NN)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | NN + 1 => by
    show K.add (CauchyBinet2.ip K f (fun u => K.add (g u) (h u)) NN) (K.mul (f NN) (K.add (g NN) (h NN)))
      = K.add (K.add (CauchyBinet2.ip K f g NN) (K.mul (f NN) (g NN))) (K.add (CauchyBinet2.ip K f h NN) (K.mul (f NN) (h NN)))
    rw [ip_add f g h NN]
    lib_ring

theorem ip_zero (f : Nat → R) : ∀ (NN : Nat), CauchyBinet2.ip K f (fun _ => K.zero) NN = K.zero
  | 0 => rfl
  | NN + 1 => by
    show K.add (CauchyBinet2.ip K f (fun _ => K.zero) NN) (K.mul (f NN) K.zero) = K.zero
    rw [ip_zero f NN]
    lib_ring

theorem hw_x : ∀ (n k NN : Nat), X.length + n ≤ NN → CauchyBinet2.ip K (co K X) (whw K X k n) NN = sg K X k n
  | 0, _, NN, _ => ip_zero K _ NN
  | n + 1, k, NN, h => by
    have e3 : CauchyBinet2.ip K (co K X) (whw K X k (n + 1)) NN
        = K.add (CauchyBinet2.ip K (co K X) (whw K X (k + 2) n) NN) (CauchyBinet2.ip K (co K X) (wtm K X n k) NN) :=
      ip_add K (co K X) (whw K X (k + 2) n) (wtm K X n k) NN
    rw [e3, hw_x n (k + 2) NN (Nat.le_of_succ_le h), ip_tm_x K X n k NN (Nat.le_of_succ_le h)]
    rfl

theorem hw_y : ∀ (n k NN : Nat), X.length + n + 1 ≤ NN →
    CauchyBinet2.ip K (VGoodPair.yv K X) (whw K X (k + 1) (n + 1)) NN = K.add (sg K X (k + 2) n) (sg K X k (n + 2))
  | 0, k, NN, h => by
    have e3 : CauchyBinet2.ip K (VGoodPair.yv K X) (whw K X (k + 1) 1) NN
        = K.add (CauchyBinet2.ip K (VGoodPair.yv K X) (fun _ => K.zero) NN)
            (CauchyBinet2.ip K (VGoodPair.yv K X) (wtm K X 0 (k + 1)) NN) :=
      ip_add K (VGoodPair.yv K X) (fun _ => K.zero) (wtm K X 0 (k + 1)) NN
    rw [e3, ip_zero, ip_tm_y0 K X k NN h]
    show _ = K.add K.zero (K.add (K.add K.zero (ReduceCBM.Mt K 0 (k + 2) X)) (ReduceCBM.Mt K 1 k X))
    lib_ring
  | n + 1, k, NN, h => by
    have e3 : CauchyBinet2.ip K (VGoodPair.yv K X) (whw K X (k + 1) (n + 2)) NN
        = K.add (CauchyBinet2.ip K (VGoodPair.yv K X) (whw K X (k + 2 + 1) (n + 1)) NN)
            (CauchyBinet2.ip K (VGoodPair.yv K X) (wtm K X (n + 1) (k + 1)) NN) :=
      ip_add K (VGoodPair.yv K X) (whw K X (k + 2 + 1) (n + 1)) (wtm K X (n + 1) (k + 1)) NN
    rw [e3, hw_y n (k + 2) NN (Nat.le_of_succ_le h), ip_tm_y K X n k NN (Nat.le_of_succ_le h)]
    show _ = K.add (K.add (sg K X (k + 2 + 2) n) (ReduceCBM.Mt K n (k + 2) X))
      (K.add (sg K X (k + 2) (n + 2)) (ReduceCBM.Mt K (n + 2) k X))
    lib_ring

/-! ### the boxes and their telescoping -/

/-- the Christoffel–Darboux potential Phi(g,n) -/
def cdp (g n : Nat) : R :=
  K.add (K.mul (sg K X (g + 2) n) (sg K X g (n + 1))) (K.neg (K.mul (sg K X (g + 1) n) (sg K X (g + 1) (n + 1))))

/-- the Cauchy–Binet value of the box (g,n) -/
def cbox (NN g n : Nat) : R :=
  K.add (K.mul (CauchyBinet2.ip K (co K X) (whw K X (g + 2) n) NN) (CauchyBinet2.ip K (VGoodPair.yv K X) (whw K X (g + 1) n) NN))
    (K.neg (K.mul (CauchyBinet2.ip K (co K X) (whw K X (g + 1) n) NN) (CauchyBinet2.ip K (VGoodPair.yv K X) (whw K X (g + 2) n) NN)))

def cbsum (NN : Nat) : Nat → Nat → R
  | _, 0 => K.zero
  | g, n + 1 => K.add (cbox K X NN g (n + 1)) (cbsum NN (g + 1) n)

theorem cbx_eq (NN g n : Nat) (h : X.length + n + 1 ≤ NN) :
    cbox K X NN g (n + 1) = K.add (cdp K X g (n + 1)) (K.neg (cdp K X (g + 1) n)) := by
  unfold cbox
  have x2 : CauchyBinet2.ip K (co K X) (whw K X (g + 2) (n + 1)) NN = sg K X (g + 2) (n + 1) := hw_x K X (n + 1) (g + 2) NN h
  have x1 : CauchyBinet2.ip K (co K X) (whw K X (g + 1) (n + 1)) NN = sg K X (g + 1) (n + 1) := hw_x K X (n + 1) (g + 1) NN h
  have y2 : CauchyBinet2.ip K (VGoodPair.yv K X) (whw K X (g + 2) (n + 1)) NN = K.add (sg K X (g + 3) n) (sg K X (g + 1) (n + 2)) :=
    hw_y K X n (g + 1) NN h
  have y1 : CauchyBinet2.ip K (VGoodPair.yv K X) (whw K X (g + 1) (n + 1)) NN = K.add (sg K X (g + 2) n) (sg K X g (n + 2)) :=
    hw_y K X n g NN h
  rw [x2, x1, y2, y1]
  show _ = K.add (K.add (K.mul (sg K X (g + 2) (n + 1)) (sg K X g (n + 2)))
      (K.neg (K.mul (sg K X (g + 1) (n + 1)) (sg K X (g + 1) (n + 2)))))
    (K.neg (K.add (K.mul (sg K X (g + 3) n) (sg K X (g + 1) (n + 1)))
      (K.neg (K.mul (sg K X (g + 2) n) (sg K X (g + 2) (n + 1))))))
  lib_ring

theorem cbs_eq : ∀ (n g NN : Nat), X.length + n ≤ NN → cbsum K X NN g n = cdp K X g n
  | 0, g, _, _ => by
    show K.zero = K.add (K.mul K.zero (sg K X g 1)) (K.neg (K.mul K.zero (sg K X (g + 1) 1)))
    lib_ring
  | n + 1, g, NN, h => by
    show K.add (cbox K X NN g (n + 1)) (cbsum K X NN (g + 1) n) = _
    rw [cbx_eq K X NN g n h, cbs_eq n (g + 1) NN (Nat.le_of_succ_le h)]
    lib_ring

/-- **the even CB-M identity**: c_N^2 - c_{N-1} c_{N+1} = M_N^2 + 4 cbs, N = 2Q+2, every list -/
theorem even_id (Q : Nat) :
    LibRing.sub K (K.mul (cgc K X X (Q + 1 + (Q + 1))) (cgc K X X (Q + 1 + (Q + 1))))
        (K.mul (cgc K X X (Q + Q + 1)) (cgc K X X (Q + 1 + (Q + 1) + 1)))
      = K.add (K.mul (ReduceCBM.Mt K (Q + 1) 0 X) (ReduceCBM.Mt K (Q + 1) 0 X))
          (K.add (K.add (cbsum K X (X.length + Q + 1) 0 (Q + 1)) (cbsum K X (X.length + Q + 1) 0 (Q + 1)))
            (K.add (cbsum K X (X.length + Q + 1) 0 (Q + 1)) (cbsum K X (X.length + Q + 1) 0 (Q + 1)))) := by
  rw [cbs_eq K X (Q + 1) 0 (X.length + Q + 1) (Nat.le_refl _), c_even K X (Q + 1), c_odd K X Q, c_odd K X (Q + 1)]
  have p : cdp K X 0 (Q + 1) = K.add (K.mul (sg K X 2 (Q + 1)) (K.add (sg K X 2 (Q + 1)) (ReduceCBM.Mt K (Q + 1) 0 X)))
      (K.neg (K.mul (sg K X 1 (Q + 1)) (sg K X 1 (Q + 1 + 1)))) := rfl
  have g0 : sg K X 0 (Q + 1 + 1) = K.add (sg K X 2 (Q + 1)) (ReduceCBM.Mt K (Q + 1) 0 X) := rfl
  rw [p, g0]
  unfold LibRing.sub
  lib_ring

/-! ### the double-sum (kernel) form -/

def bkern : Nat → Nat → Nat → Nat → R
  | _, 0 => fun _ _ => K.zero
  | g, n + 1 => fun i j => K.add (Lagrange.minor K (whw K X (g + 2) (n + 1)) (whw K X (g + 1) (n + 1)) i j) (bkern (g + 1) n i j)

theorem cbs_dbl (NN : Nat) : ∀ (n g : Nat), cbsum K X NN g n
    = sumN K (fun j => sumN K (fun i => K.mul (Lagrange.minor K (co K X) (VGoodPair.yv K X) i j) (bkern K X g n i j)) j) NN
  | 0, _ => by
    show K.zero = _
    rw [sumN_ext K _ (fun _ => K.zero) (fun j => by
      show sumN K (fun i => K.mul (Lagrange.minor K (co K X) (VGoodPair.yv K X) i j) K.zero) j = K.zero
      rw [sumN_ext K _ (fun _ => K.zero) (fun i => by lib_ring) j, CBM2.sum_zero]) NN, CBM2.sum_zero]
  | n + 1, g => by
    show K.add (cbox K X NN g (n + 1)) (cbsum K X NN (g + 1) n) = _
    rw [cbs_dbl NN n (g + 1)]
    unfold cbox
    rw [CauchyBinet2.cauchy_binet K (co K X) (VGoodPair.yv K X) (whw K X (g + 2) (n + 1)) (whw K X (g + 1) (n + 1)) NN]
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
      (K.add (Lagrange.minor K (whw K X (g + 2) (n + 1)) (whw K X (g + 1) (n + 1)) i j) (bkern K X (g + 1) n i j))
    lib_ring

end

variable (O : ORing K)

/-- **CB-M at N = 2Q+2 for every v-good list, given the summed kernel is nonnegative** -/
theorem cbm_even_of_kern (X : List R) (hg : L1Full.Good K O X) (Q : Nat)
    (hk : ∀ i m, O.le K.zero (bkern K X 0 (Q + 1) i (i + m + 1))) :
    O.le (K.mul (ReduceCBM.Mt K (Q + 1) 0 X) (ReduceCBM.Mt K (Q + 1) 0 X))
      (LibRing.sub K (K.mul (cgc K X X (Q + 1 + (Q + 1))) (cgc K X X (Q + 1 + (Q + 1))))
        (K.mul (cgc K X X (Q + Q + 1)) (cgc K X X (Q + 1 + (Q + 1) + 1)))) := by
  rw [even_id K X Q]
  have pa : O.le K.zero (cbsum K X (X.length + Q + 1) 0 (Q + 1)) := by
    rw [cbs_dbl K X]
    apply CauchyBinet2.sum_nn K O
    intro j
    have t := Lagrange.sum_le_lt K O (fun _ => K.zero)
      (fun i => K.mul (Lagrange.minor K (co K X) (VGoodPair.yv K X) i j) (bkern K X 0 (Q + 1) i j)) j
      (fun i hi => by
        obtain ⟨m, hm⟩ := CBM2.lt_dest i j hi
        subst hm
        exact O.mul_nonneg _ _ (VGoodTail.pair_all K O X hg i m) (hk i m))
    rw [CBM2.sum_zero] at t
    exact t
  have s2 := TopLC.add_nn K O _ _ pa pa
  have s4 := TopLC.add_nn K O _ _ s2 s2
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.add_le_add _ _ _ _ (O.le_refl _) s4)
  lib_ring

end CBMEven

#print axioms CBMEven.gf_ext
#print axioms CBMEven.gf_add
#print axioms CBMEven.gf_peel
#print axioms CBMEven.ff_succ
#print axioms CBMEven.cs_odd
#print axioms CBMEven.cs_even
#print axioms CBMEven.g_step
#print axioms CBMEven.c_even
#print axioms CBMEven.c_odd
#print axioms CBMEven.tm_hi
#print axioms CBMEven.tm_low
#print axioms CBMEven.ip_tm
#print axioms CBMEven.le_dest
#print axioms CBMEven.sum_mt
#print axioms CBMEven.ip_tm_x
#print axioms CBMEven.ip_tm_y0
#print axioms CBMEven.ip_tm_y
#print axioms CBMEven.ip_add
#print axioms CBMEven.ip_zero
#print axioms CBMEven.hw_x
#print axioms CBMEven.hw_y
#print axioms CBMEven.cbx_eq
#print axioms CBMEven.cbs_eq
#print axioms CBMEven.even_id
#print axioms CBMEven.cbs_dbl
#print axioms CBMEven.cbm_even_of_kern
