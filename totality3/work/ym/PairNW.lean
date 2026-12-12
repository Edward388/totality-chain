/-
  ym/PairNW — T45, G78m 6f-A′-2b (n ≥ 1): the matched pairs of PairN are the σ–δ pairs, written with the heat
  weights wgt(M, d) = (M² − d²) x^{M²+d²} (HeatR.wgt) over the δ-windows, c = k + m + 1:
    winE k M = wgt(M, 0) + Σ_{t=1}^{k} 2 wgt(M, 2t)          (|δ| ≤ 2k, δ even)
    winO k M = Σ_{t=0}^{k} 2 wgt(M, 2t + 1)                  (|δ| ≤ 2k + 1, δ odd)
    pairE_win   pairE k m x = (2k+2) x^{4k+3} winE k (2c) − (2k+1) winO k (2c+1)          (n = 2k)
    pairO_win   pairO k m x = (2k+3) x^{4k+5} winO k (2c+1) − (2k+2) winE (k+1) (2c+2)    (n = 2k + 1)
  i.e. pair_n(σ) = (n+2) x^{2n+3} Σ_{|δ|≤n} wgt(σ, δ) − (n+1) Σ_{|δ′|≤n+1} wgt(σ+1, δ′) with σ = n + 2 + 2m.
  Tools: sum_pts_ext (termwise equality on pts k, using t′ + 1 + r = k), sum_pts_succ (shift of pts (k+1)),
  wgt_eq / wgt2_eq, tm3_gen / tm15_gen (a matched term as coefficient × weight).
  Lean 4 core only, no axioms.
-/
import ym.PairN
import ym.HeatR

namespace PairNW

open YMChain LinkIntegral SU2Char PairN HeatR

variable {R : Type} (K : DetChain.CRing R)

/-! ## sums over pts -/

theorem sum_pts_ext (f g : Nat × Nat → R) : ∀ k, (∀ t r, t + 1 + r = k → f (t, r) = g (t, r)) →
    sumK K f (pts k) = sumK K g (pts k)
  | 0, _ => rfl
  | k + 1, h => by
    have ih := sum_pts_ext (fun p => f (p.1, p.2 + 1)) (fun p => g (p.1, p.2 + 1)) k
      (fun t r hr => h t (r + 1) (by subst hr; rfl))
    show K.add (f (k, 0)) (sumK K f ((pts k).map (fun p => (p.1, p.2 + 1))))
      = K.add (g (k, 0)) (sumK K g ((pts k).map (fun p => (p.1, p.2 + 1))))
    rw [sumK_map K f, sumK_map K g, h k 0 rfl]
    exact congrArg (K.add (g (k, 0))) ih

theorem sum_pts_succ (h : Nat → R) : ∀ k,
    sumK K (fun p => h p.1) (pts (k + 1)) = K.add (h 0) (sumK K (fun p => h (p.1 + 1)) (pts k))
  | 0 => rfl
  | k + 1 => by
    have a1 : sumK K (fun p => h p.1) ((pts (k + 1)).map (fun p => (p.1, p.2 + 1)))
        = sumK K (fun p => h p.1) (pts (k + 1)) := sumK_map K _ _ _
    have a2 : sumK K (fun p => h (p.1 + 1)) ((pts k).map (fun p => (p.1, p.2 + 1)))
        = sumK K (fun p => h (p.1 + 1)) (pts k) := sumK_map K _ _ _
    show K.add (h (k + 1)) (sumK K (fun p => h p.1) ((pts (k + 1)).map (fun p => (p.1, p.2 + 1))))
      = K.add (h 0) (K.add (h (k + 1)) (sumK K (fun p => h (p.1 + 1)) ((pts k).map (fun p => (p.1, p.2 + 1)))))
    rw [a1, a2, sum_pts_succ h k]
    generalize h 0 = u; generalize h (k + 1) = v; generalize sumK K (fun p => h (p.1 + 1)) (pts k) = w; lib_ring

/-! ## weights -/

theorem wgt_eq (x : R) (M d X : Nat) (hX : M * M = d * d + X) :
    wgt K x M d = K.mul (cN K X) (pwR K x (M * M + d * d)) := by
  unfold HeatR.wgt
  rw [hX, SU2Char.cN_add K]
  generalize cN K (d * d) = a; generalize cN K X = b; generalize pwR K x (d * d + X + d * d) = p; lib_ring

theorem wgt2_eq (x : R) (M d X Y : Nat) (hX : M * M = d * d + X) (hY : Y = 2 * X) :
    K.mul (cN K 2) (wgt K x M d) = K.mul (cN K Y) (pwR K x (M * M + d * d)) := by
  rw [wgt_eq K x M d X hX, hY, SU2CharExp.cN_mul K 2 X]
  generalize cN K 2 = a; generalize cN K X = b; generalize pwR K x (M * M + d * d) = p; lib_ring

theorem tm3_gen (x : R) (A B e d a b X Y f g h : Nat) (P N : R) (hA : A = a * X) (hB : B = b * Y)
    (hP : P = K.mul (cN K X) (pwR K x g)) (hN : N = K.mul (cN K Y) (pwR K x h)) (he : e = f + g)
    (hd : e + (d + 3) = h) :
    tm3 K A B e d x = K.add (K.mul (cN K a) (K.mul (pwR K x f) P)) (K.neg (K.mul (cN K b) N)) := by
  unfold tm3
  rw [hd, hP, hN, hA, hB, he, SU2CharExp.cN_mul K a X, SU2CharExp.cN_mul K b Y, GKS.pwR_add K x f g]
  generalize cN K a = a'; generalize cN K X = X'; generalize cN K b = b'; generalize cN K Y = Y'
  generalize pwR K x f = u; generalize pwR K x g = v; generalize pwR K x h = w; lib_ring

theorem tm15_gen (x : R) (A B1 B2 e d a b X Y1 Y2 f g h1 h2 : Nat) (P N1 N2 : R) (hA : A = a * X)
    (hB1 : B1 = b * Y1) (hB2 : B2 = b * Y2) (hP : P = K.mul (cN K X) (pwR K x g))
    (hN1 : N1 = K.mul (cN K Y1) (pwR K x h1)) (hN2 : N2 = K.mul (cN K Y2) (pwR K x h2)) (he : e = f + g)
    (hd1 : e + (d + 1) = h1) (hd5 : e + (d + 5) = h2) :
    tm15 K A B1 B2 e d x = K.add (K.mul (cN K a) (K.mul (pwR K x f) P)) (K.neg (K.mul (cN K b) (K.add N1 N2))) := by
  unfold tm15
  rw [hd1, hd5, hP, hN1, hN2, hA, hB1, hB2, he, SU2CharExp.cN_mul K a X, SU2CharExp.cN_mul K b Y1,
    SU2CharExp.cN_mul K b Y2, GKS.pwR_add K x f g]
  generalize cN K a = a'; generalize cN K X = X'; generalize cN K b = b'; generalize cN K Y1 = Y1'
  generalize cN K Y2 = Y2'; generalize pwR K x f = u; generalize pwR K x g = v; generalize pwR K x h1 = w1
  generalize pwR K x h2 = w2; lib_ring

/-! ## windows -/

def winE (k M : Nat) (x : R) : R :=
  K.add (wgt K x M 0) (sumK K (fun p => K.mul (cN K 2) (wgt K x M (2 * (p.1 + 1)))) (pts k))

def winO (k M : Nat) (x : R) : R :=
  K.add (K.mul (cN K 2) (wgt K x M 1)) (sumK K (fun p => K.mul (cN K 2) (wgt K x M (2 * (p.1 + 1) + 1))) (pts k))

/-! ## matched terms as coefficient × weight -/

theorem headE_id (x : R) (k m : Nat) :
    headE K k m x = K.add (K.mul (cN K (2 * k + 2)) (K.mul (pwR K x (4 * k + 3)) (wgt K x (2 * (k + m + 1)) 0)))
      (K.neg (K.mul (cN K (2 * k + 1)) (K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 1) 1)))) := by
  unfold headE
  generalize hc : k + m + 1 = c
  have hcm : c = k + m + 1 := hc.symm
  exact tm3_gen K x _ _ _ _ (2 * k + 2) (2 * k + 1) (4 * c * c) (8 * c * (c + 1)) (4 * k + 3)
    (2 * c * (2 * c) + 0 * 0) ((2 * c + 1) * (2 * c + 1) + 1 * 1) _ _ rfl rfl
    (wgt_eq K x _ _ _ (by lib_nat))
    (wgt2_eq K x _ _ (4 * c * (c + 1)) _ (by lib_nat) (by lib_nat)) (by lib_nat)
    (by rw [hcm]; lib_nat)

theorem funE_id (x : R) (m t r : Nat) :
    funE K m x (t, r) = K.add (K.mul (cN K (2 * (t + 1 + r) + 2))
        (K.mul (pwR K x (4 * (t + 1 + r) + 3)) (K.mul (cN K 2) (wgt K x (2 * (t + 1 + r + m + 1)) (2 * (t + 1))))))
      (K.neg (K.mul (cN K (2 * (t + 1 + r) + 1))
        (K.mul (cN K 2) (wgt K x (2 * (t + 1 + r + m + 1) + 1) (2 * (t + 1) + 1))))) := by
  unfold funE
  show tm3 K (8 * (2 * (t + 1 + r) + 2) * (r + 1 + m) * (2 * (t + 1) + r + m + 1))
    (8 * (2 * (t + 1 + r) + 1) * (r + 1 + m) * (2 * (t + 1) + r + m + 1 + 1))
    (4 * (t + 1 + r + m + 1) * (t + 1 + r + m + 1) + 4 * (t + 1) * (t + 1) + 4 * (t + 1 + r) + 3)
    (4 * m + 4 * (t + 1)) x = _
  exact tm3_gen K x _ _ _ _ (2 * (t + 1 + r) + 2) (2 * (t + 1 + r) + 1)
    (8 * (r + 1 + m) * (2 * (t + 1) + r + m + 1)) (8 * (r + 1 + m) * (2 * (t + 1) + r + m + 1 + 1))
    (4 * (t + 1 + r) + 3)
    (2 * (t + 1 + r + m + 1) * (2 * (t + 1 + r + m + 1)) + 2 * (t + 1) * (2 * (t + 1)))
    ((2 * (t + 1 + r + m + 1) + 1) * (2 * (t + 1 + r + m + 1) + 1) + (2 * (t + 1) + 1) * (2 * (t + 1) + 1)) _ _
    (by generalize 2 * (t + 1 + r) + 2 = u; generalize r + 1 + m = s; generalize 2 * (t + 1) + r + m + 1 = y; lib_nat)
    (by generalize 2 * (t + 1 + r) + 1 = u; generalize r + 1 + m = s; generalize 2 * (t + 1) + r + m + 1 + 1 = y
        lib_nat)
    (wgt2_eq K x _ _ (4 * (r + 1 + m) * (2 * (t + 1) + r + m + 1)) _ (by lib_nat) (by lib_nat))
    (wgt2_eq K x _ _ (4 * (r + 1 + m) * (2 * (t + 1) + r + m + 1 + 1)) _ (by lib_nat) (by lib_nat))
    (by lib_nat) (by lib_nat)

theorem headO_id (x : R) (k m : Nat) :
    headO K k m x = K.add (K.mul (cN K (2 * k + 3))
        (K.mul (pwR K x (4 * k + 5)) (K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 1) 1))))
      (K.neg (K.mul (cN K (2 * k + 2))
        (K.add (wgt K x (2 * (k + m + 1) + 2) 0) (K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 2) (2 * (0 + 1))))))) := by
  unfold headO
  generalize hc : k + m + 1 = c
  have hcm : c = k + m + 1 := hc.symm
  exact tm15_gen K x _ _ _ _ _ (2 * k + 3) (2 * k + 2) (8 * c * (c + 1)) (4 * (c + 1) * (c + 1)) (8 * c * (c + 2))
    (4 * k + 5) ((2 * c + 1) * (2 * c + 1) + 1 * 1) ((2 * c + 2) * (2 * c + 2) + 0 * 0)
    ((2 * c + 2) * (2 * c + 2) + 2 * (0 + 1) * (2 * (0 + 1))) _ _ _ rfl rfl rfl
    (wgt2_eq K x _ _ (4 * c * (c + 1)) _ (by lib_nat) (by lib_nat))
    (wgt_eq K x _ _ _ (by lib_nat))
    (wgt2_eq K x _ _ (4 * c * (c + 2)) _ (by lib_nat) (by lib_nat)) (by lib_nat)
    (by rw [hcm]; lib_nat) (by rw [hcm]; lib_nat)

theorem funO_id (x : R) (m t r : Nat) :
    funO K m x (t, r) = K.add (K.mul (cN K (2 * (t + 1 + r) + 3))
        (K.mul (pwR K x (4 * (t + 1 + r) + 5)) (K.mul (cN K 2) (wgt K x (2 * (t + 1 + r + m + 1) + 1) (2 * (t + 1) + 1)))))
      (K.neg (K.mul (cN K (2 * (t + 1 + r) + 2))
        (K.mul (cN K 2) (wgt K x (2 * (t + 1 + r + m + 1) + 2) (2 * (t + 1 + 1)))))) := by
  unfold funO
  show tm3 K (8 * (2 * (t + 1 + r) + 3) * (r + 1 + m) * (2 * (t + 1) + r + m + 1 + 1))
    (8 * (2 * (t + 1 + r) + 2) * (r + 1 + m) * (2 * (t + 1) + r + m + 1 + 1 + 1))
    (4 * (t + 1 + r + m + 1) * (t + 1 + r + m + 1) + 4 * (t + 1 + r + m + 1) + 2
      + 4 * (t + 1) * (t + 1) + 4 * (t + 1) + 4 * (t + 1 + r) + 5)
    (4 * m + 4 * (t + 1) + 2) x = _
  exact tm3_gen K x _ _ _ _ (2 * (t + 1 + r) + 3) (2 * (t + 1 + r) + 2)
    (8 * (r + 1 + m) * (2 * (t + 1) + r + m + 1 + 1)) (8 * (r + 1 + m) * (2 * (t + 1) + r + m + 1 + 1 + 1))
    (4 * (t + 1 + r) + 5)
    ((2 * (t + 1 + r + m + 1) + 1) * (2 * (t + 1 + r + m + 1) + 1) + (2 * (t + 1) + 1) * (2 * (t + 1) + 1))
    ((2 * (t + 1 + r + m + 1) + 2) * (2 * (t + 1 + r + m + 1) + 2) + 2 * (t + 1 + 1) * (2 * (t + 1 + 1))) _ _
    (by generalize 2 * (t + 1 + r) + 3 = u; generalize r + 1 + m = s; generalize 2 * (t + 1) + r + m + 1 + 1 = y
        lib_nat)
    (by generalize 2 * (t + 1 + r) + 2 = u; generalize r + 1 + m = s
        generalize 2 * (t + 1) + r + m + 1 + 1 + 1 = y; lib_nat)
    (wgt2_eq K x _ _ (4 * (r + 1 + m) * (2 * (t + 1) + r + m + 1 + 1)) _ (by lib_nat) (by lib_nat))
    (wgt2_eq K x _ _ (4 * (r + 1 + m) * (2 * (t + 1) + r + m + 1 + 1 + 1)) _ (by lib_nat) (by lib_nat))
    (by lib_nat) (by lib_nat)

/-! ## the window identities -/

/-- Σ_p (a·(u·P p) − b·N p) = a·(u·Σ P) − b·Σ N -/
theorem sum_split (a u b : R) (P N : Nat × Nat → R) (l : List (Nat × Nat)) :
    sumK K (fun p => K.add (K.mul a (K.mul u (P p))) (K.neg (K.mul b (N p)))) l
      = K.add (K.mul a (K.mul u (sumK K P l))) (K.neg (K.mul b (sumK K N l))) := by
  have e1 : sumK K (fun p => K.add (K.mul a (K.mul u (P p))) (K.neg (K.mul b (N p)))) l
      = sumK K (fun p => K.add (K.mul (K.mul a u) (P p)) (K.mul (K.neg b) (N p))) l :=
    sumK_ext K _ _ (fun p => by
      generalize P p = y; generalize N p = z; lib_ring) l
  rw [e1, sumK_add K, ← mul_sumK K (K.mul a u) P l, ← mul_sumK K (K.neg b) N l]
  generalize sumK K P l = sp; generalize sumK K N l = sn; lib_ring

/-- **6f-A′-2b (even n = 2k)**: pairE k m x = (2k+2) x^{4k+3} winE k (2c) − (2k+1) winO k (2c+1) -/
theorem pairE_win (x : R) (k m : Nat) :
    pairE K k m x = K.add (K.mul (cN K (2 * k + 2)) (K.mul (pwR K x (4 * k + 3)) (winE K k (2 * (k + m + 1)) x)))
      (K.neg (K.mul (cN K (2 * k + 1)) (winO K k (2 * (k + m + 1) + 1) x))) := by
  unfold pairE winE winO
  have hs := sum_pts_ext K (funE K m x)
    (fun p => K.add (K.mul (cN K (2 * k + 2)) (K.mul (pwR K x (4 * k + 3))
        (K.mul (cN K 2) (wgt K x (2 * (k + m + 1)) (2 * (p.1 + 1))))))
      (K.neg (K.mul (cN K (2 * k + 1)) (K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 1) (2 * (p.1 + 1) + 1))))))
    k (fun t r hr => by subst hr; exact funE_id K x m t r)
  rw [hs, sum_split K, headE_id K x k m]
  generalize cN K (2 * k + 2) = a; generalize cN K (2 * k + 1) = b; generalize pwR K x (4 * k + 3) = u
  generalize wgt K x (2 * (k + m + 1)) 0 = w0; generalize K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 1) 1) = w1
  generalize sumK K (fun p => K.mul (cN K 2) (wgt K x (2 * (k + m + 1)) (2 * (p.1 + 1)))) (pts k) = s1
  generalize sumK K (fun p => K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 1) (2 * (p.1 + 1) + 1))) (pts k) = s2
  lib_ring

/-- **6f-A′-2b (odd n = 2k + 1)**: pairO k m x = (2k+3) x^{4k+5} winO k (2c+1) − (2k+2) winE (k+1) (2c+2) -/
theorem pairO_win (x : R) (k m : Nat) :
    pairO K k m x = K.add (K.mul (cN K (2 * k + 3)) (K.mul (pwR K x (4 * k + 5)) (winO K k (2 * (k + m + 1) + 1) x)))
      (K.neg (K.mul (cN K (2 * k + 2)) (winE K (k + 1) (2 * (k + m + 1) + 2) x))) := by
  unfold pairO winE winO
  have hs := sum_pts_ext K (funO K m x)
    (fun p => K.add (K.mul (cN K (2 * k + 3)) (K.mul (pwR K x (4 * k + 5))
        (K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 1) (2 * (p.1 + 1) + 1)))))
      (K.neg (K.mul (cN K (2 * k + 2)) (K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 2) (2 * (p.1 + 1 + 1)))))))
    k (fun t r hr => by subst hr; exact funO_id K x m t r)
  have hw := sum_pts_succ K (fun t => K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 2) (2 * (t + 1)))) k
  rw [hs, sum_split K, headO_id K x k m, hw]
  generalize cN K (2 * k + 3) = a; generalize cN K (2 * k + 2) = b; generalize pwR K x (4 * k + 5) = u
  generalize K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 1) 1) = w1
  generalize wgt K x (2 * (k + m + 1) + 2) 0 = w0
  generalize K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 2) (2 * (0 + 1))) = w2
  generalize sumK K (fun p => K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 1) (2 * (p.1 + 1) + 1))) (pts k) = s1
  generalize sumK K (fun p => K.mul (cN K 2) (wgt K x (2 * (k + m + 1) + 2) (2 * (p.1 + 1 + 1)))) (pts k) = s2
  lib_ring

end PairNW

#print axioms PairNW.sum_pts_ext
#print axioms PairNW.sum_pts_succ
#print axioms PairNW.wgt_eq
#print axioms PairNW.wgt2_eq
#print axioms PairNW.tm3_gen
#print axioms PairNW.tm15_gen
#print axioms PairNW.headE_id
#print axioms PairNW.funE_id
#print axioms PairNW.headO_id
#print axioms PairNW.funO_id
#print axioms PairNW.sum_split
#print axioms PairNW.pairE_win
#print axioms PairNW.pairO_win
