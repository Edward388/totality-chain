/-
  ym/Corr — T45, G69b3: two-sided correlation sums as one-sided ones.
    sum_{j,k} [|j-k| = m+1] x_j x_k = 2 r_{m+1},   r_m(X) = sum_i x_i x_{i+m}  (by cons induction, TailSq.expand).
  Together with RhoC.cgc_step this writes every c_n through r and the convolution s.
  Lean 4 core only, no axioms.
-/
import ym.RhoC
import ym.TailSq

namespace Corr

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair

variable {R : Type} (K : DetChain.CRing R)

/-- one-sided correlation r_m(X) = sum_i x_i x_{i+m} -/
def rr (m : Nat) : List R → R
  | [] => K.zero
  | x0 :: Y => K.add (rr m Y) (K.mul x0 (co K (x0 :: Y) m))

/-- **two-sided = twice one-sided**: sum_{|j-k| = m+1} x_j x_k = 2 r_{m+1} -/
theorem dist_bil (m : Nat) : ∀ (X : List R),
    RhoC.bil K X (fun j k => dl (m + 1) (dist j k)) = K.add (rr K (m + 1) X) (rr K (m + 1) X)
  | [] => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | x0 :: Y => by
    have ih := dist_bil m Y
    have ex := TailSq.expand K x0 Y (fun j s => cN K (dl (m + 1) (dist j s)))
    have e1 : dot K 0 Y (fun s => cN K (dl (m + 1) (dist 0 (s + 1)))) = co K Y m := HeatPair.dot_dl K Y m
    have e2 : dot K 0 Y (fun j => K.add (K.mul x0 (cN K (dl (m + 1) (dist (j + 1) 0))))
        (dot K 0 Y (fun s => cN K (dl (m + 1) (dist (j + 1) (s + 1))))))
        = K.add (K.mul x0 (co K Y m)) (RhoC.bil K Y (fun j k => dl (m + 1) (dist j k))) := by
      rw [TailSq.dot_fadd K]
      have h1 : dot K 0 Y (fun j => K.mul x0 (cN K (dl (m + 1) (dist (j + 1) 0))))
          = K.mul x0 (dot K 0 Y (fun j => cN K (dl m j))) := dot_fsmul K (fun j => cN K (dl m j)) x0 0 Y
      rw [h1, HeatPair.dot_dl K Y m]
      rfl
    have e0 : cN K (dl (m + 1) (dist 0 0)) = K.zero := rfl
    show dot K 0 (x0 :: Y) (fun j => dot K 0 (x0 :: Y) (fun s => cN K (dl (m + 1) (dist j s)))) = _
    rw [ex, e0, e1, e2, ih]
    show _ = K.add (K.add (rr K (m + 1) Y) (K.mul x0 (co K Y m))) (K.add (rr K (m + 1) Y) (K.mul x0 (co K Y m)))
    lib_ring

/-- parity of j + k equals parity of |j - k| -/
theorem ev_dist : ∀ (j k : Nat), CgSplit.ev (j + k) = CgSplit.ev (dist j k)
  | 0, k => by rw [Nat.zero_add]; rfl
  | j + 1, 0 => rfl
  | j + 1, k + 1 => by
    rw [show j + 1 + (k + 1) = j + k + 2 by lib_nat]
    exact ev_dist j k

/-- cg(j,k,0) = [j = k] -/
theorem cg0 (j k : Nat) : cg j k 0 = dl 0 (dist j k) := by
  have s := cg_split j k 0
  have p := lp_split 0 (dist j k)
  have e : lp 0 (j + k) = lp 0 (dist j k) := ev_dist j k
  rw [e, p] at s
  exact L1Full.cancel_add_r _ _ _ s

/-- odd parity: lp 1 t = [t odd] -/
theorem ev_pair : ∀ t, CgSplit.ev t + CgSplit.ev (t + 1) = 1
  | 0 => rfl
  | t + 1 => by
    show CgSplit.ev (t + 1) + CgSplit.ev t = 1
    rw [Nat.add_comm]
    exact ev_pair t

theorem lp1_ev : ∀ t, lp 1 t + CgSplit.ev t = 1
  | 0 => rfl
  | t + 1 => by
    show CgSplit.ev t + CgSplit.ev (t + 1) = 1
    exact ev_pair t

/-- cg(j,k,1) = [|j - k| = 1] -/
theorem cg1 (j k : Nat) : cg j k 1 = dl 1 (dist j k) := by
  have s := cg_split j k 1
  have p := lp_split 1 (dist j k)
  have a := lp1_ev (j + k)
  have b := lp1_ev (dist j k)
  rw [ev_dist j k] at a
  have e : lp 1 (j + k) = lp 1 (dist j k) := L1Full.cancel_add_r _ _ _ (a.trans b.symm)
  rw [e, p] at s
  exact L1Full.cancel_add_r _ _ _ s

/-- sum_{j = k} x_j x_k = r_0 -/
theorem dist0_bil : ∀ (X : List R), RhoC.bil K X (fun j k => dl 0 (dist j k)) = rr K 0 X
  | [] => rfl
  | x0 :: Y => by
    have ih := dist0_bil Y
    have ex := TailSq.expand K x0 Y (fun j s => cN K (dl 0 (dist j s)))
    have z1 : dot K 0 Y (fun s => cN K (dl 0 (dist 0 (s + 1)))) = K.zero := dot_fzero K 0 Y
    have z2 : dot K 0 Y (fun j => K.add (K.mul x0 (cN K (dl 0 (dist (j + 1) 0))))
        (dot K 0 Y (fun s => cN K (dl 0 (dist (j + 1) (s + 1))))))
        = K.add (K.mul x0 K.zero) (RhoC.bil K Y (fun j k => dl 0 (dist j k))) := by
      rw [TailSq.dot_fadd K]
      have h1 : dot K 0 Y (fun j => K.mul x0 (cN K (dl 0 (dist (j + 1) 0))))
          = K.mul x0 (dot K 0 Y (fun _ => K.zero)) := dot_fsmul K (fun _ => K.zero) x0 0 Y
      rw [h1, dot_fzero K 0 Y]
      rfl
    show dot K 0 (x0 :: Y) (fun j => dot K 0 (x0 :: Y) (fun s => cN K (dl 0 (dist j s)))) = _
    rw [ex, z1, z2, ih]
    show _ = K.add (rr K 0 Y) (K.mul x0 x0)
    have c1 : cN K (dl 0 (dist 0 0)) = K.add K.one K.zero := rfl
    rw [c1]
    lib_ring

/-- convolution step: s_{n+2}(x0 :: Y) = 2 x0 x_{n+2} + s_n(Y) -/
theorem conv_step (n : Nat) (x0 : R) (Y : List R) :
    RhoC.bil K (x0 :: Y) (fun j k => dl (n + 2) (j + k))
      = K.add (K.add (K.mul x0 (co K Y (n + 1))) (K.mul x0 (co K Y (n + 1)))) (RhoC.bil K Y (fun j k => dl n (j + k))) := by
  have ex := TailSq.expand K x0 Y (fun j s => cN K (dl (n + 2) (j + s)))
  have e1 : dot K 0 Y (fun s => cN K (dl (n + 2) (0 + (s + 1)))) = co K Y (n + 1) := by
    rw [← HeatPair.dot_dl K Y (n + 1)]
    apply dot_ext K
    intro s
    rw [Nat.zero_add]
    rfl
  have e2 : dot K 0 Y (fun j => K.add (K.mul x0 (cN K (dl (n + 2) (j + 1 + 0))))
      (dot K 0 Y (fun s => cN K (dl (n + 2) (j + 1 + (s + 1))))))
      = K.add (K.mul x0 (co K Y (n + 1))) (RhoC.bil K Y (fun j k => dl n (j + k))) := by
    rw [TailSq.dot_fadd K]
    have h1 : dot K 0 Y (fun j => K.mul x0 (cN K (dl (n + 2) (j + 1 + 0))))
        = K.mul x0 (dot K 0 Y (fun j => cN K (dl (n + 1) j))) := dot_fsmul K (fun j => cN K (dl (n + 1) j)) x0 0 Y
    rw [h1, HeatPair.dot_dl K Y (n + 1)]
    apply congrArg (K.add _)
    apply dot_ext K
    intro j
    apply dot_ext K
    intro s
    rw [show j + 1 + (s + 1) = j + s + 2 by lib_nat]
    rfl
  have e0 : cN K (dl (n + 2) (0 + 0)) = K.zero := rfl
  show dot K 0 (x0 :: Y) (fun j => dot K 0 (x0 :: Y) (fun s => cN K (dl (n + 2) (j + s)))) = _
  rw [ex, e0, e1, e2]
  lib_ring

end Corr

#print axioms Corr.dist_bil
#print axioms Corr.dist0_bil
#print axioms Corr.ev_dist
#print axioms Corr.cg0
#print axioms Corr.ev_pair
#print axioms Corr.lp1_ev
#print axioms Corr.cg1
#print axioms Corr.conv_step
