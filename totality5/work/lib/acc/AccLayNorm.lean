/-
  lib/acc/AccLayNorm.lean — T46 shared library (P vs NP cell 5' round 1716, second part of LibAccGateNorm.gate_norm).
  One layer of the fan-in-zero normalization. A gate t of the layer (R, w, h) is kept when it has a nonzero weight or
  t = 0 (pc); the kept gates are renumbered by LibAccNcEnum (nA), and the next layer (R2, w2, h2) reads the kept gates
  only, with the constant contribution cB i of the dropped gates moved into its gate function (nB). The values of the
  next layer do not change (layer_norm), neither layer gains wires (wl_nA, wl_nB), the number of kept gates is at
  most the wires of the layer plus one and at least one (cK_le, cK_pos), and AccG gates stay AccG (accG_nB).
    rowW, pc, sel, cK, wE, cB, gs_split, ext_sum, row_zero, layer_norm, wl_nA, wl_nB, z0_le, cK_le, cK_pos, accG_nB
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNcEnum
import lib.acc.AccW5Sub

namespace LibAccLayNorm
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW5Par (nz)
open LibAccW5SplitG (layG AccG)
open LibAccNcEnum (lenN nth ncL sum_sel nth_lt nth_sel cnt_sel)
open LibAccBlkFun (gs_add gs_le gs_zero gs_zero_of)

/-- number of nonzero weights of gate t. -/
def rowW (R : Nat) (w : Nat → Nat → Nat) (t : Nat) : Nat := gsum (fun s => nz (w t s)) R

/-- kept gates: a nonzero weight, or gate 0. -/
def pc (R : Nat) (w : Nat → Nat → Nat) (t : Nat) : Bool := !Nat.beq (rowW R w t) 0 || Nat.beq t 0

def sel (R : Nat) (w : Nat → Nat → Nat) (K : Nat) : List Nat := ncL (pc R w) K

def cK (R : Nat) (w : Nat → Nat → Nat) (K : Nat) : Nat := lenN (sel R w K)

/-- next-layer weights extended by zero to K inputs. -/
def wE (R2 : Nat) (w2 : Nat → Nat → Nat) (i t : Nat) : Nat := cond (Nat.blt t R2) (w2 i t) 0

/-- the constant contribution of the dropped gates to gate i of the next layer. -/
def cB (R : Nat) (w h : Nat → Nat → Nat) (K R2 : Nat) (w2 : Nat → Nat → Nat) (i : Nat) : Nat :=
  gsum (fun t => cond (pc R w t) 0 (wE R2 w2 i t * h t 0)) K

theorem gs_split (f : Nat → Nat) (a : Nat) : ∀ d, gsum f (a + d) = gsum f a + gsum (fun j => f (a + j)) d
  | 0 => rfl
  | d + 1 => by
    show gsum f (a + d) + f (a + d) = gsum f a + (gsum (fun j => f (a + j)) d + f (a + d))
    rw [gs_split f a d, Nat.add_assoc]

theorem ext_sum (g : Nat → Nat) (R2 K : Nat) (hK : R2 ≤ K) :
    gsum (fun t => cond (Nat.blt t R2) (g t) 0) K = gsum g R2 := by
  match Nat.le.dest hK with
  | ⟨d, hd⟩ =>
    rw [← hd, gs_split, gsum_congr (fun t => cond (Nat.blt t R2) (g t) 0) g R2
      (fun t ht => by show cond (Nat.ble (t + 1) R2) (g t) 0 = g t; rw [Nat.ble_eq_true_of_le ht]; rfl),
      gs_zero_of (fun j => cond (Nat.blt (R2 + j) R2) (g (R2 + j)) 0) d (fun j _ => by
        cases e : Nat.blt (R2 + j) R2 with
        | false => rfl
        | true => exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right R2 j))
            (Nat.le_of_ble_eq_true e)) (Nat.lt_irrefl R2))]
    rfl

theorem row_zero (R : Nat) (w h : Nat → Nat → Nat) (v : Nat → Nat) (t : Nat) (hp : pc R w t = false) :
    layG R w h v t = h t 0 := by
  have hz : Nat.beq (rowW R w t) 0 = true := by
    revert hp
    show (!Nat.beq (rowW R w t) 0 || Nat.beq t 0) = false → _
    cases Nat.beq (rowW R w t) 0 <;> cases Nat.beq t 0 <;> intro e <;> first | rfl | exact Bool.noConfusion e
  have z := gs_zero _ R (Nat.eq_of_beq_eq_true hz)
  show h t (gsum (fun s => w t s * v s) R) = h t 0
  rw [gs_zero_of (fun s => w t s * v s) R (fun s hs => by
    have a := z s hs
    revert a
    show cond (Nat.beq (w t s) 0) 0 1 = 0 → w t s * v s = 0
    cases e : Nat.beq (w t s) 0 with
    | true => intro _; rw [Nat.eq_of_beq_eq_true e]; exact Nat.zero_mul _
    | false => intro a; exact Nat.noConfusion a)]

/-- **one-layer normalization keeps the next layer's values.** -/
theorem layer_norm (R : Nat) (w h : Nat → Nat → Nat) (K R2 : Nat) (w2 h2 : Nat → Nat → Nat) (hK : R2 ≤ K)
    (v : Nat → Nat) (i : Nat) :
    layG (cK R w K) (fun i j => wE R2 w2 i (nth (sel R w K) j)) (fun i s => h2 i (s + cB R w h K R2 w2 i))
      (layG R (fun j s => w (nth (sel R w K) j) s) (fun j s => h (nth (sel R w K) j) s) v) i =
    layG R2 w2 h2 (layG R w h v) i := by
  show h2 i (gsum (fun j => wE R2 w2 i (nth (sel R w K) j) * layG R w h v (nth (sel R w K) j)) (cK R w K)
      + cB R w h K R2 w2 i) = h2 i (gsum (fun t => w2 i t * layG R w h v t) R2)
  have e1 : gsum (fun t => w2 i t * layG R w h v t) R2 = gsum (fun t => wE R2 w2 i t * layG R w h v t) K := by
    rw [← ext_sum (fun t => w2 i t * layG R w h v t) R2 K hK]
    exact gsum_congr _ _ K (fun t _ => by
      show cond (Nat.blt t R2) (w2 i t * layG R w h v t) 0 = cond (Nat.blt t R2) (w2 i t) 0 * layG R w h v t
      cases Nat.blt t R2
      · exact (Nat.zero_mul _).symm
      · rfl)
  have e2 : gsum (fun t => wE R2 w2 i t * layG R w h v t) K =
      gsum (fun t => cond (pc R w t) (wE R2 w2 i t * layG R w h v t) 0) K + cB R w h K R2 w2 i := by
    rw [gsum_congr (fun t => wE R2 w2 i t * layG R w h v t)
      (fun t => cond (pc R w t) (wE R2 w2 i t * layG R w h v t) 0 + cond (pc R w t) 0 (wE R2 w2 i t * h t 0)) K
      (fun t _ => by
        cases e : pc R w t
        · show wE R2 w2 i t * layG R w h v t = 0 + wE R2 w2 i t * h t 0
          rw [row_zero R w h v t e, Nat.zero_add]
        · show wE R2 w2 i t * layG R w h v t = wE R2 w2 i t * layG R w h v t + 0
          rfl), gs_add]
    rfl
  rw [e1, e2, sum_sel (pc R w) (fun t => wE R2 w2 i t * layG R w h v t) K]
  rfl

theorem wl_nA (R : Nat) (w h : Nat → Nat → Nat) (K : Nat) :
    LibAccW5Par.wl (cK R w K) (R, fun j s => w (nth (sel R w K) j) s, fun j s => h (nth (sel R w K) j) s) ≤
    LibAccW5Par.wl K (R, w, h) := by
  show gsum (fun j => rowW R w (nth (ncL (pc R w) K) j)) (lenN (ncL (pc R w) K)) ≤ gsum (fun t => rowW R w t) K
  rw [← sum_sel (pc R w) (rowW R w) K]
  exact gs_le _ _ K (fun t _ => by cases pc R w t <;> first | exact Nat.zero_le _ | exact Nat.le_refl _)

theorem wl_nB (R : Nat) (w h : Nat → Nat → Nat) (K R2 : Nat) (w2 h2 : Nat → Nat → Nat) (K2 : Nat) (hK : R2 ≤ K) :
    LibAccW5Par.wl K2 (cK R w K, fun i j => wE R2 w2 i (nth (sel R w K) j), fun i s => h2 i (s + cB R w h K R2 w2 i)) ≤
    LibAccW5Par.wl K2 (R2, w2, h2) := by
  show gsum (fun i => gsum (fun j => nz (wE R2 w2 i (nth (ncL (pc R w) K) j))) (lenN (ncL (pc R w) K))) K2 ≤
    gsum (fun i => gsum (fun t => nz (w2 i t)) R2) K2
  exact gs_le _ _ K2 (fun i _ => by
    rw [← sum_sel (pc R w) (fun t => nz (wE R2 w2 i t)) K,
      ← ext_sum (fun t => nz (w2 i t)) R2 K hK]
    exact gs_le _ _ K (fun t _ => by
      show cond (pc R w t) (nz (cond (Nat.blt t R2) (w2 i t) 0)) 0 ≤ cond (Nat.blt t R2) (nz (w2 i t)) 0
      cases pc R w t <;> cases Nat.blt t R2 <;> first | exact Nat.zero_le _ | exact Nat.le_refl _))

theorem z0_le : ∀ K, gsum (fun t => cond (Nat.beq t 0) 1 0) K ≤ 1
  | 0 => Nat.zero_le 1
  | 0 + 1 => Nat.le_refl 1
  | K + 1 + 1 => by
    show gsum (fun t => cond (Nat.beq t 0) 1 0) (K + 1) + cond (Nat.beq (K + 1) 0) 1 0 ≤ 1
    exact z0_le (K + 1)

theorem cK_le (R : Nat) (w : Nat → Nat → Nat) (K : Nat) : cK R w K ≤ gsum (fun t => rowW R w t) K + 1 := by
  show lenN (ncL (pc R w) K) ≤ _
  rw [← cnt_sel (pc R w) K]
  have a := gs_le (fun t => cond (pc R w t) 1 0) (fun t => rowW R w t + cond (Nat.beq t 0) 1 0) K (fun t _ => by
    show cond (!Nat.beq (rowW R w t) 0 || Nat.beq t 0) 1 0 ≤ rowW R w t + cond (Nat.beq t 0) 1 0
    cases e : Nat.beq (rowW R w t) 0 <;> cases Nat.beq t 0
    · show 1 ≤ rowW R w t + 0
      cases e2 : rowW R w t with
      | zero => rw [e2] at e; exact Bool.noConfusion e
      | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
    · exact Nat.le_add_left _ _
    · exact Nat.zero_le _
    · exact Nat.le_add_left _ _)
  rw [gs_add] at a
  exact Nat.le_trans a (Nat.add_le_add_left (z0_le K) _)

theorem cK_pos1 (R : Nat) (w : Nat → Nat → Nat) : ∀ k, 0 < gsum (fun t => cond (pc R w t) 1 0) (k + 1)
  | 0 => by
    show 0 < 0 + cond (!Nat.beq (rowW R w 0) 0 || Nat.beq 0 0) 1 0
    cases Nat.beq (rowW R w 0) 0 <;> exact Nat.one_pos
  | k + 1 => Nat.lt_of_lt_of_le (cK_pos1 R w k) (Nat.le_add_right _ _)

theorem cK_pos (R : Nat) (w : Nat → Nat → Nat) (K : Nat) (hK : 0 < K) : 0 < cK R w K := by
  show 0 < lenN (ncL (pc R w) K)
  rw [← cnt_sel (pc R w) K]
  match K, hK with
  | k + 1, _ => exact cK_pos1 R w k

theorem accG_nB (M : Nat) (hM : 0 < M) (R : Nat) (w h : Nat → Nat → Nat) (K R2 : Nat) (w2 h2 : Nat → Nat → Nat)
    (i : Nat) (hh : AccG M (h2 i)) : AccG M (fun s => h2 i (s + cB R w h K R2 w2 i)) :=
  LibAccW5Sub.accG_shift M hM (h2 i) _ hh

end LibAccLayNorm

#print axioms LibAccLayNorm.gs_split
#print axioms LibAccLayNorm.ext_sum
#print axioms LibAccLayNorm.row_zero
#print axioms LibAccLayNorm.layer_norm
#print axioms LibAccLayNorm.wl_nA
#print axioms LibAccLayNorm.wl_nB
#print axioms LibAccLayNorm.z0_le
#print axioms LibAccLayNorm.cK_le
#print axioms LibAccLayNorm.cK_pos1
#print axioms LibAccLayNorm.cK_pos
#print axioms LibAccLayNorm.accG_nB
