/-
  ym/VTzAlt — T45, W-pos, pair route for large L, x ≥ 1/100, the abstract part: with q = Z^(2a+1), z = Z², T = 2a + 1,
      f_k = q^k·z^(k(k−1)/2)    (fr),      J_k = k·T + k(k−1)    (Jj),      t_k = f_k·((1 − q)·J_k + q·T)    (tt)
  alt_bd    0 ≤ Alt_n(g) ≤ g 0 for a nonnegative nonincreasing g
  ge2, ge4, ge8   the first 2, 4, 8 terms are a lower bound
  tt_dec    t_{k+1} ≤ t_k for k ≥ 1:  E_k − q·E_{k+1} = (1 − q)·((1 − q)J_k − 2qk)
  P_nn      0 ≤ 2·Alt_{n+4}(f) − 1
  D_nn      0 ≤ t₀ − 2·Alt_{n+9}(t)
  w_nn      0 ≤ 2·Alt_{n+9}(w) − w₀  for  w_k = f_k·(N − (1 − U)J_k),  U = qY,  N = (1 − U)σ(T − 1 + σ) − U(T + 2σ)
  for 0 ≤ q ≤ 27/50, 0 ≤ z ≤ 1, T = 63 + s and either q ≤ 1/5 or (q ≥ 1/5 and z ≥ 15/16) (boxes VTzBox).
  Lean 4 core only, no axioms.
-/
import ym.VTzBox
import ym.VTauPair
import ym.R2aLin
import ym.VRemI
import ym.PolyMono
import ym.HeatGoodL
import ym.VThetaLo
import ym.RingZ

namespace VTzAlt

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **an alternating sum of a nonnegative nonincreasing sequence lies in [0, g 0]** -/
theorem alt_bd : ∀ (n : Nat) (g : Nat → R), (∀ k, O.le (g (k + 1)) (g k)) → (∀ k, O.le K.zero (g k)) →
    O.le K.zero (BooleAlt.alt K g n) ∧ O.le (BooleAlt.alt K g n) (g 0)
  | 0, _, _, h0 => ⟨O.le_refl _, h0 0⟩
  | n + 1, g, hd, h0 => by
    have ih := alt_bd n (fun k => g (k + 1)) (fun k => hd (k + 1)) (fun k => h0 (k + 1))
    rw [VTauPair.alt_shift K g n]
    refine ⟨VHPart.le_sub K O _ _ (O.le_trans _ _ _ ih.2 (hd 0)), ?_⟩
    apply VThetaLo.le_of_sub_nn K O
    refine O.le_trans _ _ _ ih.1 (R2aAbs.leq K O _ _ ?_)
    generalize BooleAlt.alt K (fun k => g (k + 1)) n = a
    generalize g 0 = b
    lib_ring

theorem alt2 (g : Nat → R) (n : Nat) :
    BooleAlt.alt K g (n + 2) = K.add (K.add (g 0) (K.neg (g 1))) (BooleAlt.alt K (fun k => g (k + 2)) n) := by
  have e1 := VTauPair.alt_shift K g (n + 1)
  have e2 := VTauPair.alt_shift K (fun k => g (k + 1)) n
  have e3 : BooleAlt.alt K (fun k => (fun k => g (k + 1)) (k + 1)) n = BooleAlt.alt K (fun k => g (k + 2)) n := rfl
  rw [e2, e3] at e1
  refine Eq.trans e1 ?_
  show K.add (g 0) (K.neg (K.add (g 1) (K.neg (BooleAlt.alt K (fun k => g (k + 2)) n)))) = _
  generalize BooleAlt.alt K (fun k => g (k + 2)) n = a
  generalize g 0 = b
  generalize g 1 = c
  lib_ring

theorem ge2 (g : Nat → R) (hd : ∀ k, O.le (g (k + 1)) (g k)) (h0 : ∀ k, O.le K.zero (g k)) (n : Nat) :
    O.le (K.add (g 0) (K.neg (g 1))) (BooleAlt.alt K g (n + 2)) := by
  rw [alt2]
  have t := O.add_le_add _ _ _ _ (O.le_refl (K.add (g 0) (K.neg (g 1))))
    (alt_bd K O n (fun k => g (k + 2)) (fun k => hd (k + 2)) (fun k => h0 (k + 2))).1
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) t
  generalize K.add (g 0) (K.neg (g 1)) = a
  lib_ring

theorem ge4 (g : Nat → R) (hd : ∀ k, O.le (g (k + 1)) (g k)) (h0 : ∀ k, O.le K.zero (g k)) (n : Nat) :
    O.le (K.add (K.add (g 0) (K.neg (g 1))) (K.add (g 2) (K.neg (g 3)))) (BooleAlt.alt K g (n + 4)) := by
  have e := alt2 K g (n + 2)
  have t := ge2 K O (fun k => g (k + 2)) (fun k => hd (k + 2)) (fun k => h0 (k + 2)) n
  show O.le _ (BooleAlt.alt K g (n + 2 + 2))
  rw [e]
  exact O.add_le_add _ _ _ _ (O.le_refl _) t

theorem ge8 (g : Nat → R) (hd : ∀ k, O.le (g (k + 1)) (g k)) (h0 : ∀ k, O.le K.zero (g k)) (n : Nat) :
    O.le (K.add (K.add (g 0) (K.neg (g 1))) (K.add (K.add (g 2) (K.neg (g 3)))
      (K.add (K.add (g 4) (K.neg (g 5))) (K.add (g 6) (K.neg (g 7)))))) (BooleAlt.alt K g (n + 8)) := by
  have e1 := alt2 K g (n + 6)
  have e2 := alt2 K (fun k => g (k + 2)) (n + 4)
  have t := ge4 K O (fun k => g (k + 4)) (fun k => hd (k + 4)) (fun k => h0 (k + 4)) n
  show O.le _ (BooleAlt.alt K g (n + 6 + 2))
  rw [e1]
  refine O.add_le_add _ _ _ _ (O.le_refl _) ?_
  show O.le _ (BooleAlt.alt K (fun k => g (k + 2)) (n + 4 + 2))
  rw [e2]
  exact O.add_le_add _ _ _ _ (O.le_refl _) t

/-- f_k = q^k·z^(k(k−1)/2) -/
def fr (q z : R) : Nat → R
  | 0 => K.one
  | k + 1 => K.mul (fr q z k) (K.mul q (pwR K z k))

/-- J_k = k·T + k(k − 1) -/
def Jj (T : R) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (Jj T k) (K.add T (K.add (cN K k) (cN K k)))

/-- E_k = (1 − q)·J_k + q·T -/
def Ek (q T : R) (k : Nat) : R := K.add (K.mul (K.add K.one (K.neg q)) (Jj K T k)) (K.mul q T)

def tt (q z T : R) (k : Nat) : R := K.mul (fr K q z k) (Ek K q T k)

/-- the region for q and z -/
structure Rg (q z : R) : Prop where
  q0 : O.le K.zero q
  hq : O.le (K.mul (cN K 50) q) (cN K 27)
  z0 : O.le K.zero z
  z1 : O.le z K.one
  hc : O.le (K.mul (cN K 5) q) K.one ∨ (O.le K.one (K.mul (cN K 5) q) ∧ O.le (cN K 15) (K.mul (cN K 16) z))

section ord
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

theorem d27 (q z : R) (H : Rg K O q z) : O.le K.zero (K.add (cN K 27) (K.neg (K.mul (cN K 50) q))) := VHPart.le_sub K O _ _ H.hq

include h1 h10 in
theorem w_pos (q z : R) (H : Rg K O q z) : Pos K O (K.add K.one (K.neg q)) := by
  have p50 := B2Box.pos_succ K O h1 h10 49
  have s := HeatGoodL.add_nn K O _ _ (B2Box.cN_nn K O h1 23) (d27 K O q z H)
  have e : K.mul (cN K (49 + 1)) (K.add K.one (K.neg q)) = K.add (cN K 23) (K.add (cN K 27) (K.neg (K.mul (cN K 50) q))) := by
    unfold SU2Char.cN
    ring_z
  rw [← e] at s
  refine ⟨B2Box.nn_cancel K O _ _ p50 s, fun z0 => ?_⟩
  rw [z0] at e
  have t := O.add_le_add _ _ _ _ (O.le_refl (cN K 23)) (d27 K O q z H)
  rw [← e] at t
  have e1 : K.add (cN K 23) K.zero = cN K 23 := by generalize cN K 23 = c; lib_ring
  have e2 : K.mul (cN K (49 + 1)) K.zero = K.zero := by generalize cN K (49 + 1) = c; lib_ring
  rw [e1, e2] at t
  exact (B2Box.pos_succ K O h1 h10 22).2 (O.le_antisymm _ _ t (B2Box.cN_nn K O h1 23))

include h1 h10 in
theorem d35 (q z : R) (H : Rg K O q z) : O.le K.zero (K.add (cN K 3) (K.neg (K.mul (cN K 5) q))) := by
  apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 9)
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (B2Box.cN_nn K O h1 3) (d27 K O q z H)) (R2aAbs.leq K O _ _ ?_)
  unfold SU2Char.cN
  ring_z

include h1 in
theorem fr_nn (q z : R) (H : Rg K O q z) : ∀ k, O.le K.zero (fr K q z k)
  | 0 => h1
  | k + 1 => O.mul_nonneg _ _ (fr_nn q z H k) (O.mul_nonneg _ _ H.q0 (AreaLower.pw_nn K O z H.z0 h1 k))

include h1 h10 in
theorem fr_dec (q z : R) (H : Rg K O q z) (k : Nat) : O.le (fr K q z (k + 1)) (fr K q z k) := by
  have p := VHPart.le_sub K O _ _ (HeatClass.pw_le_one K O z H.z0 H.z1 k)
  have s := O.mul_nonneg _ _ (fr_nn K O h1 q z H k) (HeatGoodL.add_nn K O _ _ (w_pos K O h1 h10 q z H).1 (O.mul_nonneg _ _ H.q0 p))
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_)
  show _ = K.add (fr K q z k) (K.neg (K.mul (fr K q z k) (K.mul q (pwR K z k))))
  generalize fr K q z k = f
  generalize pwR K z k = p
  lib_ring

include h1 in
theorem J_ge (s : R) (hs : O.le K.zero s) : ∀ k,
    O.le K.zero (K.add (Jj K (K.add (cN K 63) s) k) (K.neg (K.mul (cN K 3) (cN K k))))
  | 0 => R2aAbs.leq K O _ _ (by show K.zero = K.add K.zero (K.neg (K.mul (cN K 3) K.zero)); generalize cN K 3 = c; lib_ring)
  | k + 1 => by
    have ih := J_ge s hs k
    have c := B2Box.cN_nn K O h1 k
    have t := HeatGoodL.add_nn K O _ _ ih (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (B2Box.cN_nn K O h1 60) hs)
      (HeatGoodL.add_nn K O _ _ c c))
    refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.add (Jj K (K.add (cN K 63) s) k) (K.add (K.add (cN K 63) s) (K.add (cN K k) (cN K k))))
      (K.neg (K.mul (cN K 3) (K.add K.one (cN K k))))
    generalize Jj K (K.add (cN K 63) s) k = j
    generalize cN K k = c
    unfold SU2Char.cN
    ring_z

include h1 in
theorem T_nn (s : R) (hs : O.le K.zero s) : O.le K.zero (K.add (cN K 63) s) := HeatGoodL.add_nn K O _ _ (B2Box.cN_nn K O h1 63) hs

include h1 in
theorem J_nn (s : R) (hs : O.le K.zero s) (k : Nat) : O.le K.zero (Jj K (K.add (cN K 63) s) k) := by
  have t := HeatGoodL.add_nn K O _ _ (J_ge K O h1 s hs k) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 3) (B2Box.cN_nn K O h1 k))
  refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
  generalize K.mul (cN K 3) (cN K k) = c
  generalize Jj K (K.add (cN K 63) s) k = j
  lib_ring

include h1 h10 in
theorem Ek_nn (q z s : R) (H : Rg K O q z) (hs : O.le K.zero s) (k : Nat) : O.le K.zero (Ek K q (K.add (cN K 63) s) k) :=
  HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (w_pos K O h1 h10 q z H).1 (J_nn K O h1 s hs k)) (O.mul_nonneg _ _ H.q0 (T_nn K O h1 s hs))

include h1 h10 in
theorem tt_nn (q z s : R) (H : Rg K O q z) (hs : O.le K.zero s) (k : Nat) : O.le K.zero (tt K q z (K.add (cN K 63) s) k) :=
  O.mul_nonneg _ _ (fr_nn K O h1 q z H k) (Ek_nn K O h1 h10 q z s H hs k)

include h1 h10 in
/-- **t_{k+2} ≤ t_{k+1}** -/
theorem tt_dec (q z s : R) (H : Rg K O q z) (hs : O.le K.zero s) (k : Nat) :
    O.le (tt K q z (K.add (cN K 63) s) (k + 1 + 1)) (tt K q z (K.add (cN K 63) s) (k + 1)) := by
  have f0 := fr_nn K O h1 q z H (k + 1)
  have w0 := (w_pos K O h1 h10 q z H).1
  have c0 := B2Box.cN_nn K O h1 (k + 1)
  have p := VHPart.le_sub K O _ _ (HeatClass.pw_le_one K O z H.z0 H.z1 (k + 1))
  have a := O.mul_nonneg _ _ f0 (O.mul_nonneg _ _ w0 (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ w0 (J_ge K O h1 s hs (k + 1))) (O.mul_nonneg _ _ c0 (d35 K O h1 h10 q z H))))
  have b := O.mul_nonneg _ _ f0 (O.mul_nonneg _ _ (O.mul_nonneg _ _ H.q0 p) (Ek_nn K O h1 h10 q z s H hs (k + 1 + 1)))
  apply VThetaLo.le_of_sub_nn K O
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ a b) (R2aAbs.leq K O _ _ ?_)
  have e1 : tt K q z (K.add (cN K 63) s) (k + 1 + 1)
      = K.mul (K.mul (fr K q z (k + 1)) (K.mul q (pwR K z (k + 1)))) (K.add (K.mul (K.add K.one (K.neg q))
          (K.add (Jj K (K.add (cN K 63) s) (k + 1)) (K.add (K.add (cN K 63) s) (K.add (cN K (k + 1)) (cN K (k + 1)))))) (K.mul q (K.add (cN K 63) s))) := rfl
  have e2 : Ek K q (K.add (cN K 63) s) (k + 1 + 1) = K.add (K.mul (K.add K.one (K.neg q))
          (K.add (Jj K (K.add (cN K 63) s) (k + 1)) (K.add (K.add (cN K 63) s) (K.add (cN K (k + 1)) (cN K (k + 1)))))) (K.mul q (K.add (cN K 63) s)) := rfl
  have e3 : tt K q z (K.add (cN K 63) s) (k + 1) = K.mul (fr K q z (k + 1)) (K.add (K.mul (K.add K.one (K.neg q))
          (Jj K (K.add (cN K 63) s) (k + 1))) (K.mul q (K.add (cN K 63) s))) := rfl
  rw [e1, e2, e3]
  generalize fr K q z (k + 1) = f
  generalize pwR K z (k + 1) = p
  generalize Jj K (K.add (cN K 63) s) (k + 1) = j
  generalize K.add (cN K 63) s = T
  generalize cN K (k + 1) = c
  unfold SU2Char.cN
  ring_z

/-- the box hypotheses in the form of VTzBox -/
theorem boxh (q z : R) (H : Rg K O q z) (hc : O.le K.one (K.mul (cN K 5) q) ∧ O.le (cN K 15) (K.mul (cN K 16) z)) (h1 : O.le K.zero K.one) :
    O.le (K.mul (cN K 10) K.one) (K.mul (cN K 50) q) ∧ O.le (K.mul (cN K 50) q) (K.mul (cN K (10 + (16 + 1))) K.one) ∧
    O.le (K.mul (cN K 15) K.one) (K.mul (cN K 16) z) ∧ O.le (K.mul (cN K 16) z) (K.mul (cN K (15 + (0 + 1))) K.one) := by
  have m : ∀ c : R, K.mul c K.one = c := by intro c; lib_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t := PolyMono.mul_le_left K O (cN K 10) _ _ (B2Box.cN_nn K O h1 10) hc.1
    refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
    unfold SU2Char.cN
    ring_z
  · rw [m]; exact H.hq
  · rw [m]; exact hc.2
  · exact PolyMono.mul_le_left K O (cN K 16) _ _ (B2Box.cN_nn K O h1 16) H.z1

include h1 h10 in
/-- **2·Alt(f) ≥ 1** -/
theorem P_nn (q z : R) (H : Rg K O q z) (n : Nat) :
    O.le K.zero (K.add (K.add (BooleAlt.alt K (fr K q z) (n + 4)) (BooleAlt.alt K (fr K q z) (n + 4))) (K.neg K.one)) := by
  have d := fr_dec K O h1 h10 q z H
  have f := fr_nn K O h1 q z H
  cases H.hc with
  | inl h =>
    have g := ge2 K O (fr K q z) d f (n + 2)
    have g2 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ g g) (O.le_refl (K.neg K.one))
    refine O.le_trans _ _ _ ?_ g2
    apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 4)
    have s := HeatGoodL.add_nn K O _ _ (B2Box.cN_nn K O h1 3) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (VHPart.le_sub K O _ _ h))
    refine O.le_trans _ _ _ s (R2aAbs.leq K O _ _ ?_)
    show _ = K.mul (cN K (4 + 1)) (K.add (K.add (K.add K.one (K.neg (K.mul K.one (K.mul q K.one)))) (K.add K.one (K.neg (K.mul K.one (K.mul q K.one))))) (K.neg K.one))
    unfold SU2Char.cN
    ring_z
  | inr h =>
    have g := ge4 K O (fr K q z) d f n
    have g2 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ g g) (O.le_refl (K.neg K.one))
    refine O.le_trans _ _ _ ?_ g2
    have B := boxh K O q z H h h1
    refine O.le_trans _ _ _ (VTzBox.Pf_nn K O h1 h10 q z B.1 B.2.1 B.2.2.1 B.2.2.2) (R2aAbs.leq K O _ _ ?_)
    show _ = K.add (K.add (K.add (K.add K.one (K.neg (K.mul K.one (K.mul q K.one)))) (K.add (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.neg (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z)))))) (K.add (K.add K.one (K.neg (K.mul K.one (K.mul q K.one)))) (K.add (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.neg (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))))))) (K.neg K.one)
    unfold VTzBox.Pf
    unfold SU2Char.cN
    ring_z

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- the eight-term head in closed form, T = 63 + s -/
theorem head8 (q z s T : R) (hT : T = K.add (cN K 63) s) :
    K.mul q (K.add (K.mul s (VTzBox.P1 K q z)) (VTzBox.R0 K q z))
      = K.add (K.neg (K.mul q T)) (K.add (K.add (K.add (K.mul (K.mul K.one (K.mul q K.one)) (K.add (K.mul (K.add K.one (K.neg q)) (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0))))) (K.mul q T))) (K.neg (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1))))) (K.mul q T))))) (K.add (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2))))) (K.mul q T))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.mul q (K.mul (K.mul (K.mul K.one z) z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2)))) (K.add T (K.add (cN K 3) (cN K 3))))) (K.mul q T))))) (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.mul q (K.mul (K.mul (K.mul K.one z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2)))) (K.add T (K.add (cN K 3) (cN K 3)))) (K.add T (K.add (cN K 4) (cN K 4))))) (K.mul q T))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.mul q (K.mul (K.mul (K.mul K.one z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2)))) (K.add T (K.add (cN K 3) (cN K 3)))) (K.add T (K.add (cN K 4) (cN K 4)))) (K.add T (K.add (cN K 5) (cN K 5))))) (K.mul q T))))) (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.mul q (K.mul (K.mul (K.mul K.one z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2)))) (K.add T (K.add (cN K 3) (cN K 3)))) (K.add T (K.add (cN K 4) (cN K 4)))) (K.add T (K.add (cN K 5) (cN K 5)))) (K.add T (K.add (cN K 6) (cN K 6))))) (K.mul q T))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.mul q (K.mul (K.mul (K.mul K.one z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z) z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2)))) (K.add T (K.add (cN K 3) (cN K 3)))) (K.add T (K.add (cN K 4) (cN K 4)))) (K.add T (K.add (cN K 5) (cN K 5)))) (K.add T (K.add (cN K 6) (cN K 6)))) (K.add T (K.add (cN K 7) (cN K 7))))) (K.mul q T))))))))
          (K.add (K.add (K.mul (K.mul K.one (K.mul q K.one)) (K.add (K.mul (K.add K.one (K.neg q)) (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0))))) (K.mul q T))) (K.neg (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1))))) (K.mul q T))))) (K.add (K.add (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2))))) (K.mul q T))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.mul q (K.mul (K.mul (K.mul K.one z) z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2)))) (K.add T (K.add (cN K 3) (cN K 3))))) (K.mul q T))))) (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.mul q (K.mul (K.mul (K.mul K.one z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2)))) (K.add T (K.add (cN K 3) (cN K 3)))) (K.add T (K.add (cN K 4) (cN K 4))))) (K.mul q T))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.mul q (K.mul (K.mul (K.mul K.one z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2)))) (K.add T (K.add (cN K 3) (cN K 3)))) (K.add T (K.add (cN K 4) (cN K 4)))) (K.add T (K.add (cN K 5) (cN K 5))))) (K.mul q T))))) (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.mul q (K.mul (K.mul (K.mul K.one z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2)))) (K.add T (K.add (cN K 3) (cN K 3)))) (K.add T (K.add (cN K 4) (cN K 4)))) (K.add T (K.add (cN K 5) (cN K 5)))) (K.add T (K.add (cN K 6) (cN K 6))))) (K.mul q T))) (K.neg (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.mul q (K.mul (K.mul K.one z) z))) (K.mul q (K.mul (K.mul (K.mul K.one z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z) z))) (K.mul q (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one z) z) z) z) z) z) z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1)))) (K.add T (K.add (cN K 2) (cN K 2)))) (K.add T (K.add (cN K 3) (cN K 3)))) (K.add T (K.add (cN K 4) (cN K 4)))) (K.add T (K.add (cN K 5) (cN K 5)))) (K.add T (K.add (cN K 6) (cN K 6)))) (K.add T (K.add (cN K 7) (cN K 7))))) (K.mul q T))))))))) := by
  rw [hT]
  unfold VTzBox.P1 VTzBox.R0 SU2Char.cN
  ring_z

set_option maxHeartbeats 0 in
/-- the two-term head for q ≤ 1/5: five times it is a sum of nonnegative terms -/
theorem head2 (q z s T : R) (hT : T = K.add (cN K 63) s) :
    K.mul q (K.add (K.add (K.mul (K.mul (cN K 4) (K.add T K.one)) (K.add K.one (K.neg (K.mul (cN K 5) q)))) (K.add (cN K 59) s))
        (K.add (K.mul (K.mul (cN K 10) q) (K.mul (K.add (K.add T T) (cN K 2)) (K.add K.one (K.neg z))))
          (K.mul (K.mul (cN K 10) q) (K.mul z (K.mul q (K.add T (cN K 2)))))))
      = K.mul (cN K (4 + 1)) (K.add (K.neg (K.mul q T)) (K.add (K.add (K.mul (K.mul K.one (K.mul q K.one)) (K.add (K.mul (K.add K.one (K.neg q)) (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0))))) (K.mul q T))) (K.neg (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1))))) (K.mul q T))))) (K.add (K.mul (K.mul K.one (K.mul q K.one)) (K.add (K.mul (K.add K.one (K.neg q)) (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0))))) (K.mul q T))) (K.neg (K.mul (K.mul (K.mul K.one (K.mul q K.one)) (K.mul q (K.mul K.one z))) (K.add (K.mul (K.add K.one (K.neg q)) (K.add (K.add K.zero (K.add T (K.add (cN K 0) (cN K 0)))) (K.add T (K.add (cN K 1) (cN K 1))))) (K.mul q T))))))) := by
  rw [hT]
  unfold SU2Char.cN
  ring_z

include h1 h10 in
set_option maxHeartbeats 0 in
/-- **t₀ ≥ 2·Alt(t)** -/
theorem D_nn (q z s : R) (H : Rg K O q z) (hs : O.le K.zero s) (n : Nat) :
    O.le K.zero (K.add (tt K q z (K.add (cN K 63) s) 0) (K.neg (K.add (BooleAlt.alt K (tt K q z (K.add (cN K 63) s)) (n + 9))
      (BooleAlt.alt K (tt K q z (K.add (cN K 63) s)) (n + 9))))) := by
  have d : ∀ k, O.le ((fun k => tt K q z (K.add (cN K 63) s) (k + 1)) (k + 1)) ((fun k => tt K q z (K.add (cN K 63) s) (k + 1)) k) :=
    fun k => tt_dec K O h1 h10 q z s H hs k
  have f : ∀ k, O.le K.zero ((fun k => tt K q z (K.add (cN K 63) s) (k + 1)) k) := fun k => tt_nn K O h1 h10 q z s H hs (k + 1)
  have e := VTauPair.alt_shift K (tt K q z (K.add (cN K 63) s)) (n + 8)
  have e9 : n + 8 + 1 = n + 9 := rfl
  rw [e9] at e
  rw [e]
  have t0 : tt K q z (K.add (cN K 63) s) 0 = K.mul q (K.add (cN K 63) s) := by
    show K.mul K.one (K.add (K.mul (K.add K.one (K.neg q)) K.zero) (K.mul q (K.add (cN K 63) s))) = _
    generalize K.add (cN K 63) s = T
    lib_ring
  have r : ∀ A : R, K.add (tt K q z (K.add (cN K 63) s) 0) (K.neg (K.add (K.add (tt K q z (K.add (cN K 63) s) 0) (K.neg A))
      (K.add (tt K q z (K.add (cN K 63) s) 0) (K.neg A)))) = K.add (K.neg (K.mul q (K.add (cN K 63) s))) (K.add A A) := by
    intro A
    rw [t0]
    generalize K.mul q (K.add (cN K 63) s) = b
    lib_ring
  rw [r]
  have T0 := T_nn K O h1 s hs
  cases H.hc with
  | inl h =>
    have g := ge2 K O _ d f (n + 6)
    have g2 := O.add_le_add _ _ _ _ (O.le_refl (K.neg (K.mul q (K.add (cN K 63) s)))) (O.add_le_add _ _ _ _ g g)
    refine O.le_trans _ _ _ ?_ g2
    apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 4)
    have q10 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 10) H.q0
    have c2 := B2Box.cN_nn K O h1 2
    have k := O.mul_nonneg _ _ H.q0 (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
        (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) (HeatGoodL.add_nn K O _ _ T0 h1)) (VHPart.le_sub K O _ _ h))
        (HeatGoodL.add_nn K O _ _ (B2Box.cN_nn K O h1 59) hs))
      (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ q10 (O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ T0 T0) c2)
          (VHPart.le_sub K O _ _ H.z1)))
        (O.mul_nonneg _ _ q10 (O.mul_nonneg _ _ H.z0 (O.mul_nonneg _ _ H.q0 (HeatGoodL.add_nn K O _ _ T0 c2))))))
    rw [head2 K q z s _ rfl] at k
    exact k
  | inr h =>
    have g := ge8 K O _ d f n
    have g2 := O.add_le_add _ _ _ _ (O.le_refl (K.neg (K.mul q (K.add (cN K 63) s)))) (O.add_le_add _ _ _ _ g g)
    refine O.le_trans _ _ _ ?_ g2
    have B := boxh K O q z H h h1
    have k := O.mul_nonneg _ _ H.q0 (HeatGoodL.add_nn K O _ _
      (O.mul_nonneg _ _ hs (VTzBox.P1_nn K O h1 h10 q z B.1 B.2.1 B.2.2.1 B.2.2.2)) (VTzBox.R0_nn K O h1 h10 q z B.1 B.2.1 B.2.2.1 B.2.2.2))
    rw [head8 K q z s _ rfl] at k
    exact k

/-- the constant part N of w -/
def Nn (T U σ : R) : R :=
  K.add (K.mul (K.add K.one (K.neg U)) (K.mul σ (K.add (K.add T (K.neg K.one)) σ))) (K.neg (K.mul U (K.add T (K.add σ σ))))

def ww (q z T U σ : R) (k : Nat) : R :=
  K.mul (fr K q z k) (K.add (Nn K T U σ) (K.neg (K.mul (K.add K.one (K.neg U)) (Jj K T k))))

include h1 h10 in
/-- c = (1 − q)N + (1 − U)qT ≥ 0 for U = qY -/
theorem c_nn (q z s Y σ : R) (H : Rg K O q z) (hs : O.le K.zero s) (Y1 : O.le Y K.one) (hσ : O.le K.zero σ) :
    O.le K.zero (K.add (K.mul (K.add K.one (K.neg q)) (Nn K (K.add (cN K 63) s) (K.mul q Y) σ))
      (K.mul (K.add K.one (K.neg (K.mul q Y))) (K.mul q (K.add (cN K 63) s)))) := by
  have w0 := (w_pos K O h1 h10 q z H).1
  have y := VHPart.le_sub K O _ _ Y1
  have u1 := HeatGoodL.add_nn K O _ _ w0 (O.mul_nonneg _ _ H.q0 y)
  have d7 : O.le K.zero (K.add (cN K 7) (K.neg (K.mul (cN K 9) (K.mul q Y)))) := by
    apply B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 49)
    have t := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (B2Box.cN_nn K O h1 107)
      (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 9) (d27 K O q z H))) (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 450) (O.mul_nonneg _ _ H.q0 y))
    refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
    unfold SU2Char.cN
    ring_z
  have a := O.mul_nonneg _ _ (O.mul_nonneg _ _ w0 hσ) (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ u1 (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (B2Box.cN_nn K O h1 55) hs) hσ)) d7)
  have b := O.mul_nonneg _ _ (T_nn K O h1 s hs) (O.mul_nonneg _ _ H.q0 y)
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ a b) (R2aAbs.leq K O _ _ ?_)
  unfold Nn SU2Char.cN
  ring_z

include h1 h10 in
/-- **2·Alt(w) ≥ w₀** -/
theorem w_nn (q z s Y σ : R) (H : Rg K O q z) (hs : O.le K.zero s) (Y1 : O.le Y K.one) (hσ : O.le K.zero σ) (n : Nat) :
    O.le K.zero (K.add (K.add (BooleAlt.alt K (ww K q z (K.add (cN K 63) s) (K.mul q Y) σ) (n + 9))
      (BooleAlt.alt K (ww K q z (K.add (cN K 63) s) (K.mul q Y) σ) (n + 9))) (K.neg (ww K q z (K.add (cN K 63) s) (K.mul q Y) σ 0))) := by
  have W := w_pos K O h1 h10 q z H
  have c0 := c_nn K O h1 h10 q z s Y σ H hs Y1 hσ
  have y := VHPart.le_sub K O _ _ Y1
  have u1 := HeatGoodL.add_nn K O _ _ W.1 (O.mul_nonneg _ _ H.q0 y)
  have P := P_nn K O h1 h10 q z H (n + 5)
  have D := D_nn K O h1 h10 q z s H hs n
  have p : ∀ k, K.add (K.mul (K.add K.one (K.neg q)) (ww K q z (K.add (cN K 63) s) (K.mul q Y) σ k))
        (K.mul K.zero (ww K q z (K.add (cN K 63) s) (K.mul q Y) σ k))
      = K.add (K.mul (K.add (K.mul (K.add K.one (K.neg q)) (Nn K (K.add (cN K 63) s) (K.mul q Y) σ))
          (K.mul (K.add K.one (K.neg (K.mul q Y))) (K.mul q (K.add (cN K 63) s)))) (fr K q z k))
        (K.mul (K.neg (K.add K.one (K.neg (K.mul q Y)))) (tt K q z (K.add (cN K 63) s) k)) := by
    intro k
    unfold ww tt Ek
    generalize Nn K (K.add (cN K 63) s) (K.mul q Y) σ = N
    generalize Jj K (K.add (cN K 63) s) k = j
    generalize K.add (cN K 63) s = T
    generalize fr K q z k = f
    lib_ring
  have e := VTauPair.alt_ext K _ _ p (n + 9)
  rw [R2aLin.alt_lin, R2aLin.alt_lin] at e
  apply B2Box.nn_cancel K O _ _ W
  have t := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ c0 P) (O.mul_nonneg _ _ u1 D)
  refine O.le_trans _ _ _ t (R2aAbs.leq K O _ _ ?_)
  have e5 : n + 5 + 4 = n + 9 := rfl
  rw [e5]
  have w0 : ww K q z (K.add (cN K 63) s) (K.mul q Y) σ 0 = Nn K (K.add (cN K 63) s) (K.mul q Y) σ := by
    show K.mul K.one (K.add (Nn K (K.add (cN K 63) s) (K.mul q Y) σ) (K.neg (K.mul (K.add K.one (K.neg (K.mul q Y))) K.zero))) = _
    generalize Nn K (K.add (cN K 63) s) (K.mul q Y) σ = N
    lib_ring
  have t0 : tt K q z (K.add (cN K 63) s) 0 = K.mul q (K.add (cN K 63) s) := by
    show K.mul K.one (K.add (K.mul (K.add K.one (K.neg q)) K.zero) (K.mul q (K.add (cN K 63) s))) = _
    generalize K.add (cN K 63) s = T
    lib_ring
  rw [w0, t0]
  generalize BooleAlt.alt K (ww K q z (K.add (cN K 63) s) (K.mul q Y) σ) (n + 9) = aw at e ⊢
  generalize BooleAlt.alt K (tt K q z (K.add (cN K 63) s)) (n + 9) = at' at e ⊢
  generalize BooleAlt.alt K (fr K q z) (n + 9) = af at e ⊢
  generalize Nn K (K.add (cN K 63) s) (K.mul q Y) σ = N at e ⊢
  generalize K.add (cN K 63) s = T at e ⊢
  have r : K.mul (K.add K.one (K.neg q)) (K.add (K.add aw aw) (K.neg N))
      = K.add (K.add (K.add (K.mul (K.add K.one (K.neg q)) aw) (K.mul K.zero aw)) (K.add (K.mul (K.add K.one (K.neg q)) aw) (K.mul K.zero aw)))
          (K.neg (K.mul (K.add K.one (K.neg q)) N)) := by lib_ring
  rw [r, e]
  lib_ring

end ord

end VTzAlt

#print axioms VTzAlt.alt_bd
#print axioms VTzAlt.ge8
#print axioms VTzAlt.tt_dec
#print axioms VTzAlt.P_nn
#print axioms VTzAlt.D_nn
#print axioms VTzAlt.c_nn
#print axioms VTzAlt.w_nn
