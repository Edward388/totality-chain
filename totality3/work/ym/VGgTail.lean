/-
  ym/VGgTail — T45, G78m 6f-A′-2c: the window tails of the theta sums.  τ_N = 256(N+1)⁴·Q^(N²) (VTailEv):
    tU_step   U_(N+d)(f) = U_N(f) + 2·Σ_{e<d} f(N+1+e)
    sum_le    0 ≤ Σ_{e<d} g ≤ d·τ when 0 ≤ g ≤ τ termwise
    win       **0 ≤ U_(N+d)(f) − U_N(f) ≤ 32τ** for d ≤ 16 and 0 ≤ f(c) ≤ τ beyond N
    cnat      c² ≤ 256(N+1)⁴ for c = N+1+e, e < 16
    win_A, win_V   the two instances A_N = Σ Q^(c²) and V_N = Σ c²Q^(c²)
  Lean 4 core only, no axioms.
-/
import ym.VTailEv
import ym.VThEv

namespace VGgTail

open YMChain LinkIntegral SU2Char ThetaBound3

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def tau (Q : R) (N : Nat) : R := K.mul (cN K (256 * ((N + 1) * (N + 1) * ((N + 1) * (N + 1))))) (pwR K Q (N * N))

theorem tU_step (f : Nat → R) (N : Nat) : ∀ d, AltDiff.tU K f (N + d)
    = K.add (AltDiff.tU K f N) (K.mul (AltDiff.two K) (QBinom.sumN K (fun e => f (N + 1 + e)) d))
  | 0 => by
    show AltDiff.tU K f N = K.add (AltDiff.tU K f N) (K.mul (AltDiff.two K) K.zero)
    generalize AltDiff.tU K f N = a
    generalize AltDiff.two K = t
    lib_ring
  | d + 1 => by
    show K.add (AltDiff.tU K f (N + d)) (K.mul (AltDiff.two K) (f (N + d + 1)))
      = K.add (AltDiff.tU K f N) (K.mul (AltDiff.two K) (K.add (QBinom.sumN K (fun e => f (N + 1 + e)) d) (f (N + 1 + d))))
    rw [tU_step f N d, show N + 1 + d = N + d + 1 by lib_nat]
    generalize AltDiff.tU K f N = a
    generalize AltDiff.two K = t
    generalize QBinom.sumN K (fun e => f (N + 1 + e)) d = s
    generalize f (N + d + 1) = g
    lib_ring

theorem sum_le (g : Nat → R) (τ : R) : ∀ d, (∀ e, e < d → O.le K.zero (g e) ∧ O.le (g e) τ) →
    O.le K.zero (QBinom.sumN K g d) ∧ O.le (QBinom.sumN K g d) (K.mul (cN K d) τ)
  | 0, _ => ⟨O.le_refl _, R2aAbs.leq K O _ _ (by show K.zero = K.mul K.zero τ; lib_ring)⟩
  | d + 1, h => by
    have ih := sum_le g τ d (fun e he => h e (Nat.lt_succ_of_lt he))
    have t := h d (Nat.lt_succ_self d)
    refine ⟨HeatGoodL.add_nn K O _ _ ih.1 t.1, O.le_trans _ _ _ (O.add_le_add _ _ _ _ ih.2 t.2) (R2aAbs.leq K O _ _ ?_)⟩
    show K.add (K.mul (cN K d) τ) τ = K.mul (K.add K.one (cN K d)) τ
    generalize cN K d = c
    lib_ring

theorem win (h1 : O.le K.zero K.one) (f : Nat → R) (τ : R) (N d : Nat) (hd : d ≤ 16)
    (hf : ∀ e, e < 16 → O.le K.zero (f (N + 1 + e)) ∧ O.le (f (N + 1 + e)) τ) :
    O.le K.zero (K.add (AltDiff.tU K f (N + d)) (K.neg (AltDiff.tU K f N)))
    ∧ O.le (K.add (AltDiff.tU K f (N + d)) (K.neg (AltDiff.tU K f N))) (K.mul (cN K 32) τ) := by
  have s := sum_le K O (fun e => f (N + 1 + e)) τ d (fun e he => hf e (Nat.lt_of_lt_of_le he hd))
  have e : K.add (AltDiff.tU K f (N + d)) (K.neg (AltDiff.tU K f N)) = K.mul (cN K 2) (QBinom.sumN K (fun e => f (N + 1 + e)) d) := by
    rw [tU_step K f N d, ← VThEv.two_cN K]
    generalize AltDiff.tU K f N = a
    generalize AltDiff.two K = t
    generalize QBinom.sumN K (fun e => f (N + 1 + e)) d = s
    lib_ring
  have t0 : O.le K.zero τ := by
    cases d with
    | zero => exact (hf 0 (by decide)).1 |> fun h0 => O.le_trans _ _ _ h0 (hf 0 (by decide)).2
    | succ d => exact O.le_trans _ _ _ (hf 0 (by decide)).1 (hf 0 (by decide)).2
  rw [e]
  refine ⟨O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) s.1, ?_⟩
  have a := O.mul_le_mul_right _ _ _ s.2 (B2Box.cN_nn K O h1 2)
  have b := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.mul_le_mul (Nat.le_refl 2) hd)) t0
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ (K.mul_comm _ _)) (O.le_trans _ _ _ a (O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) b))
  rw [SU2CharExp.cN_mul K 2 d]
  generalize cN K 2 = u
  generalize cN K d = v
  lib_ring

theorem cnat (N e : Nat) (he : e < 16) : (N + 1 + e) * (N + 1 + e) ≤ 256 * ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) := by
  have e15 : e ≤ 15 := Nat.le_of_lt_succ he
  have a : N + 1 + e ≤ 16 * (N + 1) := by
    rw [show 16 * (N + 1) = N + 1 + (15 * N + 15) by lib_nat]
    exact Nat.add_le_add_left (Nat.le_trans e15 (Nat.le_add_left 15 (15 * N))) _
  have b := Nat.mul_le_mul a a
  have p := VThEv.nat_pow N
  have c : (N + 1) * (N + 1) ≤ (N + 1) * (N + 1) * ((N + 1) * (N + 1)) := Nat.le_trans p.2.1 p.2.2
  refine Nat.le_trans b ?_
  rw [show 16 * (N + 1) * (16 * (N + 1)) = 256 * ((N + 1) * (N + 1)) by lib_nat]
  exact Nat.mul_le_mul (Nat.le_refl 256) c

theorem sq_le (N e : Nat) : N * N ≤ (N + 1 + e) * (N + 1 + e) :=
  have a : N ≤ N + 1 + e := Nat.le_trans (Nat.le_succ N) (Nat.le_add_right _ _)
  Nat.mul_le_mul a a

theorem one_le (N : Nat) : 1 ≤ 256 * ((N + 1) * (N + 1) * ((N + 1) * (N + 1))) := by
  have p := VThEv.nat_pow N
  have m1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  have a : 1 ≤ (N + 1) * (N + 1) * ((N + 1) * (N + 1)) := Nat.le_trans m1 (Nat.le_trans p.1 (Nat.le_trans p.2.1 p.2.2))
  exact Nat.le_trans a (Nat.le_trans (Nat.le_refl _) (by
    have := Nat.mul_le_mul (show 1 ≤ 256 by decide) (Nat.le_refl ((N + 1) * (N + 1) * ((N + 1) * (N + 1))))
    rw [Nat.one_mul] at this
    exact this))

theorem win_A (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (N d : Nat) (hd : d ≤ 16) :
    O.le K.zero (K.add (th3 K Q (N + d)) (K.neg (th3 K Q N)))
    ∧ O.le (K.add (th3 K Q (N + d)) (K.neg (th3 K Q N))) (K.mul (cN K 32) (tau K Q N)) := by
  refine win K O h1 (fun c => pwR K Q (c * c)) (tau K Q N) N d hd (fun e he => ⟨ThetaDup5.pw_nn K O Q hQ h1 _, ?_⟩)
  have c := VTailEv.cap K O h1 Q hQ hQ1 N 1 ((N + 1 + e) * (N + 1 + e)) (one_le N) (sq_le N e)
  refine O.le_trans _ _ _ (R2aAbs.leq K O _ _ ?_) c
  show pwR K Q ((N + 1 + e) * (N + 1 + e)) = K.mul (K.add K.one K.zero) (pwR K Q ((N + 1 + e) * (N + 1 + e)))
  generalize pwR K Q ((N + 1 + e) * (N + 1 + e)) = p
  lib_ring

theorem win_V (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (N d : Nat) (hd : d ≤ 16) :
    O.le K.zero (K.add (AltDiff.tU K (VThEv.g2 K Q) (N + d)) (K.neg (AltDiff.tU K (VThEv.g2 K Q) N)))
    ∧ O.le (K.add (AltDiff.tU K (VThEv.g2 K Q) (N + d)) (K.neg (AltDiff.tU K (VThEv.g2 K Q) N))) (K.mul (cN K 32) (tau K Q N)) :=
  win K O h1 (VThEv.g2 K Q) (tau K Q N) N d hd (fun e he =>
    ⟨VThEv.g2_nn K O h1 Q hQ _, VTailEv.cap K O h1 Q hQ hQ1 N _ _ (cnat N e he) (sq_le N e)⟩)

#print axioms VGgTail.tU_step
#print axioms VGgTail.sum_le
#print axioms VGgTail.win
#print axioms VGgTail.cnat
#print axioms VGgTail.sq_le
#print axioms VGgTail.one_le
#print axioms VGgTail.win_A
#print axioms VGgTail.win_V

end VGgTail
