/-
  ym/TwGain — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 30): what an open chain gains when its diagonal is
  lowered by 4 δ and its links by δ.
  C is the determinant of ym/TwPiv with the diagonal p_n and the squares b_n of the links.
    bar_up   p_0 ≤ ρ, p_n ρ ≤ ρ² + b_n, b_n ≥ 0, C ≥ 0, ρ ≥ 1 give **C_n ≤ ρ^n**
    bar_lo   ρ ≤ p_0, ρ² + b_n ≤ p_n ρ give **ρ^n ≤ C_n**
    free     without lowering, p_n = 2 + m, b_n = 1, p_0 = 1 + σ, m (1 + σ) = σ²: C_n = (1 + σ)^n
    gain     **for p_n ≤ 2 + m − 4 δ_n, b_n ≥ 1 − δ_n, δ_n ≥ δ and 2 σ κ ≤ 3 δ, κ ≤ σ: C_n ≤ (1 + σ − κ)^n**
  This is the chain of the polarisation of ym/TwAnti.anti which turns with the background: there the step is |t − u|² − 4 w |ē u|², with
  δ = w |ē u|² / |u|² and links c, c² = 1 − δ.  With δ ≈ |e|²/σ² the gain κ = 3 δ / (2 σ) has the size |e|²/σ³ of ym/TwLog.
  The mass is constant here; the change of the mass in time acts against the gain (a count by hand gives one twelfth of it) and is not treated, nor the
  end of the chain beyond the hypothesis on p_0, nor the error terms of ym/TwStep.  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwStep
import ym.TwRate

namespace TwGain

open YMChain QBinom UVRec GaussLoss GaussSum
open TwPiv (C C_s)
open TwGroup (mul2 pw pw_nn)
open TwistDet (can)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (p b : Nat → R) (h1 : O.le K.zero K.one) (ρ : R) (r1 : O.le K.one ρ)

include h1 r1 in
theorem up1 (C0 : ∀ n, O.le K.zero (C K p b n)) (hb : ∀ n, O.le K.zero (b n)) (hs : O.le (p 0) ρ) (hp : ∀ n, O.le (K.mul (p (n + 1)) ρ) (K.add (K.mul ρ ρ) (b n))) :
    ∀ n, O.le (C K p b (n + 1)) (K.mul ρ (C K p b n))
  | 0 => by
    show O.le (p 0) (K.mul ρ K.one)
    exact O.le_trans _ _ _ hs (R2aAbs.leq K O _ _ (by lib_ring))
  | n + 1 => by
    have q := up1 C0 hb hs hp n
    refine can K O ρ _ _ r1 ?_
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (hb n) (to_sub K O _ _ q)) (O.mul_nonneg _ _ (to_sub K O _ _ (hp n)) (C0 (n + 1)))) ?_
    rw [C_s]
    generalize C K p b (n + 1) = c'
    generalize C K p b n = c
    generalize p (n + 1) = x
    generalize b n = y
    lib_ring

include h1 r1 in
/-- **a barrier from above** -/
theorem bar_up (C0 : ∀ n, O.le K.zero (C K p b n)) (hb : ∀ n, O.le K.zero (b n)) (hs : O.le (p 0) ρ) (hp : ∀ n, O.le (K.mul (p (n + 1)) ρ) (K.add (K.mul ρ ρ) (b n))) :
    ∀ n, O.le (C K p b n) (pw K ρ n)
  | 0 => O.le_refl _
  | n + 1 => by
    have r0 := O.le_trans _ _ _ h1 r1
    refine O.le_trans _ _ _ (up1 K O p b h1 ρ r1 C0 hb hs hp n) (O.le_trans _ _ _ (mul2 K O _ _ _ _ r0 (C0 n) (O.le_refl _) (bar_up C0 hb hs hp n)) ?_)
    refine R2aAbs.leq K O _ _ ?_
    show K.mul ρ (pw K ρ n) = K.mul (pw K ρ n) ρ
    lib_ring

include h1 r1 in
theorem lo1 (hb : ∀ n, O.le K.zero (b n)) (hs : O.le ρ (p 0)) (hp : ∀ n, O.le (K.add (K.mul ρ ρ) (b n)) (K.mul (p (n + 1)) ρ)) :
    ∀ n, O.le K.zero (C K p b n) ∧ O.le (K.mul ρ (C K p b n)) (C K p b (n + 1))
  | 0 => ⟨h1, by
    show O.le (K.mul ρ K.one) (p 0)
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) hs⟩
  | n + 1 => by
    obtain ⟨c0, q⟩ := lo1 hb hs hp n
    have r0 := O.le_trans _ _ _ h1 r1
    have c1 := O.le_trans _ _ _ (O.mul_nonneg _ _ r0 c0) q
    refine ⟨c1, can K O ρ _ _ r1 ?_⟩
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (hb n) (to_sub K O _ _ q)) (O.mul_nonneg _ _ (to_sub K O _ _ (hp n)) c1)) ?_
    rw [C_s]
    generalize C K p b (n + 1) = c'
    generalize C K p b n = c
    generalize p (n + 1) = x
    generalize b n = y
    lib_ring

include h1 r1 in
/-- **a barrier from below** -/
theorem bar_lo (hb : ∀ n, O.le K.zero (b n)) (hs : O.le ρ (p 0)) (hp : ∀ n, O.le (K.add (K.mul ρ ρ) (b n)) (K.mul (p (n + 1)) ρ)) :
    ∀ n, O.le (pw K ρ n) (C K p b n)
  | 0 => O.le_refl _
  | n + 1 => by
    have r0 := O.le_trans _ _ _ h1 r1
    refine O.le_trans _ _ _ ?_ (O.le_trans _ _ _ (mul2 K O _ _ _ _ r0 (pw_nn K O h1 ρ r0 n) (O.le_refl ρ) (bar_lo hb hs hp n)) (lo1 K O p b h1 ρ r1 hb hs hp n).2)
    refine R2aAbs.leq K O _ _ ?_
    show K.mul (pw K ρ n) ρ = K.mul ρ (pw K ρ n)
    lib_ring

variable (m σ : R) (hm : K.mul m (K.add K.one σ) = K.mul σ σ)

include hm in
theorem eq0 : K.mul (K.add (tw K) m) (K.add K.one σ) = K.add (K.mul (K.add K.one σ) (K.add K.one σ)) K.one := by
  have e : K.mul (K.add (tw K) m) (K.add K.one σ) = K.add (K.mul (tw K) (K.add K.one σ)) (K.mul m (K.add K.one σ)) := by
    generalize tw K = t
    lib_ring
  rw [e, hm]
  unfold tw
  lib_ring

include hm in
/-- **the chain without lowering** -/
theorem free (hs : p 0 = K.add K.one σ) (hp : ∀ n, p (n + 1) = K.add (tw K) m) : ∀ n, C K p (fun _ => K.one) n = pw K (K.add K.one σ) n ∧
    C K p (fun _ => K.one) (n + 1) = pw K (K.add K.one σ) (n + 1)
  | 0 => ⟨rfl, by
    show p 0 = K.mul K.one (K.add K.one σ)
    rw [hs]
    lib_ring⟩
  | n + 1 => by
    obtain ⟨a, a'⟩ := free hs hp n
    refine ⟨a', ?_⟩
    rw [C_s, a, a', hp]
    show K.add (K.mul (K.add (tw K) m) (K.mul (pw K (K.add K.one σ) n) (K.add K.one σ))) (K.neg (K.mul K.one (pw K (K.add K.one σ) n))) =
      K.mul (K.mul (pw K (K.add K.one σ) n) (K.add K.one σ)) (K.add K.one σ)
    have q := eq0 K m σ hm
    revert q
    generalize K.add (tw K) m = x
    generalize K.add K.one σ = y
    generalize pw K y n = z
    intro q
    have e : K.add (K.mul x (K.mul z y)) (K.neg (K.mul K.one z)) = K.mul z (K.add (K.mul x y) (K.neg K.one)) := by lib_ring
    rw [e, q]
    lib_ring

variable (δ κ : R) (dl : Nat → R)

include h1 hm in
/-- **the gain** -/
theorem gain (m0 : O.le K.zero m) (d0 : O.le K.zero δ) (k0 : O.le K.zero κ) (ks : O.le κ σ) (hk : O.le (K.mul (K.add σ σ) κ) (K.mul (K.add K.one (tw K)) δ))
    (hd : ∀ n, O.le δ (dl n)) (C0 : ∀ n, O.le K.zero (C K p b n)) (hb0 : ∀ n, O.le K.zero (b n)) (hb : ∀ n, O.le (K.add K.one (K.neg (dl n))) (b n))
    (hs : O.le (p 0) (K.add (K.add K.one σ) (K.neg κ))) (hp : ∀ n, O.le (p (n + 1)) (K.add (K.add (tw K) m) (K.neg (K.mul (fo K) (dl n))))) (n : Nat) :
    O.le (C K p b n) (pw K (K.add (K.add K.one σ) (K.neg κ)) n) := by
  have r1 : O.le K.one (K.add (K.add K.one σ) (K.neg κ)) := of_cert K O _ _ _ (to_sub K O _ _ ks) (by lib_ring)
  refine bar_up K O p b h1 _ r1 C0 hb0 hs (fun n => ?_) n
  have r0 := O.le_trans _ _ _ h1 r1
  have dn := O.le_trans _ _ _ d0 (hd n)
  have t3 : O.le K.zero (K.add K.one (tw K)) := nn_add K O _ _ h1 (nn_add K O _ _ h1 h1)
  have f0 : O.le K.zero (fo K) := nn_add K O _ _ (nn_add K O _ _ h1 h1) (nn_add K O _ _ h1 h1)
  have a1 := O.mul_nonneg _ _ (to_sub K O _ _ (hp n)) r0
  have a2 := to_sub K O _ _ (hb n)
  have a3 := nn_add K O _ _ (TwistGap.sq0 K O κ) (O.mul_nonneg _ _ m0 k0)
  have a4 := to_sub K O _ _ hk
  have a5 := O.mul_nonneg _ _ t3 (to_sub K O _ _ (hd n))
  have a6 := O.mul_nonneg _ _ (O.mul_nonneg _ _ f0 dn) (to_sub K O _ _ ks)
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ a1 a2) (nn_add K O _ _ (nn_add K O _ _ a3 a4) (nn_add K O _ _ a5 a6))) ?_
  have q := eq0 K m σ hm
  generalize p (n + 1) = x
  generalize b n = y
  generalize dl n = z
  have z0 : K.add (K.add (K.mul (K.add K.one σ) (K.add K.one σ)) K.one) (K.neg (K.mul (K.add (tw K) m) (K.add K.one σ))) = K.zero := by
    rw [q]
    generalize K.add (K.mul (K.add K.one σ) (K.add K.one σ)) K.one = v
    lib_ring
  have e : ∀ v : R, v = K.add v K.zero := fun v => by lib_ring
  rw [e (K.add (K.add _ _) (K.add _ _)), ← z0]
  unfold fo tw
  lib_ring

end TwGain
#print axioms TwGain.up1
#print axioms TwGain.bar_up
#print axioms TwGain.lo1
#print axioms TwGain.bar_lo
#print axioms TwGain.eq0
#print axioms TwGain.free
#print axioms TwGain.gain
