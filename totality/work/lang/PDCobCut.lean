/-
  lang/PDCobCut — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): the coboundary of a single
  degree part. For a word σ of length n with n + k = m + 1 (lang/PDCobLen) and the degree-j part cut j θ of a
  cochain θ (lang/PDDeg),
      cob m (cut j θ) σ = 0                                    if n ≠ j and n ≠ j + 1          (cob_cut_off),
      cob m (cut j θ) σ = Σ_(i<n) (−1)^i θ(del σ i)             if n = j + 1                    (cob_cut_top),
      cob m (cut j θ) σ = (Σ_(i<k) (−1)^(n+i)) θ(σ)             if n = j                        (cob_cut_low),
  since deleting a letter of a word of length n leaves n − 1 letters (del_len_lt). So on short words the coboundary
  of a degree-j part only lives in degrees j and j + 1: the honest coboundary one degree up and the gap term in
  degree j.
    ne_succ_self, del_len_lt, sum_vanish, cob_cut_off, cob_cut_top, cob_cut_low
  Lean 4 core plus lang/PDCobLen; proofs by hand (lib_ring), no axioms.
-/
import lang.PDCobLen
import lib.RingTac

namespace PDCobCut

open DetChain LibRing LibSum SimpCob

theorem ne_succ_self : ∀ j : Nat, j + 1 ≠ j
  | 0 => fun e => Nat.noConfusion e
  | j + 1 => fun e => ne_succ_self j (congrArg Nat.pred e)

/-- deleting a letter of a word leaves one letter fewer. -/
theorem del_len_lt : ∀ (σ : List Nat) (i : Nat), i < σ.length → (del σ i).length + 1 = σ.length
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => congrArg (· + 1) (del_len_lt l i (Nat.lt_of_succ_lt_succ h))

section
variable {R : Type} (K : CRing R)

theorem sum_vanish (f : Nat → R) : ∀ n, (∀ i, i < n → f i = K.zero) → sum (toSemi K) f (rng n) = K.zero
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum_rng_succ (toSemi K) f n, sum_vanish f n (fun i hi => h i (Nat.le.step hi)), h n Nat.le.refl]
    exact K.zero_add K.zero

/-- **away from degrees j and j + 1 the coboundary of the degree-j part vanishes on short words.** -/
theorem cob_cut_off (m j : Nat) (θ : List Nat → R) (σ : List Nat) (k : Nat) (hk : σ.length + k = m + 1)
    (h0 : σ.length ≠ j) (h1 : σ.length ≠ j + 1) : cob K m (PDDeg.cut K j θ) σ = K.zero := by
  rw [PDCobLen.cob_short K m (PDDeg.cut K j θ) σ k hk, PDDeg.cut_ne K j θ σ h0,
    sum_vanish K (fun i => K.mul (sg K i) (PDDeg.cut K j θ (del σ i))) σ.length (fun i hi => by
      show K.mul (sg K i) (PDDeg.cut K j θ (del σ i)) = K.zero
      rw [PDDeg.cut_ne K j θ (del σ i) (fun e => h1 ((del_len_lt σ i hi).symm.trans (congrArg (· + 1) e)))]
      lib_ring)]
  lib_ring

/-- **one degree up, the coboundary of the degree-j part is the alternating sum over the letters.** -/
theorem cob_cut_top (m j : Nat) (θ : List Nat → R) (σ : List Nat) (k : Nat) (hk : σ.length + k = m + 1)
    (h : σ.length = j + 1) :
    cob K m (PDDeg.cut K j θ) σ = sum (toSemi K) (fun i => K.mul (sg K i) (θ (del σ i))) (rng σ.length) := by
  rw [PDCobLen.cob_short K m (PDDeg.cut K j θ) σ k hk,
    PDDeg.cut_ne K j θ σ (fun e => ne_succ_self j (h.symm.trans e)),
    SimpCob.sum_ext_lt K (fun i => K.mul (sg K i) (PDDeg.cut K j θ (del σ i)))
      (fun i => K.mul (sg K i) (θ (del σ i))) σ.length (fun i hi => by
      show K.mul (sg K i) (PDDeg.cut K j θ (del σ i)) = K.mul (sg K i) (θ (del σ i))
      rw [PDDeg.cut_eq K j θ (del σ i) (congrArg Nat.pred ((del_len_lt σ i hi).trans h))])]
  lib_ring

/-- **in degree j itself only the gap term of the coboundary survives.** -/
theorem cob_cut_low (m j : Nat) (θ : List Nat → R) (σ : List Nat) (k : Nat) (hk : σ.length + k = m + 1)
    (h : σ.length = j) :
    cob K m (PDDeg.cut K j θ) σ = K.mul (PDCobLen.tailS K (sg K) σ.length k) (θ σ) := by
  rw [PDCobLen.cob_short K m (PDDeg.cut K j θ) σ k hk, PDDeg.cut_eq K j θ σ h,
    sum_vanish K (fun i => K.mul (sg K i) (PDDeg.cut K j θ (del σ i))) σ.length (fun i hi => by
      show K.mul (sg K i) (PDDeg.cut K j θ (del σ i)) = K.zero
      rw [PDDeg.cut_ne K j θ (del σ i)
        (fun e => ne_succ_self j ((congrArg (· + 1) e).symm.trans ((del_len_lt σ i hi).trans h)))]
      lib_ring)]
  lib_ring

end

end PDCobCut

#print axioms PDCobCut.ne_succ_self
#print axioms PDCobCut.del_len_lt
#print axioms PDCobCut.sum_vanish
#print axioms PDCobCut.cob_cut_off
#print axioms PDCobCut.cob_cut_top
#print axioms PDCobCut.cob_cut_low
