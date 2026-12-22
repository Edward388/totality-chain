/-
  lang/SCBStringR — SC_MAP step S11-B5k (bridge to lang/SCBSep.lefB_of_lam): the Lefschetz-string computation of
  lang/SCBString and lang/SCBLamPowStr redone over an arbitrary commutative ring R (DetChain.CRing) on vectors
  Nat → R, the model of SCBDef.CorrData. For L, Λ additive and homogeneous (SCBLag.Lin1), L of weight 2, and
  L Λ v − Λ L v = (e − N) v on weight e with N = m + k, a vector p of weight m with Λ p = 0 satisfies
      Λ L^(r+1) p = (r + 1)(k − r) L^r p                                                          (lam_stringR)
      Λ^s L^s p = (c_0 ⋯ c_(s−1)) p,   c_r = (r + 1)(k − r)                                       (lam_powR)
  and the second statement in the notation SCBDef.Lpow, SCBInv.lamPow of lefB_of_lam (lam_pow_C).
    HomR, itR, wr, ofW, itR_hom, zero_map, lam_stringR, pow_ext, pow_scal, pow_swap, prodR, lam_powR, lpow_eq,
    lam_pow_C
  Lean 4 core plus lang/SCBSep; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBSep
import lib.RingTac

namespace SCBStringR

open DetChain LibRing SCBDef SCBInv SCBLag
open SCBEig (ofN ofN_add)

section
variable {R : Type} (K : CRing R)

/-- homogeneous of weight e. -/
def HomR (wt : Nat → Nat) (e : Nat) (v : Nat → R) : Prop := ∀ i, (wt i = e → False) → v i = K.zero

/-- L^r. -/
def itR (L : (Nat → R) → Nat → R) : Nat → (Nat → R) → Nat → R
  | 0 => fun v => v
  | r + 1 => fun v => L (itR L r v)

/-- the weight m + 2r. -/
def wr (m : Nat) : Nat → Nat
  | 0 => m
  | r + 1 => wr m r + 2

theorem ofW (m : Nat) : ∀ r, ofN K (wr m r) = K.add (ofN K m) (K.add (ofN K r) (ofN K r))
  | 0 => by
    show ofN K m = K.add (ofN K m) (K.add K.zero K.zero)
    lib_ring
  | r + 1 => by
    show K.add (K.add (ofN K (wr m r)) K.one) K.one
      = K.add (ofN K m) (K.add (K.add (ofN K r) K.one) (K.add (ofN K r) K.one))
    rw [ofW m r]
    lib_ring

theorem itR_hom (wt : Nat → Nat) (L : (Nat → R) → Nat → R)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v)) (m : Nat) (p : Nat → R)
    (hp : HomR K wt m p) : ∀ r, HomR K wt (wr m r) (itR L r p)
  | 0 => hp
  | r + 1 => hLw _ _ (itR_hom wt L hLw m p hp r)

theorem zero_map (L : (Nat → R) → Nat → R) (hL : Lin1 K L) (u : Nat → R) (hu : ∀ j, u j = K.zero) (i : Nat) :
    L u i = K.zero := by
  have e : L u i = L (fun j => K.mul K.zero (u j)) i := hL.2.2 _ _ (fun j => by
    rw [hu j]
    lib_ring) i
  rw [e, hL.2.1 K.zero u i]
  lib_ring

/-- **Λ L^(r+1) p = (r + 1)(k − r) L^r p for p of weight m killed by Λ.** -/
theorem lam_stringR (wt : Nat → Nat) (m k : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K (m + k)))) (v i))
    (p : Nat → R) (hp : HomR K wt m p) (hΛp : ∀ j, Λ p j = K.zero) :
    ∀ r i, Λ (itR L (r + 1) p) i = K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (itR L r p i)
  | 0, i => by
    have e1 := hc m p hp i
    rw [zero_map K L hL (Λ p) hΛp i, ofN_add K m k] at e1
    show Λ (L p) i = K.mul (K.mul (K.add (ofN K 0) K.one) (K.add (ofN K k) (K.neg (ofN K 0)))) (p i)
    have e4 : Λ (L p) i = K.neg (K.add K.zero (K.neg (Λ (L p) i))) := by lib_ring
    have z : ofN K 0 = K.zero := rfl
    rw [e4, e1, z]
    lib_ring
  | r + 1, i => by
    have ih := lam_stringR wt m k L Λ hL hLw hc p hp hΛp r
    have e1 := hc (wr m (r + 1)) (itR L (r + 1) p) (itR_hom K wt L hLw m p hp (r + 1)) i
    have e2 : L (Λ (itR L (r + 1) p)) i = K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (itR L (r + 1) p i) := by
      rw [hL.2.2 _ (fun j => K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (itR L r p j)) ih i]
      exact hL.2.1 _ _ i
    rw [e2, ofW K m (r + 1), ofN_add K m k] at e1
    show Λ (L (itR L (r + 1) p)) i = K.mul (K.mul (K.add (ofN K (r + 1)) K.one)
      (K.add (ofN K k) (K.neg (ofN K (r + 1))))) (itR L (r + 1) p i)
    have e5 : Λ (L (itR L (r + 1) p)) i = K.add (K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (itR L (r + 1) p i))
        (K.neg (K.add (K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (itR L (r + 1) p i)) (K.neg (Λ (L (itR L (r + 1) p)) i)))) := by lib_ring
    have z : ofN K (r + 1) = K.add (ofN K r) K.one := rfl
    rw [e5, e1, z]
    lib_ring

theorem pow_ext (G : (Nat → R) → Nat → R) (hG : Lin1 K G) :
    ∀ s (v w : Nat → R), (∀ j, v j = w j) → ∀ i, lamPow G s v i = lamPow G s w i
  | 0, _, _, h => h
  | s + 1, v, w, h => hG.2.2 _ _ (pow_ext G hG s v w h)

theorem pow_scal (G : (Nat → R) → Nat → R) (hG : Lin1 K G) :
    ∀ s (c : R) (v : Nat → R) i, lamPow G s (fun j => K.mul c (v j)) i = K.mul c (lamPow G s v i)
  | 0, _, _, _ => rfl
  | s + 1, c, v, i => by
    show G (lamPow G s (fun j => K.mul c (v j))) i = K.mul c (G (lamPow G s v) i)
    rw [hG.2.2 _ (fun j => K.mul c (lamPow G s v j)) (pow_scal G hG s c v) i]
    exact hG.2.1 c _ i

theorem pow_swap (G : (Nat → R) → Nat → R) (hG : Lin1 K G) :
    ∀ s (y : Nat → R) i, lamPow G s (G y) i = lamPow G (s + 1) y i
  | 0, _, _ => rfl
  | s + 1, y, i => hG.2.2 _ _ (pow_swap G hG s y) i

/-- c_0 c_1 ⋯ c_(s−1) with c_r = (r + 1)(k − r). -/
def prodR (k : Nat) : Nat → R
  | 0 => K.one
  | r + 1 => K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (prodR k r)

/-- **Λ^s L^s p = (c_0 ⋯ c_(s−1)) p.** -/
theorem lam_powR (wt : Nat → Nat) (m k : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K (m + k)))) (v i))
    (p : Nat → R) (hp : HomR K wt m p) (hΛp : ∀ j, Λ p j = K.zero) :
    ∀ s i, lamPow Λ s (itR L s p) i = K.mul (prodR K k s) (p i)
  | 0, i => by
    show p i = K.mul K.one (p i)
    lib_ring
  | r + 1, i => by
    rw [← pow_swap K Λ hΛ r (itR L (r + 1) p) i,
      pow_ext K Λ hΛ r _ (fun j => K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (itR L r p j))
        (lam_stringR K wt m k L Λ hL hLw hc p hp hΛp r) i,
      pow_scal K Λ hΛ r _ (itR L r p) i, lam_powR wt m k L Λ hL hΛ hLw hc p hp hΛp r i]
    show K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (K.mul (prodR K k r) (p i)) = K.mul (K.mul (K.mul (K.add (ofN K r) K.one) (K.add (ofN K k) (K.neg (ofN K r)))) (prodR K k r)) (p i)
    lib_ring

theorem lpow_eq (C : CorrData R) (hL : Lin1 K C.L) : ∀ s (v : Nat → R) j, Lpow C s v j = itR C.L s v j
  | 0, _, _ => rfl
  | s + 1, v, j => hL.2.2 _ _ (lpow_eq C hL s v) j

/-- **Λ^s L^s p in the notation SCBDef.Lpow, SCBInv.lamPow of lefB_of_lam.** -/
theorem lam_pow_C (C : CorrData R) (wt : Nat → Nat) (m k : Nat) (Λ : (Nat → R) → Nat → R) (hL : Lin1 K C.L)
    (hΛ : Lin1 K Λ) (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (C.L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (C.L (Λ v) i) (K.neg (Λ (C.L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K (m + k)))) (v i))
    (p : Nat → R) (hp : HomR K wt m p) (hΛp : ∀ j, Λ p j = K.zero) (s i : Nat) :
    lamPow Λ s (Lpow C s p) i = K.mul (prodR K k s) (p i) :=
  (pow_ext K Λ hΛ s (Lpow C s p) (itR C.L s p) (lpow_eq K C hL s p) i).trans
    (lam_powR K wt m k C.L Λ hL hΛ hLw hc p hp hΛp s i)

end

end SCBStringR

#print axioms SCBStringR.HomR
#print axioms SCBStringR.itR
#print axioms SCBStringR.wr
#print axioms SCBStringR.ofW
#print axioms SCBStringR.itR_hom
#print axioms SCBStringR.zero_map
#print axioms SCBStringR.lam_stringR
#print axioms SCBStringR.pow_ext
#print axioms SCBStringR.pow_scal
#print axioms SCBStringR.pow_swap
#print axioms SCBStringR.prodR
#print axioms SCBStringR.lam_powR
#print axioms SCBStringR.lpow_eq
#print axioms SCBStringR.lam_pow_C
