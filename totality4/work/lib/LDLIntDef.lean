/-
  lib/LDLIntDef.lean — T46 shared library: integer-scaled certificates of definiteness (agent3 T45C-g1). The checker
  chkPD extends LibLDLInt.chkI by: every D_k ≥ 1, L lower triangular below n, and every L_kk ≠ 0; in an ordered
  commutative ring of characteristic zero (castN (m+1) ≠ 0) with a decidable zero test, cᵀ (castZ M) c = 0 forces
  c_k = 0 for all k < n.
    castZ_ne         castZ x ≠ 0 for x ≠ 0
    chkPD_sound      chkPD n s M L D = true ⇒ (cᵀ M c = 0 ⇒ ∀ k < n, c_k = 0)
    demo4_pd         the 4 × 4 Hilbert form (times 420) is definite
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LDLInt
import lib.LDLDef

namespace LibLDLIntDef
open DetChain LibRing YMChain LibLDLForm LibLDLCheck LibLDLInt LibLDLDef LibCastZ

def chkPD (n s : Nat) (M L : Nat → Nat → Int) (D : Nat → Nat) : Bool :=
  chkI n s M L D && allN (fun k => decide (1 ≤ D k)) n
    && allN (fun k => allN (fun i => decide (L i k = 0)) k) n
    && allN (fun k => decide (L k k ≠ 0)) n

variable {R : Type} (K : CRing R) (O : ORing K) (hdec : ∀ x : R, x = K.zero ∨ x ≠ K.zero)
  (hchar : ∀ m : Nat, castN K (m + 1) ≠ K.zero)

include hchar in
theorem castZ_ne (x : Int) (h : x ≠ 0) : castZ K x ≠ K.zero := by
  cases x with
  | ofNat m =>
    cases m with
    | zero => exact absurd rfl h
    | succ m => exact hchar m
  | negSucc m =>
    intro e
    apply hchar m
    have e' : K.neg (castN K (m + 1)) = K.zero := e
    have : castN K (m + 1) = K.neg (K.neg (castN K (m + 1))) := by lib_ring
    rw [this, e']; lib_ring

include O hdec hchar in
/-- **a checked integer certificate of definiteness.** -/
theorem chkPD_sound (h01 : O.le K.zero K.one) (n s : Nat) (M L : Nat → Nat → Int)
    (D : Nat → Nat) (h : chkPD n s M L D = true) (c : Nat → R)
    (h0 : qf K n (fun i j => castZ K (M i j)) c = K.zero) : ∀ k, k < n → c k = K.zero := by
  have hA := and_left (and_left (and_left h))
  have hB := and_right (and_left (and_left h))
  have hC := and_right (and_left h)
  have hE := and_right h
  have h0' : qf K n (fun i j => K.mul (castN K s) (castZ K (M i j))) c = K.zero := by
    rw [← qf_scale, h0]; lib_ring
  refine qf_definite K O hdec n _ (fun i j => castZ K (L i j)) (fun k => castN K (D k)) (fun i j hi hj => ?_)
    (fun k _ => castN_nn K O h01 (D k)) (fun k hk => ?_) (fun i k hik hk => ?_) (fun k hk => ?_) c h0'
  · have e := of_decide_eq_true (allN_sound _ n (allN_sound _ n hA i hi) j hj)
    have e2 : castZ K (Int.ofNat s * M i j) = castZ K (nsI (fun k => L i k * (Int.ofNat (D k) * L j k)) n) := by rw [e]
    rw [castZ_mul, castZ_nsI] at e2
    refine e2.trans (ns_ext K _ _ n (fun k _ => ?_))
    rw [castZ_mul, castZ_mul]; rfl
  · have e := of_decide_eq_true (allN_sound _ n hB k hk)
    cases hd : D k with
    | zero => rw [hd] at e; exact absurd e (Nat.not_succ_le_zero 0)
    | succ m => exact hchar m
  · have e := of_decide_eq_true (allN_sound _ k (allN_sound _ n hC k hk) i hik)
    show castZ K (L i k) = K.zero
    rw [e]; rfl
  · have e := of_decide_eq_true (allN_sound _ n hE k hk)
    exact fun hz => castZ_ne K hchar _ e (sq_zero K O hdec _ hz)

theorem demo4_pd_chk : chkPD 4 60 hM hL hD = true := by decide

include O hdec hchar in
/-- the 4 × 4 Hilbert form (times 420) is definite in an ordered ring of characteristic zero. -/
theorem demo4_pd (h01 : O.le K.zero K.one) (c : Nat → R) (h0 : qf K 4 (fun i j => castZ K (hM i j)) c = K.zero) :
    ∀ k, k < 4 → c k = K.zero :=
  chkPD_sound K O hdec hchar h01 4 60 hM hL hD demo4_pd_chk c h0

end LibLDLIntDef

#print axioms LibLDLIntDef.castZ_ne
#print axioms LibLDLIntDef.chkPD_sound
#print axioms LibLDLIntDef.demo4_pd_chk
#print axioms LibLDLIntDef.demo4_pd
