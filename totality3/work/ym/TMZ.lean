/-
  ym/TMZ — T45, B1q middle range, Taylor-model route step 2: fixed-point Taylor models over an ordered field.

  Coefficients are pairs of naturals (a, b) with value a − b (the cast is a ring map by lib_ring, no Int lemmas); a model
  (cs, r) at scale S represents x when |S·x − Σ vᵢ uⁱ| ≤ r, for one fixed u with |u| ≤ 1 (t = t₀ + h u).
    abs_add, abs_mul, abs_mono         |·| ≤ e algebra in an ordered ring (sign split as in lib TaylorModel)
    ev_bound                           |Σ vᵢ uⁱ| ≤ Σ (aᵢ + bᵢ)
    rep_add                            sums
    rep_mul2                           products at scale S²: |S²xy − PQ| ≤ r·nb q + r r' + nb p·r'
    round_sound                        back to scale S with coefficientwise errors checked by Nat.ble (no division lemmas)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.ProjMK

namespace TMZ

open YMChain SU2Char Signed

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- |x| ≤ e -/
def AbsLe (e x : R) : Prop := O.le K.zero (K.add e x) ∧ O.le K.zero (K.add e (K.neg x))

theorem nn_add (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) := by
  have := O.add_le_add _ _ _ _ hx hy; rw [K.zero_add] at this; exact this

theorem nn_eq (x y : R) (h : x = y) (hx : O.le K.zero x) : O.le K.zero y := h ▸ hx

theorem abs_add (e e' x x' : R) (h : AbsLe K O e x) (h' : AbsLe K O e' x') : AbsLe K O (K.add e e') (K.add x x') :=
  ⟨nn_eq K O _ _ (by lib_ring) (nn_add K O _ _ h.1 h'.1), nn_eq K O _ _ (by lib_ring) (nn_add K O _ _ h.2 h'.2)⟩

theorem abs_mono (e e' x : R) (h : AbsLe K O e x) (he : O.le K.zero (K.add e' (K.neg e))) : AbsLe K O e' x :=
  ⟨nn_eq K O _ _ (by lib_ring) (nn_add K O _ _ he h.1), nn_eq K O _ _ (by lib_ring) (nn_add K O _ _ he h.2)⟩

theorem abs_mul (A B x y : R) (hx : AbsLe K O A x) (hy : AbsLe K O B y) (hB : O.le K.zero B) :
    AbsLe K O (K.mul A B) (K.mul x y) := by
  cases O.le_total K.zero x with
  | inl h0 =>
    -- A − x ≥ 0, x ≥ 0
    exact ⟨nn_eq K O _ _ (by lib_ring) (nn_add K O _ _ (O.mul_nonneg _ _ hx.2 hB) (O.mul_nonneg _ _ h0 hy.1)),
      nn_eq K O _ _ (by lib_ring) (nn_add K O _ _ (O.mul_nonneg _ _ hx.2 hB) (O.mul_nonneg _ _ h0 hy.2))⟩
  | inr h0 =>
    have n0 := le_neg_of K O x h0
    exact ⟨nn_eq K O _ _ (by lib_ring) (nn_add K O _ _ (O.mul_nonneg _ _ hx.1 hB) (O.mul_nonneg _ _ n0 hy.2)),
      nn_eq K O _ _ (by lib_ring) (nn_add K O _ _ (O.mul_nonneg _ _ hx.1 hB) (O.mul_nonneg _ _ n0 hy.1))⟩

/-! ### pair coefficients and evaluation -/

def vZ (c : Nat × Nat) : R := K.add (cN K c.1) (K.neg (cN K c.2))

def evZ (u : R) : List (Nat × Nat) → R
  | [] => K.zero
  | c :: cs => K.add (vZ K c) (K.mul u (evZ u cs))

def nbZ : List (Nat × Nat) → Nat
  | [] => 0
  | c :: cs => c.1 + c.2 + nbZ cs

variable (h1 : O.le K.zero K.one)

include h1 in
theorem abs_vZ (c : Nat × Nat) : AbsLe K O (cN K (c.1 + c.2)) (vZ K c) := by
  have a := SU2CharExp.cN_nn K O h1 c.1
  have b := SU2CharExp.cN_nn K O h1 c.2
  constructor
  · show O.le K.zero (K.add (cN K (c.1 + c.2)) (K.add (cN K c.1) (K.neg (cN K c.2))))
    rw [cN_add]; exact nn_eq K O _ _ (by lib_ring) (nn_add K O _ _ a a)
  · show O.le K.zero (K.add (cN K (c.1 + c.2)) (K.neg (K.add (cN K c.1) (K.neg (cN K c.2)))))
    rw [cN_add]; exact nn_eq K O _ _ (by lib_ring) (nn_add K O _ _ b b)

include h1 in
theorem ev_bound (u : R) (hu : AbsLe K O K.one u) : ∀ cs, AbsLe K O (cN K (nbZ cs)) (evZ K u cs)
  | [] => by
    show AbsLe K O K.zero K.zero
    exact ⟨nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero), nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero)⟩
  | c :: cs => by
    show AbsLe K O (cN K (c.1 + c.2 + nbZ cs)) (K.add (vZ K c) (K.mul u (evZ K u cs)))
    have m := abs_mul K O _ _ _ _ hu (ev_bound u hu cs) (SU2CharExp.cN_nn K O h1 _)
    have := abs_add K O _ _ _ _ (abs_vZ K O h1 c) m
    rw [cN_add]; rw [K.one_mul] at this; exact this

/-! ### addition and multiplication of coefficient lists -/

def padd (c d : Nat × Nat) : Nat × Nat := (c.1 + d.1, c.2 + d.2)
def pmul (c d : Nat × Nat) : Nat × Nat := (c.1 * d.1 + c.2 * d.2, c.1 * d.2 + c.2 * d.1)

def addZ : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], q => q
  | p, [] => p
  | c :: p, d :: q => padd c d :: addZ p q

def mulZ : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], _ => []
  | c :: p, q => addZ (q.map (pmul c)) ((0, 0) :: mulZ p q)

theorem vZ_padd (c d : Nat × Nat) : vZ K (padd c d) = K.add (vZ K c) (vZ K d) := by
  show K.add (cN K (c.1 + d.1)) (K.neg (cN K (c.2 + d.2))) = _
  rw [cN_add, cN_add]; unfold vZ; lib_ring

theorem vZ_pmul (c d : Nat × Nat) : vZ K (pmul c d) = K.mul (vZ K c) (vZ K d) := by
  show K.add (cN K (c.1 * d.1 + c.2 * d.2)) (K.neg (cN K (c.1 * d.2 + c.2 * d.1))) = _
  rw [cN_add, cN_add, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul]; unfold vZ; lib_ring

theorem ev_addZ (u : R) : ∀ p q, evZ K u (addZ p q) = K.add (evZ K u p) (evZ K u q)
  | [], q => (K.zero_add _).symm
  | c :: p, [] => (DetChain.add_zero' K _).symm
  | c :: p, d :: q => by
    show K.add (vZ K (padd c d)) (K.mul u (evZ K u (addZ p q))) = K.add (K.add (vZ K c) (K.mul u (evZ K u p))) (K.add (vZ K d) (K.mul u (evZ K u q)))
    rw [vZ_padd, ev_addZ u p q]; lib_ring

theorem ev_map_pmul (u : R) (c : Nat × Nat) : ∀ q, evZ K u (q.map (pmul c)) = K.mul (vZ K c) (evZ K u q)
  | [] => (DetChain.mul_zero K _).symm
  | d :: q => by
    show K.add (vZ K (pmul c d)) (K.mul u (evZ K u (q.map (pmul c)))) = K.mul (vZ K c) (K.add (vZ K d) (K.mul u (evZ K u q)))
    rw [vZ_pmul, ev_map_pmul u c q]; lib_ring

theorem ev_mulZ (u : R) (q : List (Nat × Nat)) : ∀ p, evZ K u (mulZ p q) = K.mul (evZ K u p) (evZ K u q)
  | [] => by show K.zero = K.mul K.zero _; rw [K.mul_comm, DetChain.mul_zero]
  | c :: p => by
    show evZ K u (addZ (q.map (pmul c)) ((0, 0) :: mulZ p q)) = K.mul (K.add (vZ K c) (K.mul u (evZ K u p))) (evZ K u q)
    rw [ev_addZ, ev_map_pmul]
    show K.add _ (K.add (vZ K (0, 0)) (K.mul u (evZ K u (mulZ p q)))) = _
    rw [ev_mulZ u q p]
    show K.add _ (K.add (K.add K.zero (K.neg K.zero)) _) = _
    lib_ring

/-! ### models -/

/-- (cs, r) represents x at scale S -/
def Rep (S : Nat) (u x : R) (cs : List (Nat × Nat)) (r : Nat) : Prop :=
  AbsLe K O (cN K r) (K.add (K.mul (cN K S) x) (K.neg (evZ K u cs)))

theorem rep_add (S : Nat) (u x y : R) (p q : List (Nat × Nat)) (r r' : Nat) (hx : Rep K O S u x p r) (hy : Rep K O S u y q r') :
    Rep K O S u (K.add x y) (addZ p q) (r + r') := by
  unfold Rep; rw [ev_addZ, cN_add]
  have := abs_add K O _ _ _ _ hx hy
  exact ⟨nn_eq K O _ _ (by lib_ring) this.1, nn_eq K O _ _ (by lib_ring) this.2⟩

include h1 in
/-- **Products at scale S².** -/
theorem rep_mul2 (S : Nat) (u x y : R) (hu : AbsLe K O K.one u) (p q : List (Nat × Nat)) (r r' : Nat)
    (hx : Rep K O S u x p r) (hy : Rep K O S u y q r') :
    AbsLe K O (cN K (r * nbZ q + r * r' + nbZ p * r'))
      (K.add (K.mul (cN K (S * S)) (K.mul x y)) (K.neg (evZ K u (mulZ p q)))) := by
  rw [ev_mulZ, SU2CharExp.cN_mul]
  have nq := ev_bound K O h1 u hu q
  have np := ev_bound K O h1 u hu p
  have t1 := abs_mul K O _ _ _ _ hx nq (SU2CharExp.cN_nn K O h1 _)
  have t2 := abs_mul K O _ _ _ _ hx hy (SU2CharExp.cN_nn K O h1 _)
  have t3 := abs_mul K O _ _ _ _ np hy (SU2CharExp.cN_nn K O h1 _)
  have := abs_add K O _ _ _ _ (abs_add K O _ _ _ _ t1 t2) t3
  rw [cN_add, cN_add, SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul]
  exact ⟨nn_eq K O _ _ (by lib_ring) this.1, nn_eq K O _ _ (by lib_ring) this.2⟩

/-! ### rounding back to scale S, checked by Nat.ble -/

def eN (S : Nat) (c2 c : Nat × Nat) : Nat :=
  if Nat.ble (c2.1 + S * c.2) (c2.2 + S * c.1) then c2.2 + S * c.1 - (c2.1 + S * c.2) else c2.1 + S * c.2 - (c2.2 + S * c.1)

/-- rounding errors: `rErr S cs cs2` compares the scale-S list cs with the scale-S² list cs2 -/
def rErr (S : Nat) : List (Nat × Nat) → List (Nat × Nat) → Bool × Nat
  | [], cs2 => (true, nbZ cs2)
  | _ :: _, [] => (false, 0)
  | c :: cs, c2 :: cs2 =>
    (Nat.ble (c2.1 + S * c.2) (c2.2 + S * c.1 + eN S c2 c) && (Nat.ble (c2.2 + S * c.1) (c2.1 + S * c.2 + eN S c2 c)
      && (rErr S cs cs2).1), eN S c2 c + (rErr S cs cs2).2)

theorem band (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | exact Bool.noConfusion h

theorem nn_sub_of_le (a b : R) (h : O.le a b) : O.le K.zero (K.add b (K.neg a)) := by
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
  rw [K.add_neg] at this; exact this

include h1 in
theorem abs_of_nat (x y e : Nat) (hx : x ≤ y + e) (hy : y ≤ x + e) :
    AbsLe K O (cN K e) (K.add (cN K x) (K.neg (cN K y))) := by
  have a := nn_sub_of_le K O _ _ (SU2CharExp.cN_mono K O h1 _ _ hx)
  have b := nn_sub_of_le K O _ _ (SU2CharExp.cN_mono K O h1 _ _ hy)
  rw [cN_add] at a b
  exact ⟨nn_eq K O _ _ (by lib_ring) b, nn_eq K O _ _ (by lib_ring) a⟩

include h1 in
theorem rErr_sound (S : Nat) (u : R) (hu : AbsLe K O K.one u) : ∀ (cs cs2 : List (Nat × Nat)) (E : Nat),
    rErr S cs cs2 = (true, E) → AbsLe K O (cN K E) (K.add (evZ K u cs2) (K.neg (K.mul (cN K S) (evZ K u cs))))
  | [], cs2, E, h => by
    have hE : E = nbZ cs2 := (Prod.mk.inj h).2.symm
    rw [hE]
    have := ev_bound K O h1 u hu cs2
    show AbsLe K O _ (K.add (evZ K u cs2) (K.neg (K.mul (cN K S) K.zero)))
    exact ⟨nn_eq K O _ _ (by lib_ring) this.1, nn_eq K O _ _ (by lib_ring) this.2⟩
  | _ :: _, [], _, h => Bool.noConfusion (Prod.mk.inj h).1
  | c :: cs, c2 :: cs2, E, h => by
    have hb := (Prod.mk.inj h).1
    have hE := (Prod.mk.inj h).2
    have ⟨b1, b23⟩ := band _ _ hb
    have ⟨b2, b3⟩ := band _ _ b23
    have ih := rErr_sound S u hu cs cs2 (rErr S cs cs2).2 (by
      show ((rErr S cs cs2).1, (rErr S cs cs2).2) = (true, (rErr S cs cs2).2); rw [b3])
    have e0 := abs_of_nat K O h1 _ _ _ (Nat.le_of_ble_eq_true b1) (Nat.le_of_ble_eq_true b2)
    have m := abs_mul K O _ _ _ _ hu ih (SU2CharExp.cN_nn K O h1 _)
    have t := abs_add K O _ _ _ _ e0 m
    rw [← hE, cN_add]
    show AbsLe K O _ (K.add (K.add (vZ K c2) (K.mul u (evZ K u cs2))) (K.neg (K.mul (cN K S) (K.add (vZ K c) (K.mul u (evZ K u cs))))))
    unfold vZ
    rw [cN_add, cN_add, SU2CharExp.cN_mul, SU2CharExp.cN_mul] at t
    exact ⟨nn_eq K O _ _ (by lib_ring) t.1, nn_eq K O _ _ (by lib_ring) t.2⟩

include h1 in
theorem cN_succ_ne (h10 : K.one ≠ K.zero) (s : Nat) : cN K (s + 1) ≠ K.zero := by
  intro e
  have a : O.le K.one (cN K (s + 1)) := by
    have := O.add_le_add _ _ _ _ (O.le_refl K.one) (SU2CharExp.cN_nn K O h1 s)
    rw [DetChain.add_zero'] at this; exact this
  rw [e] at a
  exact h10 (O.le_antisymm _ _ a h1)

include h1 in
/-- **Rounding:** a model at scale S² plus a checked rounding certificate gives a model at scale S. -/
theorem round_sound (h10 : K.one ≠ K.zero) (S : Nat) (hS : 1 ≤ S) (u x : R) (hu : AbsLe K O K.one u)
    (cs2 cs : List (Nat × Nat)) (R2 E r : Nat)
    (hR : AbsLe K O (cN K R2) (K.add (K.mul (cN K (S * S)) x) (K.neg (evZ K u cs2))))
    (hE : rErr S cs cs2 = (true, E)) (hb : Nat.ble (R2 + E) (S * r) = true) : Rep K O S u x cs r := by
  have t := abs_add K O _ _ _ _ hR (rErr_sound K O h1 S u hu cs cs2 E hE)
  have t2 := abs_mono K O _ _ _ t (nn_sub_of_le K O _ _ (by rw [← cN_add]; exact SU2CharExp.cN_mono K O h1 _ _ (Nat.le_of_ble_eq_true hb)))
  rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul] at t2
  obtain ⟨s, hs⟩ : ∃ s, S = s + 1 := ⟨S - 1, (Nat.succ_pred_eq_of_pos hS).symm⟩
  have pS := SU2CharExp.cN_nn K O h1 S
  have nS : cN K S ≠ K.zero := by rw [hs]; exact cN_succ_ne K O h1 h10 s
  constructor
  · apply O.pos_cancel _ _ _ pS nS
    rw [K.mul_comm K.zero, DetChain.mul_zero]
    exact nn_eq K O _ _ (by lib_ring) t2.1
  · apply O.pos_cancel _ _ _ pS nS
    rw [K.mul_comm K.zero, DetChain.mul_zero]
    exact nn_eq K O _ _ (by lib_ring) t2.2

end TMZ

#print axioms TMZ.rep_mul2
#print axioms TMZ.round_sound
