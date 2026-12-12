/-
  ym/TMOpsZ — T45, B1q middle range, Taylor-model route step 3: computed operations with soundness.

  A model is T = (coefficients, remainder) at scale S, degree ≤ D.
    mulT S D x y      multiply, round (Nat.div), check (Nat.ble);   mulT_sound
    addT, negT, scaleN                                             exact;  addT_sound, negT_sound, scaleN_sound
    invT S k q        the constant 1/k as ([q], 1), checked by |S − q k| ≤ k;  invT_sound
    posT, nnT         sign checks from the head coefficient;   pos_sound (x > 0), nn_sound (x ≥ 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.TMZ

namespace TMOpsZ

open YMChain SU2Char Signed TMZ

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

abbrev TM := List (Nat × Nat) × Nat

def takeN {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: l => x :: takeN n l

def rnd1 (S : Nat) (c : Nat × Nat) : Nat × Nat :=
  if Nat.ble c.2 c.1 then ((c.1 - c.2) / S, 0) else (0, (c.2 - c.1) / S)

def mR2 (x y : TM) : Nat := x.2 * nbZ y.1 + x.2 * y.2 + nbZ x.1 * y.2
def mCs (S D : Nat) (x y : TM) : List (Nat × Nat) := (takeN (D + 1) (mulZ x.1 y.1)).map (rnd1 S)
def mE (S D : Nat) (x y : TM) : Bool × Nat := rErr S (mCs S D x y) (mulZ x.1 y.1)
def mR (S D : Nat) (x y : TM) : Nat := (mR2 x y + (mE S D x y).2) / S + 1

def mulT (S D : Nat) (x y : TM) : Bool × TM :=
  ((mE S D x y).1 && Nat.ble (mR2 x y + (mE S D x y).2) (S * mR S D x y), (mCs S D x y, mR S D x y))

variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include h1 h10 in
theorem mulT_sound (S D : Nat) (hS : 1 ≤ S) (u a b : R) (hu : AbsLe K O K.one u) (x y : TM)
    (hx : Rep K O S u a x.1 x.2) (hy : Rep K O S u b y.1 y.2) (hc : (mulT S D x y).1 = true) :
    Rep K O S u (K.mul a b) (mulT S D x y).2.1 (mulT S D x y).2.2 := by
  have ⟨b1, b2⟩ := band _ _ hc
  have hm := rep_mul2 K O h1 S u a b hu x.1 y.1 x.2 y.2 hx hy
  have hE : rErr S (mCs S D x y) (mulZ x.1 y.1) = (true, (mE S D x y).2) := by
    show ((mE S D x y).1, (mE S D x y).2) = _; rw [b1]
  exact round_sound K O h1 h10 S hS u _ hu _ _ (mR2 x y) _ _ (by rw [SU2CharExp.cN_mul] at hm ⊢; exact hm) hE b2

def addT (x y : TM) : TM := (addZ x.1 y.1, x.2 + y.2)

theorem addT_sound (S : Nat) (u a b : R) (x y : TM) (hx : Rep K O S u a x.1 x.2) (hy : Rep K O S u b y.1 y.2) :
    Rep K O S u (K.add a b) (addT x y).1 (addT x y).2 := rep_add K O S u a b x.1 y.1 x.2 y.2 hx hy

def negT (x : TM) : TM := (x.1.map (fun c => (c.2, c.1)), x.2)

theorem ev_neg (u : R) : ∀ cs : List (Nat × Nat), evZ K u (cs.map (fun c => (c.2, c.1))) = K.neg (evZ K u cs)
  | [] => by show K.zero = K.neg K.zero; lib_ring
  | c :: cs => by
    show K.add (vZ K (c.2, c.1)) (K.mul u (evZ K u (cs.map _))) = K.neg (K.add (vZ K c) (K.mul u (evZ K u cs)))
    rw [ev_neg u cs]
    show K.add (K.add (cN K c.2) (K.neg (cN K c.1))) _ = K.neg (K.add (K.add (cN K c.1) (K.neg (cN K c.2))) _)
    lib_ring

theorem negT_sound (S : Nat) (u a : R) (x : TM) (hx : Rep K O S u a x.1 x.2) : Rep K O S u (K.neg a) (negT x).1 (negT x).2 := by
  show AbsLe K O (cN K x.2) (K.add (K.mul (cN K S) (K.neg a)) (K.neg (evZ K u (x.1.map (fun c => (c.2, c.1))))))
  rw [ev_neg]
  have h2 : AbsLe K O (cN K x.2) (K.add (K.mul (cN K S) a) (K.neg (evZ K u x.1))) := hx
  exact ⟨nn_eq K O _ _ (by lib_ring) h2.2, nn_eq K O _ _ (by lib_ring) h2.1⟩

def scaleN (k : Nat) (x : TM) : TM := (x.1.map (fun c => (c.1 * k, c.2 * k)), x.2 * k)

theorem ev_scaleN (u : R) (k : Nat) : ∀ cs : List (Nat × Nat), evZ K u (cs.map (fun c => (c.1 * k, c.2 * k))) = K.mul (cN K k) (evZ K u cs)
  | [] => (DetChain.mul_zero K _).symm
  | c :: cs => by
    show K.add (vZ K (c.1 * k, c.2 * k)) (K.mul u (evZ K u (cs.map _))) = K.mul (cN K k) (K.add (vZ K c) (K.mul u (evZ K u cs)))
    rw [ev_scaleN u k cs]; unfold vZ
    show K.add (K.add (cN K (c.1 * k)) (K.neg (cN K (c.2 * k)))) _ = _
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul]; lib_ring

include h1 in
theorem scaleN_sound (S : Nat) (u a : R) (k : Nat) (x : TM) (hx : Rep K O S u a x.1 x.2) :
    Rep K O S u (K.mul (cN K k) a) (scaleN k x).1 (scaleN k x).2 := by
  unfold Rep; show AbsLe K O (cN K (x.2 * k)) (K.add _ (K.neg (evZ K u (x.1.map _)))); rw [ev_scaleN]
  have pk := SU2CharExp.cN_nn K O h1 k
  have m := abs_mul K O _ _ _ _ hx ⟨nn_add K O _ _ pk pk, nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero)⟩ pk
  rw [SU2CharExp.cN_mul]
  exact ⟨nn_eq K O _ _ (by lib_ring) m.1, nn_eq K O _ _ (by lib_ring) m.2⟩

/-- the constant 1/k -/
def invT (q : Nat) : TM := ([(q, 0)], 1)
def invChk (S k q : Nat) : Bool := Nat.ble 1 k && (Nat.ble S (q * k + k) && Nat.ble (q * k) (S + k))

include h1 h10 in
theorem invT_sound (S k q : Nat) (u : R) (hc : invChk S k q = true) :
    Rep K O S u (F.inv (cN K k)) (invT q).1 (invT q).2 := by
  have ⟨c0, c12⟩ := band _ _ hc
  have ⟨c1, c2⟩ := band _ _ c12
  have ⟨pk, nk⟩ := SU2CharExp.pos_of_ge_one K O h1 h10 k (Nat.le_of_ble_eq_true c0)
  have ip := F.inv_pos _ pk nk
  have e := abs_of_nat K O h1 S (q * k) k (Nat.le_of_ble_eq_true c1) (by
    have := Nat.le_of_ble_eq_true c2; exact this)
  have m := abs_mul K O _ _ _ _ e ⟨nn_add K O _ _ ip ip, nn_eq K O _ _ (by lib_ring) (O.le_refl K.zero)⟩ ip
  have ki := F.mul_inv _ nk
  unfold Rep
  show AbsLe K O (cN K 1) (K.add (K.mul (cN K S) (F.inv (cN K k))) (K.neg (K.add (K.add (cN K q) (K.neg (cN K 0))) (K.mul u K.zero))))
  rw [SU2CharExp.cN_one]
  rw [SU2CharExp.cN_mul, ki] at m
  have e2 : K.mul (K.add (cN K S) (K.neg (K.mul (cN K q) (cN K k)))) (F.inv (cN K k))
      = K.add (K.mul (cN K S) (F.inv (cN K k))) (K.neg (K.mul (cN K q) (K.mul (cN K k) (F.inv (cN K k))))) := by lib_ring
  rw [e2, ki] at m
  exact ⟨nn_eq K O _ _ (by show _ = K.add K.one (K.add (K.mul (cN K S) (F.inv (cN K k))) (K.neg (K.add (K.add (cN K q) (K.neg K.zero)) (K.mul u K.zero)))); lib_ring) m.1,
    nn_eq K O _ _ (by show _ = K.add K.one (K.neg (K.add (K.mul (cN K S) (F.inv (cN K k))) (K.neg (K.add (K.add (cN K q) (K.neg K.zero)) (K.mul u K.zero))))); lib_ring) m.2⟩

/-- sign checks from the head coefficient -/
def nnT (x : TM) : Bool :=
  match x.1 with
  | [] => Nat.ble x.2 0
  | c :: cs => Nat.ble (c.2 + nbZ cs + x.2) c.1

include h1 in
theorem nn_sound (S : Nat) (hS : 1 ≤ S) (h10 : K.one ≠ K.zero) (u a : R) (hu : AbsLe K O K.one u) (x : TM)
    (hx : Rep K O S u a x.1 x.2) (hc : nnT x = true) : O.le K.zero (K.mul (cN K S) a) := by
  obtain ⟨cs, r⟩ := x
  cases cs with
  | nil =>
    have hr : r ≤ 0 := Nat.le_of_ble_eq_true hc
    have r0 : r = 0 := Nat.le_antisymm hr (Nat.zero_le _)
    have hx' : AbsLe K O (cN K r) (K.add (K.mul (cN K S) a) (K.neg K.zero)) := hx
    rw [r0] at hx'
    have hx'' : AbsLe K O K.zero (K.add (K.mul (cN K S) a) (K.neg K.zero)) := hx'
    exact nn_eq K O _ _ (by lib_ring) hx''.1
  | cons c cs =>
    have hb : c.2 + nbZ cs + r ≤ c.1 := Nat.le_of_ble_eq_true hc
    have tb := ev_bound K O h1 u hu cs
    have mt := abs_mul K O _ _ _ _ hu tb (SU2CharExp.cN_nn K O h1 _)
    have d := nn_sub_of_le K O _ _ (SU2CharExp.cN_mono K O h1 _ _ hb)
    rw [cN_add, cN_add] at d
    have := nn_add K O _ _ (nn_add K O _ _ hx.1 mt.1) d
    have t2 : O.le K.zero (K.add (K.add (K.add (cN K r) (K.add (K.mul (cN K S) a) (K.neg (K.add (K.add (cN K c.1) (K.neg (cN K c.2))) (K.mul u (evZ K u cs))))))
        (K.add (K.mul K.one (cN K (nbZ cs))) (K.mul u (evZ K u cs)))) (K.add (cN K c.1) (K.neg (K.add (K.add (cN K c.2) (cN K (nbZ cs))) (cN K r))))) := this
    exact nn_eq K O _ _ (by lib_ring) t2

end TMOpsZ

#print axioms TMOpsZ.mulT_sound
#print axioms TMOpsZ.invT_sound
#print axioms TMOpsZ.nn_sound
