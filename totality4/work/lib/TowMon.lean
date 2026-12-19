/-
  lib/TowMon.lean — T46 shared library: coefficients of 1, of integer multiples and of variable powers in the tower
  Z[X_0, …, X_(m−1)] (second part of path (a) of the open step L-WITTPOLY; lib/TowCoef).
    zb m e                 e j = 0 for all j < m (a Bool)
    coefT_one              coefT 1 e = 1 if zb m e, else 0
    coefT_castN, coefT_castZ      coefT (c · a) e = c · coefT a e
    setE e i v             e with e i replaced by v
    coefT_pow              coefT (X_i^a · Q) e = coefT Q (e with e_i − a) if a ≤ e_i, else 0   (i < m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TowCoef

namespace LibTowMon
open DetChain LibRing LibZp LibPoly LibSylvRes LibCfMul LibSylvScal LibCfRing LibPolyNorm LibPolyCRing LibPolyEv
  LibFrobTower LibTowCoef LibCastZ

variable {k : Nat} (hp : Prime1 (k + 1))

/-- e j = 0 for all j < m. -/
def zb : Nat → (Nat → Nat) → Bool
  | 0, _ => true
  | m + 1, e => Nat.beq (e m) 0 && zb m e

/-- **The coefficients of 1.** -/
theorem coefT_one : ∀ (m : Nat) (e : Nat → Nat), coefT hp m (tw hp m).K.one e = cond (zb m e) 1 0
  | 0, _ => rfl
  | m + 1, e => by
    letI := (tw hp m).dec
    show coefT hp m (cf (tw hp m).K (emb (tw hp m).K [(tw hp m).K.one]).1 (e m)) e = cond (Nat.beq (e m) 0 && zb m e) 1 0
    rw [val_emb]
    cases h : e m with
    | zero => exact coefT_one m e
    | succ j => exact coefT_zero hp m e

/-- **Integer multiples (natural numbers).** -/
theorem coefT_castN (m : Nat) (a : (tw hp m).T) (e : Nat → Nat) : ∀ n : Nat,
    coefT hp m ((tw hp m).K.mul (castN (tw hp m).K n) a) e = Int.ofNat n * coefT hp m a e
  | 0 => by
    rw [show (tw hp m).K.mul (castN (tw hp m).K 0) a = (tw hp m).K.zero by
      show (tw hp m).K.mul (tw hp m).K.zero a = _; generalize a = u; lib_ring, coefT_zero]
    show (0 : Int) = 0 * _; lib_int
  | n + 1 => by
    rw [show (tw hp m).K.mul (castN (tw hp m).K (n + 1)) a = (tw hp m).K.add a ((tw hp m).K.mul (castN (tw hp m).K n) a) by
      show (tw hp m).K.mul ((tw hp m).K.add (tw hp m).K.one (castN (tw hp m).K n)) a = _
      generalize castN (tw hp m).K n = c; generalize a = u; lib_ring, coefT_add, coefT_castN m a e n]
    generalize coefT hp m a e = u
    show u + Int.ofNat n * u = Int.ofNat (n + 1) * u
    rw [show Int.ofNat (n + 1) = Int.ofNat n + 1 from rfl]
    lib_int

/-- **Integer multiples.** -/
theorem coefT_castZ (m : Nat) (a : (tw hp m).T) (e : Nat → Nat) : ∀ c : Int,
    coefT hp m ((tw hp m).K.mul (castZ (tw hp m).K c) a) e = c * coefT hp m a e
  | Int.ofNat n => coefT_castN hp m a e n
  | Int.negSucc n => by
    rw [show (tw hp m).K.mul (castZ (tw hp m).K (Int.negSucc n)) a = (tw hp m).K.neg ((tw hp m).K.mul (castN (tw hp m).K (n + 1)) a) by
      show (tw hp m).K.mul ((tw hp m).K.neg (castN (tw hp m).K (n + 1))) a = _
      generalize castN (tw hp m).K (n + 1) = c; generalize a = u; lib_ring, coefT_neg, coefT_castN]
    generalize coefT hp m a e = u
    show -(Int.ofNat (n + 1) * u) = Int.negSucc n * u
    rw [show Int.negSucc n = -Int.ofNat (n + 1) from rfl]
    lib_int

/-- e with e i replaced by v. -/
def setE (e : Nat → Nat) (i v : Nat) : Nat → Nat := fun j => cond (Nat.beq j i) v (e j)

theorem setE_self (e : Nat → Nat) (i v : Nat) : setE e i v i = v := by
  show cond (Nat.beq i i) v (e i) = v; rw [beq_self]; rfl

theorem setE_ne (e : Nat → Nat) (i v j : Nat) (h : Nat.beq j i = false) : setE e i v j = e j := by
  show cond (Nat.beq j i) v (e j) = e j; rw [h]; rfl

theorem setE_id (e : Nat → Nat) (i j : Nat) : setE e i (e i) j = e j := by
  show cond (Nat.beq j i) (e i) (e j) = e j
  cases h : Nat.beq j i with
  | true => rw [Nat.eq_of_beq_eq_true h]; rfl
  | false => rfl

theorem setE_inc (e : Nat → Nat) (i d j : Nat) : setE e i (d + 1) j = incE (setE e i d) i j := by
  show cond (Nat.beq j i) (d + 1) (e j) = cond (Nat.beq j i) (cond (Nat.beq j i) d (e j) + 1) (cond (Nat.beq j i) d (e j))
  cases Nat.beq j i <;> rfl

theorem setE_setE (e : Nat → Nat) (i u v j : Nat) : setE (setE e i u) i v j = setE e i v j := by
  show cond (Nat.beq j i) v (cond (Nat.beq j i) u (e j)) = cond (Nat.beq j i) v (e j)
  cases Nat.beq j i <;> rfl

theorem sub_succ_eq : ∀ (n a : Nat), a + 1 ≤ n → n - a = (n - (a + 1)) + 1
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, 0, _ => by rw [Nat.sub_zero, Nat.succ_sub_succ, Nat.sub_zero]
  | n + 1, a + 1, h => by
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact sub_succ_eq n a (Nat.le_of_succ_le_succ h)

/-- **Multiplying by a power of X_i shifts the exponent of X_i.** -/
theorem coefT_pow (m i : Nat) (hi : i < m) : ∀ (a : Nat) (Q : (tw hp m).T) (e : Nat → Nat),
    coefT hp m ((tw hp m).K.mul (pw (tw hp m).K (vr hp m i) a) Q) e =
      cond (Nat.ble a (e i)) (coefT hp m Q (setE e i (e i - a))) 0
  | 0, Q, e => by
    rw [show (tw hp m).K.mul (pw (tw hp m).K (vr hp m i) 0) Q = Q by
      show (tw hp m).K.mul (tw hp m).K.one Q = Q; generalize Q = u; lib_ring]
    show coefT hp m Q e = coefT hp m Q (setE e i (e i - 0))
    exact coefT_ext hp m Q _ _ (fun j _ => (setE_id e i j).symm)
  | a + 1, Q, e => by
    rw [show (tw hp m).K.mul (pw (tw hp m).K (vr hp m i) (a + 1)) Q =
        (tw hp m).K.mul (pw (tw hp m).K (vr hp m i) a) ((tw hp m).K.mul (vr hp m i) Q) by
      show (tw hp m).K.mul ((tw hp m).K.mul (pw (tw hp m).K (vr hp m i) a) (vr hp m i)) Q = _
      generalize pw (tw hp m).K (vr hp m i) a = P; generalize vr hp m i = X; generalize Q = u; lib_ring]
    rw [coefT_pow m i hi a]
    cases Nat.lt_or_ge (e i) (a + 1) with
    | inl hl =>
      have h1 : Nat.ble (a + 1) (e i) = false := by
        cases hb : Nat.ble (a + 1) (e i) with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt hl)
      rw [h1]
      cases Nat.lt_or_ge (e i) a with
      | inl hl2 =>
        have h2 : Nat.ble a (e i) = false := by
          cases hb : Nat.ble a (e i) with
          | false => rfl
          | true => exact absurd (Nat.le_of_ble_eq_true hb) (Nat.not_le_of_gt hl2)
        rw [h2]; rfl
      | inr hg2 =>
        have he : e i = a := Nat.le_antisymm (Nat.le_of_lt_succ hl) hg2
        rw [Nat.ble_eq_true_of_le hg2]
        show coefT hp m _ (setE e i (e i - a)) = 0
        rw [he, Nat.sub_self]
        exact (coefT_var hp m i hi Q _).2 (setE_self e i 0)
    | inr hg =>
      rw [Nat.ble_eq_true_of_le (Nat.le_of_succ_le hg), Nat.ble_eq_true_of_le hg]
      show coefT hp m _ (setE e i (e i - a)) = coefT hp m Q (setE e i (e i - (a + 1)))
      rw [sub_succ_eq (e i) a hg]
      rw [coefT_ext hp m _ _ (incE (setE e i (e i - (a + 1))) i) (fun j _ => setE_inc e i _ j)]
      exact (coefT_var hp m i hi Q _).1

end LibTowMon

#print axioms LibTowMon.zb
#print axioms LibTowMon.coefT_one
#print axioms LibTowMon.coefT_castN
#print axioms LibTowMon.coefT_castZ
#print axioms LibTowMon.setE
#print axioms LibTowMon.setE_self
#print axioms LibTowMon.setE_ne
#print axioms LibTowMon.setE_id
#print axioms LibTowMon.setE_inc
#print axioms LibTowMon.setE_setE
#print axioms LibTowMon.sub_succ_eq
#print axioms LibTowMon.coefT_pow
