/-
  lib/BernInterval.lean — T46 shared library (G1874): the Bernstein check of lib/BernCheck on any rational interval
  L/q ≤ x ≤ (L + s)/q (q, s ≥ 1), over every ordered ring with 1 ≠ 0. All transforms are computable on integer lists.

    smul, mulLin, shift    c·T,  (y + L)·T,  T(y + L)          (Taylor shift)
    scl a q                a_i q^(e−i)        (pev (scl a q) y = hev a y q)
    sclUp b s              b_i s^i
    ivl a q L s            the list whose Bernstein form is checked: sclUp (shift (scl a q) L) s
    pev_addL, pev_smul, pev_mulLin, pev_shift, pev_scl, hev_q, hev_sclUp
    bern_ivl               allNN (elevN r (bern (ivl a q L s))) ⇒ L ≤ qx ≤ L + s ⇒ 0 ≤ Σ a_i x^i
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernCheck

namespace LibBernInterval
open DetChain LibRing YMChain LibBernCheck

def powI (q : Int) : Nat → Int
  | 0 => 1
  | n + 1 => powI q n * q

def smul (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: smul c as

def mulLin (L : Int) (T : List Int) : List Int := addL (0 :: T) (smul L T)

def shift (L : Int) : List Int → List Int
  | [] => []
  | a :: rest => addL [a] (mulLin L (shift L rest))

def scl (q : Int) : List Int → List Int
  | [] => []
  | a :: rest => (a * powI q rest.length) :: scl q rest

def sclUp (s : Int) : List Int → List Int
  | [] => []
  | b :: rest => b :: smul s (sclUp s rest)

def ivl (a : List Int) (q L s : Int) : List Int := sclUp s (shift L (scl q a))

section
variable {R : Type} (K : CRing R)

theorem castZ_powI (q : Int) : ∀ n, castZ K (powI q n) = pw K (castZ K q) n
  | 0 => by show K.add K.one K.zero = K.one; lib_ring
  | n + 1 => by
    show castZ K (powI q n * q) = K.mul (pw K (castZ K q) n) (castZ K q)
    rw [LibCastZ.castZ_mul, castZ_powI q n]

theorem pev_addL : ∀ (a b : List Int) (x : R), pev K (addL a b) x = K.add (pev K a x) (pev K b x)
  | [], b, x => by show pev K b x = K.add K.zero _; lib_ring
  | a :: as, [], x => by
    show pev K (a :: as) x = K.add (pev K (a :: as) x) K.zero
    generalize pev K (a :: as) x = P; lib_ring
  | a :: as, b :: bs, x => by
    show K.add (castZ K (a + b)) (K.mul x (pev K (addL as bs) x))
      = K.add (K.add (castZ K a) (K.mul x (pev K as x))) (K.add (castZ K b) (K.mul x (pev K bs x)))
    rw [LibCastZ.castZ_add, pev_addL as bs x]
    generalize castZ K a = A; generalize castZ K b = B; generalize pev K as x = P; generalize pev K bs x = Q; lib_ring

theorem pev_smul (c : Int) : ∀ (T : List Int) (x : R), pev K (smul c T) x = K.mul (castZ K c) (pev K T x)
  | [], _ => by show K.zero = K.mul _ K.zero; lib_ring
  | a :: as, x => by
    show K.add (castZ K (c * a)) (K.mul x (pev K (smul c as) x)) = K.mul (castZ K c) (K.add (castZ K a) (K.mul x (pev K as x)))
    rw [LibCastZ.castZ_mul, pev_smul c as x]
    generalize castZ K a = A; generalize castZ K c = C; generalize pev K as x = P; lib_ring

theorem pev_mulLin (L : Int) (T : List Int) (x : R) :
    pev K (mulLin L T) x = K.mul (K.add x (castZ K L)) (pev K T x) := by
  unfold mulLin
  rw [pev_addL, pev_smul]
  show K.add (K.add K.zero (K.mul x (pev K T x))) _ = _
  generalize pev K T x = P; generalize castZ K L = C; lib_ring

/-- **Taylor shift:** pev (shift L a) y = pev a (y + L). -/
theorem pev_shift (L : Int) : ∀ (a : List Int) (y : R), pev K (shift L a) y = pev K a (K.add y (castZ K L))
  | [], _ => rfl
  | a :: rest, y => by
    show pev K (addL [a] (mulLin L (shift L rest))) y = K.add (castZ K a) (K.mul (K.add y (castZ K L)) (pev K rest _))
    rw [pev_addL, pev_mulLin, pev_shift L rest y]
    show K.add (K.add (castZ K a) (K.mul y K.zero)) _ = _
    generalize castZ K a = A; generalize pev K rest (K.add y (castZ K L)) = P; generalize castZ K L = C; lib_ring

theorem pev_scl (q : Int) : ∀ (a : List Int) (y : R), pev K (scl q a) y = hev K a y (castZ K q)
  | [], _ => rfl
  | a :: rest, y => by
    show K.add (castZ K (a * powI q rest.length)) (K.mul y (pev K (scl q rest) y)) = _
    rw [LibCastZ.castZ_mul, castZ_powI, pev_scl q rest y]; rfl

/-- **q·hev a (q x) q = q^(len a)·Σ a_i x^i.** -/
theorem hev_q (Q : R) : ∀ (a : List Int) (x : R), K.mul Q (hev K a (K.mul Q x) Q) = K.mul (pw K Q a.length) (pev K a x)
  | [], _ => by show K.mul Q K.zero = K.mul K.one K.zero; lib_ring
  | a :: rest, x => by
    show K.mul Q (K.add (K.mul (castZ K a) (pw K Q rest.length)) (K.mul (K.mul Q x) (hev K rest (K.mul Q x) Q)))
      = K.mul (K.mul (pw K Q rest.length) Q) (K.add (castZ K a) (K.mul x (pev K rest x)))
    have ih := hev_q Q rest x
    rw [show K.mul Q (K.add (K.mul (castZ K a) (pw K Q rest.length)) (K.mul (K.mul Q x) (hev K rest (K.mul Q x) Q)))
        = K.add (K.mul (K.mul (castZ K a) (pw K Q rest.length)) Q) (K.mul (K.mul Q x) (K.mul Q (hev K rest (K.mul Q x) Q))) by
      generalize hev K rest (K.mul Q x) Q = H; generalize castZ K a = A; generalize pw K Q rest.length = P; lib_ring, ih]
    generalize castZ K a = A; generalize pw K Q rest.length = P; generalize pev K rest x = V; lib_ring

theorem hev_smul (c : Int) (u p : R) : ∀ T : List Int, hev K (smul c T) u p = K.mul (castZ K c) (hev K T u p)
  | [] => by show K.zero = K.mul _ K.zero; lib_ring
  | a :: as => by
    have hl : (smul c as).length = as.length := len_smul as
    show K.add (K.mul (castZ K (c * a)) (pw K p (smul c as).length)) (K.mul u (hev K (smul c as) u p))
      = K.mul (castZ K c) (K.add (K.mul (castZ K a) (pw K p as.length)) (K.mul u (hev K as u p)))
    rw [hl, LibCastZ.castZ_mul, hev_smul c u p as]
    generalize castZ K a = A; generalize castZ K c = C; generalize pw K p as.length = P; generalize hev K as u p = H; lib_ring
where
  len_smul : ∀ T : List Int, (smul c T).length = T.length
    | [] => rfl
    | _ :: as => congrArg Nat.succ (len_smul as)

theorem len_sclUp (s : Int) : ∀ T : List Int, (sclUp s T).length = T.length
  | [] => rfl
  | _ :: as => congrArg Nat.succ ((hev_smul.len_smul s (sclUp s as)).trans (len_sclUp s as))

/-- **S·hev (sclUp b s) u S = S^(len b)·Σ b_i u^i** (S = s). -/
theorem hev_sclUp (s : Int) (u : R) : ∀ b : List Int,
    K.mul (castZ K s) (hev K (sclUp s b) u (castZ K s)) = K.mul (pw K (castZ K s) b.length) (pev K b u)
  | [] => by show K.mul _ K.zero = K.mul K.one K.zero; lib_ring
  | b :: rest => by
    have hl : (smul s (sclUp s rest)).length = rest.length :=
      (hev_smul.len_smul s (sclUp s rest)).trans (len_sclUp s rest)
    show K.mul (castZ K s) (K.add (K.mul (castZ K b) (pw K (castZ K s) (smul s (sclUp s rest)).length))
        (K.mul u (hev K (smul s (sclUp s rest)) u (castZ K s))))
      = K.mul (K.mul (pw K (castZ K s) rest.length) (castZ K s)) (K.add (castZ K b) (K.mul u (pev K rest u)))
    rw [hl, hev_smul]
    have ih := hev_sclUp s u rest
    rw [show K.mul (castZ K s) (K.add (K.mul (castZ K b) (pw K (castZ K s) rest.length))
          (K.mul u (K.mul (castZ K s) (hev K (sclUp s rest) u (castZ K s)))))
        = K.add (K.mul (K.mul (castZ K b) (pw K (castZ K s) rest.length)) (castZ K s))
          (K.mul (K.mul u (castZ K s)) (K.mul (castZ K s) (hev K (sclUp s rest) u (castZ K s)))) by
      generalize hev K (sclUp s rest) u (castZ K s) = H; generalize castZ K b = B; generalize castZ K s = S;
      generalize pw K (castZ K s) rest.length = P; lib_ring, ih]
    generalize castZ K b = B; generalize castZ K s = S; generalize pw K S rest.length = P; generalize pev K rest u = V; lib_ring

variable (O : ORing K) (h10 : K.one ≠ K.zero)

include O h10 in
theorem castN_succ_ne (n : Nat) : castN K (n + 1) ≠ K.zero := fun h => by
  have h1 : O.le K.zero K.one := LibLCHeat.zero_le_one K O
  have hn := LibLCHeat.castN_nonneg K O n
  have e : K.one = K.neg (castN K n) := by
    have : K.add K.one (castN K n) = K.zero := h
    rw [show K.one = K.add (K.add K.one (castN K n)) (K.neg (castN K n)) by generalize castN K n = c; lib_ring, this]; lib_ring
  have h2 := O.add_le_add _ _ _ _ hn (O.le_refl (K.neg (castN K n)))
  rw [show K.add (castN K n) (K.neg (castN K n)) = K.zero by generalize castN K n = c; lib_ring,
    show K.add K.zero (K.neg (castN K n)) = K.one by rw [e]; lib_ring] at h2
  exact h10 (O.le_antisymm _ _ h2 h1)

include h10 in
theorem pw_pos (Q : R) (hQ : O.le K.zero Q) (hQ0 : Q ≠ K.zero) : ∀ n, pw K Q n ≠ K.zero
  | 0 => h10
  | n + 1 => fun h => by
    have h' : K.mul Q (pw K Q n) = K.zero := by
      rw [show K.mul Q (pw K Q n) = K.mul (pw K Q n) Q by lib_ring]; exact h
    exact pw_pos Q hQ hQ0 n (O.pos_mul_eq_zero _ _ hQ hQ0 h')

theorem cancel_nn (c y : R) (hc : O.le K.zero c) (hc0 : c ≠ K.zero) (h : O.le K.zero (K.mul c y)) : O.le K.zero y := by
  refine O.pos_cancel _ _ c hc hc0 ?_
  rw [show K.mul K.zero c = K.zero by lib_ring, show K.mul y c = K.mul c y by lib_ring]; exact h

include h10 in
/-- **Bernstein check on L/q ≤ x ≤ (L + s)/q:** 0 ≤ Σ a_i x^i. -/
theorem bern_ivl (a : List Int) (qn sn : Nat) (L : Int) (r : Nat)
    (hl : allNN (elevN r (bern (ivl a (Int.ofNat (qn + 1)) L (Int.ofNat (sn + 1))))) = true) (x : R)
    (hlo : O.le K.zero (K.add (K.mul (castN K (qn + 1)) x) (K.neg (castZ K L))))
    (hhi : O.le K.zero (K.add (K.add (castZ K L) (castN K (sn + 1))) (K.neg (K.mul (castN K (qn + 1)) x)))) :
    O.le K.zero (pev K a x) := by
  let Q := castN K (qn + 1)
  let S := castN K (sn + 1)
  let u := K.add (K.mul Q x) (K.neg (castZ K L))
  let v := K.add (K.add (castZ K L) S) (K.neg (K.mul Q x))
  have hQ : O.le K.zero Q := LibLCHeat.castN_nonneg K O _
  have hS : O.le K.zero S := LibLCHeat.castN_nonneg K O _
  have hQ0 : Q ≠ K.zero := castN_succ_ne K O h10 qn
  have hS0 : S ≠ K.zero := castN_succ_ne K O h10 sn
  have huv : K.add u v = S := by
    show K.add (K.add (K.mul Q x) (K.neg (castZ K L))) (K.add (K.add (castZ K L) S) (K.neg (K.mul Q x))) = S
    generalize K.mul Q x = A; generalize castZ K L = C; lib_ring
  have h := ev_nn K O u v hlo hhi _ hl
  rw [ev_elevN, ev_bern, huv] at h
  -- h : 0 ≤ S^r · hev (ivl …) u S
  have h2 : O.le K.zero (K.mul S (K.mul (pw K S r) (hev K (ivl a (Int.ofNat (qn + 1)) L (Int.ofNat (sn + 1))) u S))) :=
    O.mul_nonneg _ _ hS h
  have eS : castZ K (Int.ofNat (sn + 1)) = S := rfl
  have eQ : castZ K (Int.ofNat (qn + 1)) = Q := rfl
  have hb := hev_sclUp K (Int.ofNat (sn + 1)) u (shift L (scl (Int.ofNat (qn + 1)) a))
  rw [eS] at hb
  rw [show K.mul S (K.mul (pw K S r) (hev K (ivl a (Int.ofNat (qn + 1)) L (Int.ofNat (sn + 1))) u S))
      = K.mul (pw K S r) (K.mul S (hev K (sclUp (Int.ofNat (sn + 1)) (shift L (scl (Int.ofNat (qn + 1)) a))) u S)) by
    show K.mul S (K.mul (pw K S r) (hev K (sclUp (Int.ofNat (sn + 1)) (shift L (scl (Int.ofNat (qn + 1)) a))) u S)) = _
    generalize hev K (sclUp (Int.ofNat (sn + 1)) (shift L (scl (Int.ofNat (qn + 1)) a))) u S = H
    generalize pw K S r = P; lib_ring, hb, pev_shift, pev_scl, eQ,
    show K.add u (castZ K L) = K.mul Q x by
      show K.add (K.add (K.mul Q x) (K.neg (castZ K L))) (castZ K L) = K.mul Q x
      generalize K.mul Q x = A; generalize castZ K L = C; lib_ring] at h2
  -- h2 : 0 ≤ S^r · (S^len · hev a (Qx) Q)
  have h3 := cancel_nn K O _ _ (LibChebPow.pw_nonneg K O S hS r) (pw_pos K O h10 S hS hS0 r) h2
  have h4 := cancel_nn K O _ _ (LibChebPow.pw_nonneg K O S hS _) (pw_pos K O h10 S hS hS0 _) h3
  have h5 := O.mul_nonneg _ _ hQ h4
  rw [hev_q] at h5
  exact cancel_nn K O _ _ (LibChebPow.pw_nonneg K O Q hQ _) (pw_pos K O h10 Q hQ hQ0 _) h5

end

example : bern (ivl [1, -30, 300] 20 0 1) = [400, 200, 100] := rfl

/-- **Example: 1 − 30x + 300x² ≥ 0 for 0 ≤ 20x ≤ 1** (one `rfl`). -/
theorem demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x : R)
    (hlo : O.le K.zero (K.add (K.mul (castN K 20) x) (K.neg (castZ K 0))))
    (hhi : O.le K.zero (K.add (K.add (castZ K 0) (castN K 1)) (K.neg (K.mul (castN K 20) x)))) :
    O.le K.zero (pev K [1, -30, 300] x) :=
  bern_ivl K O h10 [1, -30, 300] 19 0 0 0 rfl x hlo hhi

end LibBernInterval

#print axioms LibBernInterval.castZ_powI
#print axioms LibBernInterval.pev_addL
#print axioms LibBernInterval.pev_smul
#print axioms LibBernInterval.pev_mulLin
#print axioms LibBernInterval.pev_shift
#print axioms LibBernInterval.pev_scl
#print axioms LibBernInterval.hev_q
#print axioms LibBernInterval.hev_smul
#print axioms LibBernInterval.len_sclUp
#print axioms LibBernInterval.hev_sclUp
#print axioms LibBernInterval.castN_succ_ne
#print axioms LibBernInterval.pw_pos
#print axioms LibBernInterval.cancel_nn
#print axioms LibBernInterval.bern_ivl
#print axioms LibBernInterval.demo
