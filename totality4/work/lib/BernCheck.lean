/-
  lib/BernCheck.lean — T46 shared library (G1870–G1873): a computable Bernstein-coefficient check for polynomial
  nonnegativity, with a soundness theorem over every ordered ring (YMChain.ORing). The check runs on integer lists
  (kernel Nat/Int arithmetic, `rfl`/`decide`), so one `rfl` replaces a per-polynomial ring identity.

  A form F = [c₀, …, c_e] stands for Σ_k c_k u^k v^(e−k).
    evalF          Horner evaluation of a form
    shiftV, addL, elev, elevN    F·v,  F + G,  F·(u + v),  F·(u + v)^r   (as integer lists)
    hev            homogenised evaluation Σ_i a_i u^i p^(e−i) of a power-basis list a
    bern           power basis → Bernstein form:  evalF (bern a) u v = hev a u (u + v)
    allNN          every entry ≥ 0 (Bool)
    bern_sound     allNN (bern a) ⇒ 0 ≤ u, 0 ≤ v ⇒ 0 ≤ Σ_i a_i u^i (u + v)^(e−i)
    pev, bern_unit     0 ≤ x ≤ 1 ⇒ 0 ≤ Σ a_i x^i   (one `rfl` on allNN (bern a))
    bern_unit_elev     the same with r degree elevations (allNN (elevN r (bern a)))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CastZ
import lib.LCHeat
import lib.ChebPow

namespace LibBernCheck
open DetChain LibRing YMChain

def shiftV : List Int → List Int
  | [] => [0]
  | c :: cs => c :: shiftV cs

def addL : List Int → List Int → List Int
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: addL as bs

def elev (F : List Int) : List Int := addL (0 :: F) (shiftV F)

def elevN : Nat → List Int → List Int
  | 0, F => F
  | r + 1, F => elev (elevN r F)

def bern : List Int → List Int
  | [] => [0]
  | [a] => [a]
  | a :: b :: rest => addL (elevN (rest.length + 1) [a]) (0 :: bern (b :: rest))

def allNN : List Int → Bool
  | [] => true
  | c :: cs => decide (0 ≤ c) && allNN cs

section
variable {R : Type} (K : CRing R)

def evalF : List Int → R → R → R
  | [], _, _ => K.zero
  | c :: cs, u, v => K.add (K.mul (castZ K c) (pw K v cs.length)) (K.mul u (evalF cs u v))

def hev : List Int → R → R → R
  | [], _, _ => K.zero
  | a :: rest, u, p => K.add (K.mul (castZ K a) (pw K p rest.length)) (K.mul u (hev rest u p))

def pev : List Int → R → R
  | [], _ => K.zero
  | a :: rest, x => K.add (castZ K a) (K.mul x (pev rest x))

theorem len_shiftV : ∀ F : List Int, (shiftV F).length = F.length + 1
  | [] => rfl
  | _ :: cs => congrArg Nat.succ (len_shiftV cs)

theorem len_addL : ∀ F G : List Int, F.length = G.length → (addL F G).length = F.length
  | [], _, h => h.symm
  | _ :: _, [], _ => rfl
  | _ :: as, _ :: bs, h => congrArg Nat.succ (len_addL as bs (Nat.succ.inj h))

theorem len_elev (F : List Int) : (elev F).length = F.length + 1 :=
  len_addL (0 :: F) (shiftV F) (len_shiftV F).symm

theorem len_elevN (F : List Int) : ∀ r, (elevN r F).length = F.length + r
  | 0 => rfl
  | r + 1 => (len_elev (elevN r F)).trans (congrArg Nat.succ (len_elevN F r))

theorem ev_cons0 (F : List Int) (u v : R) : evalF K (0 :: F) u v = K.mul u (evalF K F u v) := by
  show K.add (K.mul K.zero (pw K v F.length)) (K.mul u (evalF K F u v)) = _
  generalize pw K v F.length = P; generalize evalF K F u v = E; lib_ring

theorem ev_shiftV : ∀ (F : List Int) (u v : R), evalF K (shiftV F) u v = K.mul v (evalF K F u v)
  | [], u, v => by
    show K.add (K.mul K.zero (pw K v 0)) (K.mul u K.zero) = K.mul v K.zero
    lib_ring
  | c :: cs, u, v => by
    show K.add (K.mul (castZ K c) (pw K v (shiftV cs).length)) (K.mul u (evalF K (shiftV cs) u v))
      = K.mul v (K.add (K.mul (castZ K c) (pw K v cs.length)) (K.mul u (evalF K cs u v)))
    rw [len_shiftV, ev_shiftV cs u v]
    show K.add (K.mul (castZ K c) (K.mul (pw K v cs.length) v)) _ = _
    generalize pw K v cs.length = P; generalize evalF K cs u v = E; generalize castZ K c = C; lib_ring

theorem ev_addL : ∀ (F G : List Int), F.length = G.length → ∀ u v : R,
    evalF K (addL F G) u v = K.add (evalF K F u v) (evalF K G u v)
  | [], [], _, u, v => by show K.zero = K.add K.zero K.zero; lib_ring
  | _ :: _, [], h, _, _ => Nat.noConfusion h
  | [], _ :: _, h, _, _ => Nat.noConfusion h
  | a :: as, b :: bs, h, u, v => by
    have h' := Nat.succ.inj h
    show K.add (K.mul (castZ K (a + b)) (pw K v (addL as bs).length)) (K.mul u (evalF K (addL as bs) u v))
      = K.add (K.add (K.mul (castZ K a) (pw K v as.length)) (K.mul u (evalF K as u v)))
          (K.add (K.mul (castZ K b) (pw K v bs.length)) (K.mul u (evalF K bs u v)))
    rw [len_addL as bs h', ev_addL as bs h' u v, LibCastZ.castZ_add, ← h']
    generalize pw K v as.length = P; generalize evalF K as u v = E1; generalize evalF K bs u v = E2
    generalize castZ K a = A; generalize castZ K b = B; lib_ring

theorem ev_elev (F : List Int) (u v : R) : evalF K (elev F) u v = K.mul (K.add u v) (evalF K F u v) := by
  unfold elev
  rw [ev_addL K (0 :: F) (shiftV F) (len_shiftV F).symm, ev_cons0, ev_shiftV]
  generalize evalF K F u v = E; lib_ring

theorem ev_elevN (F : List Int) (u v : R) : ∀ r, evalF K (elevN r F) u v = K.mul (pw K (K.add u v) r) (evalF K F u v)
  | 0 => by show evalF K F u v = K.mul K.one _; lib_ring
  | r + 1 => by
    show evalF K (elev (elevN r F)) u v = K.mul (K.mul (pw K (K.add u v) r) (K.add u v)) _
    rw [ev_elev, ev_elevN F u v r]
    generalize pw K (K.add u v) r = P; generalize evalF K F u v = E; generalize K.add u v = S; lib_ring

theorem len_bern : ∀ (a : Int) (rest : List Int), (bern (a :: rest)).length = rest.length + 1
  | _, [] => rfl
  | a, b :: rest => by
    have hl : (elevN (rest.length + 1) [a]).length = (0 :: bern (b :: rest)).length := by
      rw [len_elevN]; show 1 + (rest.length + 1) = (bern (b :: rest)).length + 1; rw [len_bern b rest, Nat.add_comm 1]
    show (addL (elevN (rest.length + 1) [a]) (0 :: bern (b :: rest))).length = _
    rw [len_addL _ _ hl, len_elevN]
    show 1 + (rest.length + 1) = rest.length + 1 + 1
    rw [Nat.add_comm 1]

theorem len_bern2 (a b : Int) (rest : List Int) :
    (elevN (rest.length + 1) [a]).length = (0 :: bern (b :: rest)).length := by
  rw [len_elevN]; show 1 + (rest.length + 1) = (bern (b :: rest)).length + 1; rw [len_bern b rest, Nat.add_comm 1]

/-- **The Bernstein form represents the polynomial:** evalF (bern a) u v = Σ a_i u^i (u + v)^(e−i). -/
theorem ev_bern : ∀ (l : List Int) (u v : R), evalF K (bern l) u v = hev K l u (K.add u v)
  | [], _, _ => by
    show K.add (K.mul K.zero K.one) (K.mul _ K.zero) = K.zero; lib_ring
  | [a], u, v => rfl
  | a :: b :: rest, u, v => by
    show evalF K (addL (elevN (rest.length + 1) [a]) (0 :: bern (b :: rest))) u v
      = K.add (K.mul (castZ K a) (pw K (K.add u v) (rest.length + 1))) (K.mul u (hev K (b :: rest) u (K.add u v)))
    rw [ev_addL K _ _ (len_bern2 a b rest), ev_elevN, ev_cons0,
      ev_bern (b :: rest) u v]
    show K.add (K.mul _ (K.add (K.mul (castZ K a) K.one) (K.mul u K.zero))) _ = _
    generalize pw K (K.add u v) (rest.length + 1) = P; generalize hev K (b :: rest) u (K.add u v) = H
    generalize castZ K a = A; lib_ring

variable (O : ORing K)

theorem castZ_nn : ∀ c : Int, 0 ≤ c → O.le K.zero (castZ K c)
  | .ofNat n, _ => LibLCHeat.castN_nonneg K O n
  | .negSucc _, h => by
    have h' : Int.NonNeg (Int.negSucc _) := h
    cases h'

theorem allNN_cons {c : Int} {cs : List Int} (h : allNN (c :: cs) = true) : 0 ≤ c ∧ allNN cs = true := by
  cases hc : decide (0 ≤ c) with
  | false =>
    have h2 : (decide (0 ≤ c) && allNN cs) = true := h
    rw [hc] at h2; exact Bool.noConfusion h2
  | true =>
    have h2 : (decide (0 ≤ c) && allNN cs) = true := h
    rw [hc] at h2
    exact ⟨of_decide_eq_true hc, h2⟩

theorem ev_nn (u v : R) (hu : O.le K.zero u) (hv : O.le K.zero v) :
    ∀ F : List Int, allNN F = true → O.le K.zero (evalF K F u v)
  | [], _ => O.le_refl _
  | c :: cs, h => by
    obtain ⟨hc, hcs⟩ := allNN_cons h
    have e := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (castZ_nn K O c hc) (LibChebPow.pw_nonneg K O v hv cs.length))
      (O.mul_nonneg _ _ hu (ev_nn u v hu hv cs hcs))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at e
    exact e

/-- **Bernstein soundness:** all Bernstein coefficients ≥ 0 ⇒ Σ a_i u^i (u + v)^(e−i) ≥ 0 for u, v ≥ 0. -/
theorem bern_sound (l : List Int) (hl : allNN (bern l) = true) (u v : R) (hu : O.le K.zero u) (hv : O.le K.zero v) :
    O.le K.zero (hev K l u (K.add u v)) := by
  rw [← ev_bern]; exact ev_nn K O u v hu hv _ hl

theorem hev_one : ∀ (l : List Int) (x : R), hev K l x K.one = pev K l x
  | [], _ => rfl
  | a :: rest, x => by
    show K.add (K.mul (castZ K a) (pw K K.one rest.length)) (K.mul x (hev K rest x K.one)) = K.add (castZ K a) (K.mul x (pev K rest x))
    rw [LibFermat.pw_one, hev_one rest x]; generalize castZ K a = A; generalize pev K rest x = P; lib_ring

/-- **0 ≤ x ≤ 1 ⇒ 0 ≤ Σ a_i x^i** whenever the Bernstein coefficients of a are ≥ 0. -/
theorem bern_unit (l : List Int) (hl : allNN (bern l) = true) (x : R) (hx : O.le K.zero x)
    (hx1 : O.le K.zero (K.add K.one (K.neg x))) : O.le K.zero (pev K l x) := by
  have h := bern_sound K O l hl x _ hx hx1
  rw [show K.add x (K.add K.one (K.neg x)) = K.one by lib_ring, hev_one] at h
  exact h

/-- **The same after r degree elevations.** -/
theorem bern_unit_elev (r : Nat) (l : List Int) (hl : allNN (elevN r (bern l)) = true) (x : R) (hx : O.le K.zero x)
    (hx1 : O.le K.zero (K.add K.one (K.neg x))) : O.le K.zero (pev K l x) := by
  have h := ev_nn K O x _ hx hx1 _ hl
  rw [ev_elevN, ev_bern, show K.add x (K.add K.one (K.neg x)) = K.one by lib_ring, LibFermat.pw_one, hev_one] at h
  rw [show pev K l x = K.mul K.one (pev K l x) by lib_ring]
  exact h

end

/-- Example: the Bernstein form of 1 − 3x + 3x² is [1, −1, 1] (check fails); one elevation gives [1, 0, 0, 1]. -/
example : bern [1, -3, 3] = [1, -1, 1] := rfl

example : elevN 1 (bern [1, -3, 3]) = [1, 0, 0, 1] := rfl

/-- **Example: 1 − 3x + 3x² ≥ 0 on [0, 1]** (one elevation, checked by `rfl`). -/
theorem demo {R : Type} (K : CRing R) (O : ORing K) (x : R) (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x))) :
    O.le K.zero (pev K [1, -3, 3] x) :=
  bern_unit_elev K O 1 [1, -3, 3] rfl x hx hx1

end LibBernCheck

#print axioms LibBernCheck.len_shiftV
#print axioms LibBernCheck.len_addL
#print axioms LibBernCheck.len_elev
#print axioms LibBernCheck.len_elevN
#print axioms LibBernCheck.ev_cons0
#print axioms LibBernCheck.ev_shiftV
#print axioms LibBernCheck.ev_addL
#print axioms LibBernCheck.ev_elev
#print axioms LibBernCheck.ev_elevN
#print axioms LibBernCheck.len_bern
#print axioms LibBernCheck.len_bern2
#print axioms LibBernCheck.ev_bern
#print axioms LibBernCheck.castZ_nn
#print axioms LibBernCheck.allNN_cons
#print axioms LibBernCheck.ev_nn
#print axioms LibBernCheck.bern_sound
#print axioms LibBernCheck.hev_one
#print axioms LibBernCheck.bern_unit
#print axioms LibBernCheck.bern_unit_elev
#print axioms LibBernCheck.demo
