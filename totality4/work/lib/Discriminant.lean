/-
  lib/Discriminant.lean — T46 shared library, cycle 244: discriminant = Res(f, f′).

  Commutative ring K, root list L, f = fP L = Π_{r ∈ L} (X − r) (coefficient list):
    ev_fP          f(x) = Π_{r ∈ L} (x − r)
    evD_cons       derivative value of (X − r)g = g(x) + (x − r) g′(x)
    disc L         Π_{i<j} (r_i − r_j)²   (recursion: disc (r :: l) = (Π_{s∈l} (r − s))² · disc l)
    tri L          C(|L|, 2)
    res_deriv      Res(f, f′) = Π_{r ∈ L} f′(r) = (−1)^C(n,2) · disc L
    disc_ne_zero   no zero divisors, distinct roots ⇒ disc L ≠ 0
    sep_res        and 1 ≠ 0 ⇒ Res(f, f′) ≠ 0              (separability)
  Lean 4 core only, no axioms.
-/
import lib.Resultant
import lib.Separable

namespace LibDisc
open DetChain LibRing LibPoly LibPolyFactor LibPolyD LibSep LibResultant

variable {R : Type} (K : CRing R)

def fP : List R → List R
  | [] => [K.one]
  | r :: l => mulP K (lin K r) (fP l)

theorem ev_fP (x : R) : ∀ l : List R, ev K (fP K l) x = prodX K x l
  | [] => by show K.add K.one (K.mul x K.zero) = K.one; lib_ring
  | r :: l => by
    show ev K (mulP K (lin K r) (fP K l)) x = K.mul (sub K x r) (prodX K x l)
    rw [ev_mulP, ev_lin, ev_fP x l]; rfl

theorem prodX_root (s : R) : ∀ l : List R, s ∈ l → prodX K s l = K.zero
  | [], h => nomatch h
  | a :: l, h => by
    show K.mul (sub K s a) (prodX K s l) = K.zero
    cases h with
    | head => unfold sub; lib_ring
    | tail _ h' => rw [prodX_root s l h']; lib_ring

theorem evD_lin (r x : R) : ev K (D K (lin K r)) x = K.one := by
  show ev K (D K [K.neg r, K.one]) x = K.one
  rw [ev_D_cons, ev_D_cons]
  show K.add (K.add K.one (K.mul x K.zero)) (K.mul x (K.add K.zero (K.mul x K.zero))) = K.one
  lib_ring

theorem evD_cons (r x : R) (l : List R) :
    ev K (D K (fP K (r :: l))) x = K.add (prodX K x l) (K.mul (sub K x r) (ev K (D K (fP K l)) x)) := by
  show ev K (D K (mulP K (lin K r) (fP K l))) x = _
  rw [leibniz, evD_lin, ev_lin, ev_fP]; unfold sub; lib_ring

def disc : List R → R
  | [] => K.one
  | r :: l => K.mul (K.mul (prodX K r l) (prodX K r l)) (disc l)

def tri : List R → Nat
  | [] => 0
  | _ :: l => l.length + tri l

theorem res_tail (r : R) (l : List R) : ∀ ms : List R, (∀ s, s ∈ ms → s ∈ l) →
    res K (D K (fP K (r :: l))) ms = K.mul (rowR K r ms) (res K (D K (fP K l)) ms)
  | [], _ => by show K.one = K.mul K.one K.one; lib_ring
  | s :: ms, h => by
    show K.mul (ev K (D K (fP K (r :: l))) s) (res K (D K (fP K (r :: l))) ms)
      = K.mul (K.mul (sub K s r) (rowR K r ms)) (K.mul (ev K (D K (fP K l)) s) (res K (D K (fP K l)) ms))
    rw [evD_cons, prodX_root K s l (h s (.head _)), res_tail r l ms (fun t ht => h t (.tail _ ht))]; lib_ring

theorem neg_one_sq' : ∀ t : Nat, K.mul (pw K (K.neg K.one) t) (pw K (K.neg K.one) t) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | t + 1 => by
    show K.mul (K.mul (pw K (K.neg K.one) t) (K.neg K.one)) (K.mul (pw K (K.neg K.one) t) (K.neg K.one)) = K.one
    have := neg_one_sq' t
    rw [show K.mul (K.mul (pw K (K.neg K.one) t) (K.neg K.one)) (K.mul (pw K (K.neg K.one) t) (K.neg K.one))
      = K.mul (pw K (K.neg K.one) t) (pw K (K.neg K.one) t) by lib_ring, this]

/-- **Res(f, f′) = (−1)^C(n,2) · disc.** -/
theorem res_deriv : ∀ L : List R, res K (D K (fP K L)) L = K.mul (pw K (K.neg K.one) (tri L)) (disc K L)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | r :: l => by
    show K.mul (ev K (D K (fP K (r :: l))) r) (res K (D K (fP K (r :: l))) l)
      = K.mul (pw K (K.neg K.one) (l.length + tri l)) (K.mul (K.mul (prodX K r l) (prodX K r l)) (disc K l))
    rw [evD_cons, res_tail K r l l (fun _ h => h), res_deriv l, LibEuler.pw_add_r]
    have hrow : rowR K r l = K.mul (pw K (K.neg K.one) l.length) (prodX K r l) := by
      rw [prodX_flip K r l, ← K.mul_assoc, neg_one_sq', K.one_mul]
    rw [hrow]; unfold sub; lib_ring

theorem sub_ne {a b : R} (h : b ≠ a) : sub K a b ≠ K.zero := fun e => by
  have : a = K.add (sub K a b) b := by unfold sub; lib_ring
  rw [e, K.zero_add] at this; exact h this.symm

theorem prodX_ne (hK : NoZD K) (h10 : K.one ≠ K.zero) (r : R) : ∀ l : List R, (∀ s, s ∈ l → s ≠ r) → prodX K r l ≠ K.zero
  | [], _ => h10
  | s :: l, h => fun e => by
    cases hK _ _ e with
    | inl e1 => exact sub_ne K (h s (.head _)) e1
    | inr e2 => exact prodX_ne hK h10 r l (fun t ht => h t (.tail _ ht)) e2

theorem mul_ne (hK : NoZD K) {a b : R} (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := fun e => by
  cases hK _ _ e with
  | inl h => exact ha h
  | inr h => exact hb h

/-- **Distinct roots ⇒ disc ≠ 0.** -/
theorem disc_ne_zero (hK : NoZD K) (h10 : K.one ≠ K.zero) : ∀ L : List R, Dist L → disc K L ≠ K.zero
  | [], _ => h10
  | r :: l, ⟨h1, h2⟩ =>
    mul_ne K hK (mul_ne K hK (prodX_ne K hK h10 r l h1) (prodX_ne K hK h10 r l h1)) (disc_ne_zero hK h10 l h2)

/-- **Separability: Res(f, f′) ≠ 0.** -/
theorem sep_res (hK : NoZD K) (h10 : K.one ≠ K.zero) (L : List R) (hL : Dist L) : res K (D K (fP K L)) L ≠ K.zero := by
  rw [res_deriv]
  refine mul_ne K hK (fun e => h10 ?_) (disc_ne_zero K hK h10 L hL)
  rw [← neg_one_sq' K (tri L), e]; lib_ring

end LibDisc

#print axioms LibDisc.ev_fP
#print axioms LibDisc.evD_cons
#print axioms LibDisc.res_deriv
#print axioms LibDisc.disc_ne_zero
#print axioms LibDisc.sep_res

#print axioms LibDisc.prodX_root
#print axioms LibDisc.evD_lin
#print axioms LibDisc.res_tail
#print axioms LibDisc.neg_one_sq'
#print axioms LibDisc.sub_ne
#print axioms LibDisc.prodX_ne
#print axioms LibDisc.mul_ne
