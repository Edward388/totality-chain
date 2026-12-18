/-
  lib/PolyShift.lean — T46 shared library: Taylor-shift certificates for polynomial positivity on cells.
  Polynomials are coefficient lists evaluated by Horner's rule; on a cell [l, h] the polynomial is shifted to
  q(u) = p(l + u) (Horner–Taylor recursion, no binomials), q is split into nonnegative and nonpositive parts, and
  q(u) ≥ Q⁺(0) − Q⁻(h − l) for 0 ≤ u ≤ h − l.
    ev, addL, smulL, shift   Horner evaluation, sum, scalar multiple, Taylor shift of coefficient lists
    ev_addL, ev_smulL, shift_ev   ev (shift l p) u = ev p (l + u)
    AllNN, ev_nn, ev_mono    nonnegative coefficients: ev ≥ 0 and nondecreasing on x ≥ 0
    cell_shift    x ∈ [l, h], ev (shift l p) = ev qp − ev qn with qp, qn ≥ 0  ⇒  ev p x ≥ ev qp 0 − ev qn (h − l)
    posL, negL, split_ev, scell, schk, schk_sound   the Boolean certificate over Q
    ex_sq         (x − 1)^2 ≥ 0 on [1, 2] with one cell (the unshifted lib/PolyCells test fails on this cell)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyCells2

namespace LibPolyShift
open DetChain YMChain LibORingBnd LibRing

section
variable {R : Type} (K : DetChain.CRing R)

/-- Horner evaluation. -/
def ev : List R → R → R
  | [], _ => K.zero
  | c :: cs, x => K.add c (K.mul x (ev cs x))

/-- coefficientwise sum (recursion on the first list). -/
def addL : List R → List R → List R
  | [], q => q
  | a :: p, q => match q with
    | [] => a :: p
    | b :: q' => K.add a b :: addL p q'

def smulL (c : R) (p : List R) : List R := p.map (K.mul c)

/-- Taylor shift: ev (shift l p) u = ev p (l + u). -/
def shift (l : R) : List R → List R
  | [] => []
  | c :: cs => addL K (addL K [c] (smulL K l (shift l cs))) (K.zero :: shift l cs)

theorem ev_addL (x : R) : ∀ p q, ev K (addL K p q) x = K.add (ev K p x) (ev K q x)
  | [], q => by show ev K q x = K.add K.zero (ev K q x); lib_ring
  | a :: p, [] => by show ev K (a :: p) x = K.add (ev K (a :: p) x) K.zero; lib_ring
  | a :: p, b :: q => by
    show K.add (K.add a b) (K.mul x (ev K (addL K p q) x)) = K.add (K.add a (K.mul x (ev K p x))) (K.add b (K.mul x (ev K q x)))
    rw [ev_addL x p q]; lib_ring

theorem ev_smulL (c x : R) : ∀ p, ev K (smulL K c p) x = K.mul c (ev K p x)
  | [] => by show K.zero = K.mul c K.zero; lib_ring
  | a :: p => by
    show K.add (K.mul c a) (K.mul x (ev K (smulL K c p) x)) = K.mul c (K.add a (K.mul x (ev K p x)))
    rw [ev_smulL c x p]; lib_ring

/-- **Taylor shift.** -/
theorem shift_ev (l u : R) : ∀ p, ev K (shift K l p) u = ev K p (K.add l u)
  | [] => rfl
  | c :: cs => by
    show ev K (addL K (addL K [c] (smulL K l (shift K l cs))) (K.zero :: shift K l cs)) u = _
    rw [ev_addL, ev_addL, ev_smulL]
    show K.add (K.add (K.add c (K.mul u K.zero)) (K.mul l (ev K (shift K l cs) u))) (K.add K.zero (K.mul u (ev K (shift K l cs) u)))
      = K.add c (K.mul (K.add l u) (ev K cs (K.add l u)))
    rw [shift_ev l u cs]; lib_ring
end

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def AllNN : List R → Prop
  | [] => True
  | c :: cs => And (O.le K.zero c) (AllNN cs)

theorem ev_nn {x : R} (hx : O.le K.zero x) : ∀ p, AllNN K O p → O.le K.zero (ev K p x)
  | [], _ => O.le_refl _
  | c :: cs, ⟨hc, hcs⟩ => le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hc (O.mul_nonneg _ _ hx (ev_nn hx cs hcs)))

theorem ev_mono {x y : R} (hx : O.le K.zero x) (hxy : O.le x y) : ∀ p, AllNN K O p → O.le (ev K p x) (ev K p y)
  | [], _ => O.le_refl _
  | c :: cs, ⟨_, hcs⟩ => O.add_le_add _ _ _ _ (O.le_refl c)
      (LibORingShrink.mul_mono K O hx (ev_nn K O hx cs hcs) hxy (ev_mono hx hxy cs hcs))

/-- **Shifted cell bound.** -/
theorem cell_shift (p qp qn : List R) (l h x : R) (hq : ∀ u, ev K (shift K l p) u = K.add (ev K qp u) (K.neg (ev K qn u)))
    (hp : AllNN K O qp) (hn : AllNN K O qn) (hlx : O.le l x) (hxh : O.le x h) :
    O.le (K.add (ev K qp K.zero) (K.neg (ev K qn (K.add h (K.neg l))))) (ev K p x) := by
  have hu : O.le K.zero (K.add x (K.neg l)) := le_congr K O (by lib_ring) rfl (O.add_le_add _ _ _ _ hlx (O.le_refl (K.neg l)))
  have hu1 : O.le (K.add x (K.neg l)) (K.add h (K.neg l)) := O.add_le_add _ _ _ _ hxh (O.le_refl (K.neg l))
  have e : ev K p x = K.add (ev K qp (K.add x (K.neg l))) (K.neg (ev K qn (K.add x (K.neg l)))) := by
    rw [← hq, shift_ev]
    exact congrArg (ev K p) (by lib_ring)
  rw [e]
  exact O.add_le_add _ _ _ _ (ev_mono K O (O.le_refl K.zero) hu qp hp) (le_neg K O (ev_mono K O hu hu1 qn hn))
end

open LibRat LibRatORing LibLDLCheck LibPolyCells

def posQ (c : Q) : Q := match nnQ c with
  | true => c
  | false => ratR.zero
def negQ (c : Q) : Q := match nnQ c with
  | true => ratR.zero
  | false => ratR.neg c

def posL (p : List Q) : List Q := p.map posQ
def negL (p : List Q) : List Q := p.map negQ

theorem split_ev (x : Q) : ∀ p, ev ratR p x = ratR.add (ev ratR (posL p) x) (ratR.neg (ev ratR (negL p) x))
  | [] => by show ratR.zero = ratR.add ratR.zero (ratR.neg ratR.zero); lib_ring
  | c :: cs => by
    show ratR.add c (ratR.mul x (ev ratR cs x)) = ratR.add (ratR.add (posQ c) (ratR.mul x (ev ratR (posL cs) x)))
      (ratR.neg (ratR.add (negQ c) (ratR.mul x (ev ratR (negL cs) x))))
    rw [split_ev x cs]
    unfold posQ negQ
    cases nnQ c with
    | true => show _ = ratR.add (ratR.add c _) (ratR.neg (ratR.add ratR.zero _)); lib_ring
    | false => show _ = ratR.add (ratR.add ratR.zero _) (ratR.neg (ratR.add (ratR.neg c) _)); lib_ring

/-- all coefficients pass nnQ. -/
def allnn : List Q → Bool
  | [] => true
  | c :: cs => nnQ c && allnn cs

theorem allnn_sound : ∀ p, allnn p = true → AllNN ratR ratO p
  | [], _ => trivial
  | c :: cs, h => ⟨nnQ_sound c (andl _ _ h), allnn_sound cs (andr _ _ h)⟩

/-- one shifted cell check on [b_i, b_(i+1)]. -/
def scell (p : List Q) (b : Nat → Q) (i : Nat) : Bool :=
  allnn (posL (shift ratR (b i) p)) && allnn (negL (shift ratR (b i) p)) &&
    nnQ (ratR.add (ev ratR (posL (shift ratR (b i) p)) ratR.zero)
      (ratR.neg (ev ratR (negL (shift ratR (b i) p)) (ratR.add (b (i + 1)) (ratR.neg (b i))))))

def schk (p : List Q) (b : Nat → Q) : Nat → Bool
  | 0 => scell p b 0
  | n + 1 => schk p b n && scell p b (n + 1)

/-- **Taylor-shift certificate over Q.** -/
theorem schk_sound (p : List Q) (b : Nat → Q) (n : Nat) (h : schk p b n = true) :
    ∀ x, ratO.le (b 0) x → ratO.le x (b (n + 1)) → ratO.le ratR.zero (ev ratR p x) := by
  have hc : ∀ i, i ≤ n → scell p b i = true :=
    LibPolyCells2.all_of (scell p b) (schk p b) rfl (fun _ => rfl) n h
  exact LibORingCells.cover_cells ratR ratO b n _ (fun i hi x h0 h1 =>
    ratO.le_trans _ _ _ (nnQ_sound _ (andr _ _ (hc i hi)))
      (cell_shift ratR ratO p _ _ (b i) (b (i + 1)) x (fun u => split_ev u _)
        (allnn_sound _ (andl _ _ (andl _ _ (hc i hi)))) (allnn_sound _ (andr _ _ (andl _ _ (hc i hi)))) h0 h1))

/-- **Example: (x − 1)^2 = 1 − 2x + x^2 ≥ 0 on [1, 2] with a single cell.** -/
theorem ex_sq : ∀ x, ratO.le ratR.one x → ratO.le x (mkQ 2 0) →
    ratO.le ratR.zero (ev ratR [ratR.one, mkQ (-2) 0, ratR.one] x) :=
  schk_sound [ratR.one, mkQ (-2) 0, ratR.one] (fun i => match i with | 0 => ratR.one | _ => mkQ 2 0) 0 rfl

end LibPolyShift

#print axioms LibPolyShift.ev_addL
#print axioms LibPolyShift.ev_smulL
#print axioms LibPolyShift.shift_ev
#print axioms LibPolyShift.ev_nn
#print axioms LibPolyShift.ev_mono
#print axioms LibPolyShift.cell_shift
#print axioms LibPolyShift.split_ev
#print axioms LibPolyShift.allnn_sound
#print axioms LibPolyShift.schk_sound
#print axioms LibPolyShift.ex_sq
