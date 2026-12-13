/-
  ns/TriZero.lean — T37 goal NS-CN1c-8c1 (iv-b) (energy orthogonality, the sum): for a real (u(-k) = conj u(k)),
  divergence-free (k . u(k) = 0) field and a list of modes L with the delta property
    HD:  for every x and g, the sum over r in L of [r = x] g(r) equals [inBox R x] g(x)
  the triad sum vanishes:  sum over k in L, p in L of term R u k p = 0  (term from ns/TriVdot).
  Proof: write the sum as a triple sum over (p, q, r) with r = -(p + q) (two uses of HD), exchange q and r
  (ns/LsumPerm.lsum_swap), add the two forms and cancel pointwise with ns/Triad.triad_pair; 2 S = 0 gives S = 0.
  The delta property of the box itself is a separate step.
    ite_iff, dl_iff, dl_add, dl_zero     the delta [r = x] v
    nbox                                 inBox R (-x) = inBox R x
    tri_sum_zero                         the statement
  Lean 4 core plus ns/TriVdot, ns/LsumPerm, ns/FlatU. Proofs by hand.
-/
import ns.TriVdot
import ns.LsumPerm
import ns.FlatU

namespace TriZero
open LibRat LibRing LibInt GalerkinQ FlatV Triad TriVdot LsumPerm

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

def kadd (p q : K3) : K3 := (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2)

/-- The delta [r = x] v. -/
def dl (r x : K3) (v : Q) : Q := if r = x then v else ratR.zero

/-- The delta property of a list of modes. -/
def HD (R : Nat) (L : List K3) : Prop :=
  ∀ (x : K3) (g : K3 → Q), lsumK (fun r => dl r x (g r)) L = if inBox R x = true then g x else ratR.zero

theorem ite_iff {c d : Prop} [hc : Decidable c] [hd : Decidable d] (h : c ↔ d) (a b : Q) :
    (if c then a else b) = (if d then a else b) := by
  cases hc with
  | isTrue pc =>
    cases hd with
    | isTrue _ => rfl
    | isFalse nd => exact absurd (h.1 pc) nd
  | isFalse nc =>
    cases hd with
    | isTrue pd => exact absurd (h.2 pd) nc
    | isFalse _ => rfl

theorem dl_iff (r x r' x' : K3) (v : Q) (h : r = x ↔ r' = x') : dl r x v = dl r' x' v := ite_iff h v _

theorem dl_add (r x : K3) (v w : Q) : A (dl r x v) (dl r x w) = dl r x (A v w) := by
  unfold dl
  cases (inferInstance : Decidable (r = x)) with
  | isTrue h =>
    show A (if r = x then v else ratR.zero) (if r = x then w else ratR.zero) = (if r = x then A v w else ratR.zero)
    rw [FlatU.ite_t _ _ h, FlatU.ite_t _ _ h, FlatU.ite_t _ _ h]
  | isFalse h =>
    rw [FlatU.ite_f _ _ h, FlatU.ite_f _ _ h, FlatU.ite_f _ _ h]
    lib_ring

theorem dl_zero (r x : K3) (v : Q) (h : r = x → v = ratR.zero) : dl r x v = ratR.zero := by
  unfold dl
  cases (inferInstance : Decidable (r = x)) with
  | isTrue e => rw [FlatU.ite_t _ _ e]; exact h e
  | isFalse e => rw [FlatU.ite_f _ _ e]

theorem natAbs_neg' : ∀ x : Int, (-x).natAbs = x.natAbs
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => rfl
  | .negSucc _ => rfl

theorem nbox (R : Nat) (x : K3) : inBox R (kneg x) = inBox R x := by
  unfold inBox kneg
  show (decide ((-x.1).natAbs ≤ R) && decide ((-x.2.1).natAbs ≤ R) && decide ((-x.2.2).natAbs ≤ R) &&
      ((-x.1).natAbs + (-x.2.1).natAbs + (-x.2.2).natAbs != 0)) = _
  rw [natAbs_neg', natAbs_neg', natAbs_neg']

theorem k_ext {a b : K3} (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2 = b.2.2) : a = b := by
  cases a with
  | mk a1 a' =>
    cases a' with
    | mk a2 a3 =>
      cases b with
      | mk b1 b' =>
        cases b' with
        | mk b2 b3 =>
          have e1 : a1 = b1 := h1
          have e2 : a2 = b2 := h2
          have e3 : a3 = b3 := h3
          rw [e1, e2, e3]

/-- q = k - p iff k = p + q. -/
theorem iff1 (q k p : K3) : q = ksub k p ↔ k = kadd p q := by
  constructor
  · intro h
    rw [h]
    apply k_ext
    · show k.1 = p.1 + (k.1 - p.1); lib_int
    · show k.2.1 = p.2.1 + (k.2.1 - p.2.1); lib_int
    · show k.2.2 = p.2.2 + (k.2.2 - p.2.2); lib_int
  · intro h
    rw [h]
    apply k_ext
    · show q.1 = p.1 + q.1 - p.1; lib_int
    · show q.2.1 = p.2.1 + q.2.1 - p.2.1; lib_int
    · show q.2.2 = p.2.2 + q.2.2 - p.2.2; lib_int

/-- q = -(p + r) iff r = -(p + q). -/
theorem iff2 (p q r : K3) : q = kneg (kadd p r) ↔ r = kneg (kadd p q) := by
  constructor
  · intro h
    rw [h]
    apply k_ext
    · show r.1 = -(p.1 + -(p.1 + r.1)); lib_int
    · show r.2.1 = -(p.2.1 + -(p.2.1 + r.2.1)); lib_int
    · show r.2.2 = -(p.2.2 + -(p.2.2 + r.2.2)); lib_int
  · intro h
    rw [h]
    apply k_ext
    · show q.1 = -(p.1 + -(p.1 + q.1)); lib_int
    · show q.2.1 = -(p.2.1 + -(p.2.1 + q.2.1)); lib_int
    · show q.2.2 = -(p.2.2 + -(p.2.2 + q.2.2)); lib_int

theorem term_if (R : Nat) (u : K3 → V) (k p : K3) :
    term R u k p = if inBox R (ksub k p) = true then tri (ksub k p) (u p) (u (ksub k p)) (vconj (u k)) else ratR.zero := by
  unfold term
  cases inBox R (ksub k p) with
  | true => rfl
  | false => rfl

/-- W p q r = [r = -(p + q)] tri q (u p) (u q) (u r). -/
def W (u : K3 → V) (p q r : K3) : Q := dl r (kneg (kadd p q)) (tri q (u p) (u q) (u r))

theorem lsum_congr2 (f g : K3 → K3 → Q) (h : ∀ a b, f a b = g a b) (L M' : List K3) :
    lsumK (fun a => lsumK (fun b => f a b) M') L = lsumK (fun a => lsumK (fun b => g a b) M') L :=
  lsum_congr _ _ (fun a => lsum_congr _ _ (fun b => h a b) M') L

theorem lsum_zero' (f : K3 → Q) (h : ∀ k, f k = ratR.zero) (L : List K3) : lsumK f L = ratR.zero := by
  rw [lsum_congr f (fun _ => ratR.zero) h L, lsum_zero]

theorem lsum_add' (f g : K3 → Q) (L : List K3) :
    A (lsumK f L) (lsumK g L) = lsumK (fun k => A (f k) (g k)) L := (lsum_add f g L).symm

/-- The delta summand before the change of variables. -/
def F (u : K3 → V) (k p q : K3) : Q := dl q (ksub k p) (tri q (u p) (u q) (u (kneg k)))

section
variable (R : Nat) (L : List K3) (u : K3 → V)

/-- One mode: term R u k p as a delta sum over q, with conj u k = u (-k). -/
theorem step_a (hD : HD R L) (hR : ∀ k, vconj (u k) = u (kneg k)) (k p : K3) : term R u k p = lsumK (fun q => F u k p q) L := by
  rw [term_if]
  unfold F
  rw [hD (ksub k p) (fun q => tri q (u p) (u q) (u (kneg k))), hR k]

/-- The k-sum for fixed (p, q). -/
theorem step_b (hD : HD R L) (p q : K3) : lsumK (fun k => F u k p q) L = lsumK (fun r => W u p q r) L := by
  have h1 : lsumK (fun k => F u k p q) L = lsumK (fun k => dl k (kadd p q) (tri q (u p) (u q) (u (kneg k)))) L :=
    lsum_congr (fun k => F u k p q) (fun k => dl k (kadd p q) (tri q (u p) (u q) (u (kneg k))))
      (fun k => dl_iff q (ksub k p) k (kadd p q) _ (iff1 q k p)) L
  rw [h1, hD (kadd p q) (fun k => tri q (u p) (u q) (u (kneg k)))]
  unfold W
  rw [hD (kneg (kadd p q)) (fun r => tri q (u p) (u q) (u r)), nbox]

/-- **The triad sum is a symmetric triple sum.** -/
theorem triple (hD : HD R L) (hR : ∀ k, vconj (u k) = u (kneg k)) :
    lsumK (fun k => lsumK (fun p => term R u k p) L) L
      = lsumK (fun p => lsumK (fun q => lsumK (fun r => W u p q r) L) L) L := by
  have h1 : lsumK (fun k => lsumK (fun p => term R u k p) L) L
      = lsumK (fun k => lsumK (fun p => lsumK (fun q => F u k p q) L) L) L :=
    lsum_congr2 (fun k p => term R u k p) (fun k p => lsumK (fun q => F u k p q) L)
      (fun k p => step_a R L u hD hR k p) L L
  have h2 : lsumK (fun k => lsumK (fun p => lsumK (fun q => F u k p q) L) L) L
      = lsumK (fun p => lsumK (fun k => lsumK (fun q => F u k p q) L) L) L :=
    lsum_swap (fun k p => lsumK (fun q => F u k p q) L) L L
  have h3 : lsumK (fun p => lsumK (fun k => lsumK (fun q => F u k p q) L) L) L
      = lsumK (fun p => lsumK (fun q => lsumK (fun k => F u k p q) L) L) L :=
    lsum_congr (fun p => lsumK (fun k => lsumK (fun q => F u k p q) L) L)
      (fun p => lsumK (fun q => lsumK (fun k => F u k p q) L) L)
      (fun p => lsum_swap (fun k q => F u k p q) L L) L
  have h4 : lsumK (fun p => lsumK (fun q => lsumK (fun k => F u k p q) L) L) L
      = lsumK (fun p => lsumK (fun q => lsumK (fun r => W u p q r) L) L) L :=
    lsum_congr2 (fun p q => lsumK (fun k => F u k p q) L) (fun p q => lsumK (fun r => W u p q r) L)
      (fun p q => step_b R L u hD p q) L L
  exact h1.trans (h2.trans (h3.trans h4))

end

/-- Adding two triple sums termwise. -/
theorem lsum_add3 (f g : K3 → K3 → K3 → Q) (L : List K3) :
    A (lsumK (fun p => lsumK (fun q => lsumK (fun r => f p q r) L) L) L)
      (lsumK (fun p => lsumK (fun q => lsumK (fun r => g p q r) L) L) L)
      = lsumK (fun p => lsumK (fun q => lsumK (fun r => A (f p q r) (g p q r)) L) L) L :=
  (lsum_add' (fun p => lsumK (fun q => lsumK (fun r => f p q r) L) L)
      (fun p => lsumK (fun q => lsumK (fun r => g p q r) L) L) L).trans
    (lsum_congr _ (fun p => lsumK (fun q => lsumK (fun r => A (f p q r) (g p q r)) L) L)
      (fun p => (lsum_add' (fun q => lsumK (fun r => f p q r) L) (fun q => lsumK (fun r => g p q r) L) L).trans
        (lsum_congr _ (fun q => lsumK (fun r => A (f p q r) (g p q r)) L)
          (fun q => lsum_add' (fun r => f p q r) (fun r => g p q r) L) L)) L)

theorem two_ne : A ratR.one ratR.one ≠ ratR.zero := by
  intro h
  have e : (A ratR.one ratR.one).num = ratR.zero.num := congrArg Q.num h
  have e1 : Int.ofNat 2 = Int.ofNat 0 := e
  exact Int.noConfusion e1 (fun h2 => Nat.noConfusion h2)

theorem half_zero (S : Q) (h : A S S = ratR.zero) : S = ratR.zero := by
  have e : M (A ratR.one ratR.one) S = A S S := by lib_ring
  rw [← e] at h
  cases rat_noZD _ _ h with
  | inl h2 => exact absurd h2 two_ne
  | inr h2 => exact h2

/-- **Energy orthogonality of the Galerkin nonlinearity, given the delta property.** -/
theorem tri_sum_zero (R : Nat) (L : List K3) (u : K3 → V) (hD : HD R L) (hR : ∀ k, vconj (u k) = u (kneg k))
    (hdiv : ∀ k, kdot k (u k) = cz) :
    lsumK (fun k => lsumK (fun p => term R u k p) L) L = ratR.zero := by
  apply half_zero
  have t := triple R L u hD hR
  generalize lsumK (fun k => lsumK (fun p => term R u k p) L) L = S at t ⊢
  have t2 : S = lsumK (fun p => lsumK (fun q => lsumK (fun r => W u p r q) L) L) L :=
    t.trans (lsum_congr (fun p => lsumK (fun q => lsumK (fun r => W u p q r) L) L)
      (fun p => lsumK (fun q => lsumK (fun r => W u p r q) L) L)
      (fun p => lsum_swap (fun q r => W u p q r) L L) L)
  have pw : ∀ p q r, A (W u p q r) (W u p r q) = ratR.zero := by
    intro p q r
    unfold W
    rw [dl_iff q (kneg (kadd p r)) r (kneg (kadd p q)) _ (iff2 p q r), dl_add]
    apply dl_zero
    intro hr
    apply triad_pair (u p) (u q) (u r) p q r (hdiv p)
    · rw [hr]; show q.1 = -p.1 - -(p.1 + q.1); lib_int
    · rw [hr]; show q.2.1 = -p.2.1 - -(p.2.1 + q.2.1); lib_int
    · rw [hr]; show q.2.2 = -p.2.2 - -(p.2.2 + q.2.2); lib_int
  have e : A S S = lsumK (fun p => lsumK (fun q => lsumK (fun r => A (W u p q r) (W u p r q)) L) L) L := by
    have e0 := lsum_add3 (fun p q r => W u p q r) (fun p q r => W u p r q) L
    rw [← t, ← t2] at e0
    exact e0
  rw [e]
  apply lsum_zero'
  intro p
  apply lsum_zero'
  intro q
  apply lsum_zero'
  intro r
  exact pw p q r

end TriZero

#print axioms TriZero.kadd
#print axioms TriZero.dl
#print axioms TriZero.HD
#print axioms TriZero.ite_iff
#print axioms TriZero.dl_iff
#print axioms TriZero.dl_add
#print axioms TriZero.dl_zero
#print axioms TriZero.natAbs_neg'
#print axioms TriZero.nbox
#print axioms TriZero.k_ext
#print axioms TriZero.iff1
#print axioms TriZero.iff2
#print axioms TriZero.term_if
#print axioms TriZero.W
#print axioms TriZero.lsum_congr2
#print axioms TriZero.lsum_zero'
#print axioms TriZero.lsum_add'
#print axioms TriZero.F
#print axioms TriZero.step_a
#print axioms TriZero.step_b
#print axioms TriZero.triple
#print axioms TriZero.lsum_add3
#print axioms TriZero.two_ne
#print axioms TriZero.half_zero
#print axioms TriZero.tri_sum_zero
