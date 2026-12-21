/-
  lib/acc/AccNWDesign.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: the polynomial
  Nisan–Wigderson design. Over a commutative ring K without zero divisors with a duplicate-free list els of points,
  the set of a coefficient list p is S_p = {(x, p(x)) : x ∈ els}; two sets S_p, S_q meet exactly at the points where
  p and q agree. When p − q is not the zero list, the agreement points are fewer than the number of coefficients
  (LibPoly.roots_lt), so polynomials with k coefficients give sets of size |els| that pairwise meet in < k points.
    diffP, ev_diff, len_diff     p − q coefficientwise, its value, its length k when |p| = |q| = k
    agr, mem_agr, dist_agr       the agreement points (own filter) and their properties
    nw_inter                     ¬ AllZ (p − q) ⇒ |agr p q els| < |p − q|
    nw_design                    |p| = |q| = k, ¬ AllZ (p − q) ⇒ |agr p q els| < k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPrgLink
import lib.Poly

namespace LibAccNWDesign
open DetChain LibRing LibPoly

variable {R : Type} [DecidableEq R] (K : CRing R)

def negL : List R → List R
  | [] => []
  | b :: q => K.neg b :: negL q

def diffP : List R → List R → List R
  | [], q => negL K q
  | a :: p, q => match q with
    | [] => a :: p
    | b :: q' => K.add a (K.neg b) :: diffP p q'

omit [DecidableEq R] in
theorem ev_neg (x : R) : ∀ q : List R, ev K (negL K q) x = K.neg (ev K q x)
  | [] => by show K.zero = K.neg K.zero; lib_ring
  | b :: q => by
    show K.add (K.neg b) (K.mul x (ev K (negL K q) x)) = K.neg (K.add b (K.mul x (ev K q x)))
    rw [ev_neg x q]; lib_ring

omit [DecidableEq R] in
theorem len_neg : ∀ q : List R, (negL K q).length = q.length
  | [] => rfl
  | _ :: q => congrArg (· + 1) (len_neg q)

omit [DecidableEq R] in
theorem ev_diff (x : R) : ∀ p q : List R, ev K (diffP K p q) x = K.add (ev K p x) (K.neg (ev K q x))
  | [], q => by
    show ev K (negL K q) x = K.add K.zero (K.neg (ev K q x))
    rw [ev_neg]; lib_ring
  | a :: p, [] => by
    show ev K (a :: p) x = K.add (ev K (a :: p) x) (K.neg K.zero)
    lib_ring
  | a :: p, b :: q => by
    show K.add (K.add a (K.neg b)) (K.mul x (ev K (diffP K p q) x)) =
      K.add (K.add a (K.mul x (ev K p x))) (K.neg (K.add b (K.mul x (ev K q x))))
    rw [ev_diff x p q]; lib_ring

omit [DecidableEq R] in
theorem len_diff : ∀ (k : Nat) (p q : List R), p.length = k → q.length = k → (diffP K p q).length = k
  | _, [], q, h1, h2 => by
    show (negL K q).length = _
    rw [len_neg]; exact h2
  | _, _ :: _, [], h1, h2 => absurd (h1.trans h2.symm) (fun h => Nat.noConfusion h)
  | 0, _ :: _, _ :: _, h1, _ => Nat.noConfusion h1
  | k + 1, _ :: p, _ :: q, h1, h2 => by
    show (diffP K p q).length + 1 = k + 1
    exact congrArg (· + 1) (len_diff k p q (Nat.succ.inj h1) (Nat.succ.inj h2))

def agr (p q : List R) : List R → List R
  | [] => []
  | x :: l => match decEq (ev K p x) (ev K q x) with
    | isTrue _ => x :: agr p q l
    | isFalse _ => agr p q l

theorem mem_agr (p q : List R) : ∀ (l : List R) (b : R), b ∈ agr K p q l → b ∈ l ∧ ev K p b = ev K q b
  | [], _, h => nomatch h
  | x :: l, b, h => by
    unfold agr at h
    cases hd : decEq (ev K p x) (ev K q x) with
    | isTrue he =>
      rw [hd] at h
      cases h with
      | head => exact ⟨List.Mem.head _, he⟩
      | tail _ h' => exact ⟨List.Mem.tail _ (mem_agr p q l b h').1, (mem_agr p q l b h').2⟩
    | isFalse _ =>
      rw [hd] at h
      exact ⟨List.Mem.tail _ (mem_agr p q l b h).1, (mem_agr p q l b h).2⟩

theorem dist_agr (p q : List R) : ∀ l : List R, Dist l → Dist (agr K p q l)
  | [], _ => trivial
  | x :: l, ⟨h1, h2⟩ => by
    unfold agr
    cases decEq (ev K p x) (ev K q x) with
    | isTrue _ => exact ⟨fun b hb => h1 b (mem_agr K p q l b hb).1, dist_agr p q l h2⟩
    | isFalse _ => exact dist_agr p q l h2

/-- **Agreement points are fewer than the coefficients of the difference.** -/
theorem nw_inter (hK : NoZD K) (p q els : List R) (hd : Dist els) (hpq : ¬ AllZ K (diffP K p q)) :
    (agr K p q els).length < (diffP K p q).length := by
  refine roots_lt K hK _ _ hpq (dist_agr K p q els hd) (fun x hx => ?_)
  rw [ev_diff, (mem_agr K p q els x hx).2]
  lib_ring

/-- **The polynomial design: sets of polynomials with k coefficients meet in fewer than k points.** -/
theorem nw_design (hK : NoZD K) (k : Nat) (p q els : List R) (hd : Dist els) (hp : p.length = k) (hq : q.length = k)
    (hpq : ¬ AllZ K (diffP K p q)) : (agr K p q els).length < k := by
  have h := nw_inter K hK p q els hd hpq
  rw [len_diff K k p q hp hq] at h
  exact h

end LibAccNWDesign

#print axioms LibAccNWDesign.ev_neg
#print axioms LibAccNWDesign.len_neg
#print axioms LibAccNWDesign.ev_diff
#print axioms LibAccNWDesign.len_diff
#print axioms LibAccNWDesign.mem_agr
#print axioms LibAccNWDesign.dist_agr
#print axioms LibAccNWDesign.nw_inter
#print axioms LibAccNWDesign.nw_design
