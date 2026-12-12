/-
  lang/KronUniq — a factor is the interpolant of its values (Kronecker's factorisation over ℤ, TowerExists step T4,
  number-field route, step K5d). Over a ring without zero divisors two polynomials of length ≤ k that agree at k
  distinct nodes have difference with all coefficients 0; so the image of an integer factor g in a field (through
  a ring map φ, e.g. the cast ℤ → ℚ) is coefficientwise the Newton interpolant of the images of its values.
    ev_map          ev (map φ p) (φ x) = φ (ev p x)
    subP, ev_subP   difference of coefficient lists and its value
    dist_of         KronZero.DistL ⇒ LibPoly.Dist
    mem_zip_left    a node of xs occurs in xs.zip vs when the lengths agree
    uniq            length ≤ k, agreement at k distinct nodes ⇒ all coefficients of p − q are 0
    eq_interp       p of length ≤ k with p(x_i) = v_i ⇒ p − interp xs vs has all coefficients 0
    factor_interp   φ(g) − interp (φ x_i) (φ (g(x_i))) has all coefficients 0
  Lean 4 core plus lib/Poly and lang/KronInterp; proofs by hand (lib_ring), no axioms.
-/
import lib.Poly
import lib.RingTac
import lang.KronInterp

namespace KronUniq

open DetChain (CRing NoZD)
open LibPoly (ev addP mulC ev_addP ev_mulC AllZ Dist allZ_of_roots)
open ResEuclid (FieldT)
open KronZero (DistL)

/-- a ring map commutes with evaluation. -/
theorem ev_map {A B : Type} (KA : CRing A) (KB : CRing B) (φ : A → B)
    (hadd : ∀ a b, φ (KA.add a b) = KB.add (φ a) (φ b)) (hmul : ∀ a b, φ (KA.mul a b) = KB.mul (φ a) (φ b))
    (hz : φ KA.zero = KB.zero) : ∀ (p : List A) (x : A), ev KB (p.map φ) (φ x) = φ (ev KA p x)
  | [], _ => hz.symm
  | c :: p, x => by
    show KB.add (φ c) (KB.mul (φ x) (ev KB (p.map φ) (φ x))) = φ (KA.add c (KA.mul x (ev KA p x)))
    rw [ev_map KA KB φ hadd hmul hz p x, hadd, hmul]

theorem len_map {A B : Type} (φ : A → B) : ∀ l : List A, (l.map φ).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map φ l)

theorem mem_zip_left {A B : Type} (x : A) : ∀ (xs : List A) (vs : List B), xs.length = vs.length →
    List.Mem x xs → ∃ v, List.Mem (x, v) (xs.zip vs)
  | [], _, _, h => nomatch h
  | _ :: _, [], hl, _ => nomatch hl
  | y :: xs, w :: vs, hl, h => by
    cases h with
    | head => exact ⟨w, List.Mem.head _⟩
    | tail _ ht =>
      match mem_zip_left x xs vs (Nat.succ.inj hl) ht with
      | ⟨v, hv⟩ => exact ⟨v, List.Mem.tail _ hv⟩

section Uniq

variable {R : Type} (K : CRing R)

/-- p − q on coefficient lists. -/
def subP (p q : List R) : List R := addP K p (mulC K (K.neg K.one) q)

theorem ev_subP (p q : List R) (x : R) : ev K (subP K p q) x = K.add (ev K p x) (K.neg (ev K q x)) := by
  show ev K (addP K p (mulC K (K.neg K.one) q)) x = _
  rw [ev_addP, ev_mulC]
  lib_ring

theorem dist_of : ∀ xs : List R, DistL xs → Dist xs
  | [], _ => True.intro
  | _ :: xs, h => ⟨fun b hb e => h.1 b hb e, dist_of xs h.2⟩

/-- **two polynomials of length ≤ k agreeing at k distinct nodes are equal coefficientwise**. -/
theorem uniq (hK : NoZD K) (p q xs : List R) (hd : Dist xs) (hp : p.length ≤ xs.length)
    (hq : q.length ≤ xs.length) (he : ∀ x, List.Mem x xs → ev K p x = ev K q x) : AllZ K (subP K p q) :=
  allZ_of_roots K hK xs (subP K p q) hd
    (KronInterp.len_addP_le K _ _ _ hp (by rw [KronInterp.len_mulC]; exact hq))
    (fun x hx => by
      rw [ev_subP, he x hx]
      lib_ring)

/-- **a polynomial of length ≤ k is the interpolant of its values at k distinct nodes**. -/
theorem eq_interp (F : FieldT K) (hK : NoZD K) (p xs vs : List R) (hl : xs.length = vs.length) (hd : DistL xs)
    (hp : p.length ≤ xs.length) (hv : ∀ x v, List.Mem (x, v) (xs.zip vs) → ev K p x = v) :
    AllZ K (subP K p (KronInterp.interp K F xs vs)) :=
  uniq K hK p _ xs (dist_of xs hd) hp (KronInterp.len_interp K F xs vs) (fun x hx =>
    match mem_zip_left x xs vs hl hx with
    | ⟨v, hxv⟩ => (hv x v hxv).trans (KronInterp.interp_ev K F xs vs hd x v hxv).symm)

end Uniq

section Factor

variable {A R : Type} (KA : CRing A) (K : CRing R) (φ : A → R)

theorem zip_map_ev (hadd : ∀ a b, φ (KA.add a b) = K.add (φ a) (φ b))
    (hmul : ∀ a b, φ (KA.mul a b) = K.mul (φ a) (φ b)) (hz : φ KA.zero = K.zero) (g : List A) :
    ∀ (xs : List A) (x v : R), List.Mem (x, v) ((xs.map φ).zip ((xs.map (ev KA g)).map φ)) →
      ev K (g.map φ) x = v
  | [], _, _, h => nomatch h
  | y :: xs, x, v, h => by
    have h' : List.Mem (x, v) ((φ y, φ (ev KA g y)) :: (xs.map φ).zip ((xs.map (ev KA g)).map φ)) := h
    cases h' with
    | head => exact ev_map KA K φ hadd hmul hz g y
    | tail _ ht => exact zip_map_ev hadd hmul hz g xs x v ht

/-- **the image of a factor is the interpolant of the images of its values** (K5d: a factor g of f with
    |g| ≤ k is recovered from its value tuple at k distinct nodes). -/
theorem factor_interp (hadd : ∀ a b, φ (KA.add a b) = K.add (φ a) (φ b))
    (hmul : ∀ a b, φ (KA.mul a b) = K.mul (φ a) (φ b)) (hz : φ KA.zero = K.zero) (F : FieldT K) (hK : NoZD K)
    (g xs : List A) (hd : DistL (xs.map φ)) (hg : g.length ≤ xs.length) :
    AllZ K (subP K (g.map φ) (KronInterp.interp K F (xs.map φ) ((xs.map (ev KA g)).map φ))) :=
  eq_interp K F hK (g.map φ) (xs.map φ) ((xs.map (ev KA g)).map φ)
    (by rw [len_map, len_map, len_map])
    hd (by rw [len_map, len_map]; exact hg) (zip_map_ev KA K φ hadd hmul hz g xs)

end Factor

end KronUniq

#print axioms KronUniq.ev_map
#print axioms KronUniq.len_map
#print axioms KronUniq.mem_zip_left
#print axioms KronUniq.ev_subP
#print axioms KronUniq.dist_of
#print axioms KronUniq.uniq
#print axioms KronUniq.eq_interp
#print axioms KronUniq.zip_map_ev
#print axioms KronUniq.factor_interp
