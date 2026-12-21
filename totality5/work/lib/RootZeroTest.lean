/-
  lib/RootZeroTest.lean — T46 shared library: deciding whether an algebraic element is zero from one t-adic
  approximation (agent1 LGL TowerExists, path (2): zero test for algebraic l-adic numbers).
  Let α be a root of x^j · Q(x) with Q = c + x·q(x) (coefficient list c :: q), in a ring without zero divisors.
  If c is not divisible by t^N, then one approximation a with α ≡ a (mod t^N) decides α = 0:
    root_const_div  Q(α) = 0 and α ∈ t^N R  ⇒  c ∈ t^N R
    pw_eq_zero      α^j = 0 ⇒ α = 0  (no zero divisors)
    zero_test       α = 0  ↔  a ∈ t^N R
    zero_dec        if membership of a in t^N R is decided, so is α = 0
    eq_dec          the same for α = β when α − β is such a root
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobLift
import lib.Poly

namespace LibRootZeroTest
open DetChain LibRing LibPoly LibFrobLift

variable {R : Type} (K : CRing R)

/-- **A root in t^N R forces the constant term into t^N R.** -/
theorem root_const_div (t : R) (N : Nat) (c α : R) (q : List R) (h : ev K (c :: q) α = K.zero)
    (hα : Div K t N α) : Div K t N c := by
  obtain ⟨s, hs⟩ := hα
  refine ⟨K.neg (K.mul s (ev K q α)), ?_⟩
  have h' : K.add c (K.mul α (ev K q α)) = K.zero := h
  have e : c = K.neg (K.mul α (ev K q α)) := by
    have : c = K.add (K.add c (K.mul α (ev K q α))) (K.neg (K.mul α (ev K q α))) := by lib_ring
    rw [this, h']; lib_ring
  rw [e, hs]; lib_ring

theorem pw_eq_zero (hK : NoZD K) (α : R) : ∀ j, pw K α j = K.zero → α = K.zero
  | 0, h => by
    have h1 : K.one = K.zero := h
    show α = K.zero
    have : α = K.mul α K.one := by lib_ring
    rw [this, h1]; lib_ring
  | j + 1, h => by
    have h' : K.mul (pw K α j) α = K.zero := h
    cases hK _ _ h' with
    | inl h0 => exact pw_eq_zero hK α j h0
    | inr h0 => exact h0

theorem div_sub (t : R) (N : Nat) {x y : R} (hx : Div K t N x) (hy : Div K t N y) : Div K t N (K.add x (K.neg y)) := by
  obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy
  exact ⟨K.add u (K.neg v), by rw [hu, hv]; lib_ring⟩

/-- **Zero test**: α a root of x^j·(c :: q), c ∉ t^N R, α − a ∈ t^N R. Then α = 0 iff a ∈ t^N R. -/
theorem zero_test (hK : NoZD K) (t : R) (N j : Nat) (c α a : R) (q : List R)
    (hroot : K.mul (pw K α j) (ev K (c :: q) α) = K.zero) (hc : ¬ Div K t N c)
    (happ : Div K t N (K.add α (K.neg a))) : α = K.zero ↔ Div K t N a := by
  constructor
  · intro h0
    have e : a = K.add α (K.neg (K.add α (K.neg a))) := by lib_ring
    have hα : Div K t N α := by rw [h0]; exact div_zero K t N
    rw [e]
    exact div_sub K t N hα happ
  · intro ha
    have hα : Div K t N α := by
      have e : α = K.add (K.add α (K.neg a)) a := by lib_ring
      rw [e]; exact div_add K t N happ ha
    cases hK _ _ hroot with
    | inl hp => exact pw_eq_zero K hK α j hp
    | inr hq => exact absurd (root_const_div K t N c α q hq hα) hc

/-- **α = 0 is decided** once membership of the approximation a in t^N R is decided. -/
theorem zero_dec (hK : NoZD K) (t : R) (N j : Nat) (c α a : R) (q : List R)
    (hroot : K.mul (pw K α j) (ev K (c :: q) α) = K.zero) (hc : ¬ Div K t N c)
    (happ : Div K t N (K.add α (K.neg a))) (hd : Div K t N a ∨ ¬ Div K t N a) : α = K.zero ∨ α ≠ K.zero :=
  match hd with
  | Or.inl ha => Or.inl ((zero_test K hK t N j c α a q hroot hc happ).2 ha)
  | Or.inr hna => Or.inr (fun h0 => hna ((zero_test K hK t N j c α a q hroot hc happ).1 h0))

/-- **α = β is decided** when α − β is a root of x^j·(c :: q) with c ∉ t^N R and approximated by a. -/
theorem eq_dec (hK : NoZD K) (t : R) (N j : Nat) (c α β a : R) (q : List R)
    (hroot : K.mul (pw K (K.add α (K.neg β)) j) (ev K (c :: q) (K.add α (K.neg β))) = K.zero) (hc : ¬ Div K t N c)
    (happ : Div K t N (K.add (K.add α (K.neg β)) (K.neg a))) (hd : Div K t N a ∨ ¬ Div K t N a) :
    α = β ∨ α ≠ β :=
  match zero_dec K hK t N j c _ a q hroot hc happ hd with
  | Or.inl h0 => Or.inl (by
      have e : α = K.add (K.add α (K.neg β)) β := by lib_ring
      rw [e, h0]; lib_ring)
  | Or.inr hn => Or.inr (fun he => hn (by rw [he]; lib_ring))

end LibRootZeroTest

#print axioms LibRootZeroTest.root_const_div
#print axioms LibRootZeroTest.pw_eq_zero
#print axioms LibRootZeroTest.div_sub
#print axioms LibRootZeroTest.zero_test
#print axioms LibRootZeroTest.zero_dec
#print axioms LibRootZeroTest.eq_dec
