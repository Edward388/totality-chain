/-
  lib/RootZeroHom.lean — T46 shared library: checking the constant-term condition of lib/RootZeroTest through one
  reduction map, and congruences of polynomial values (agent1 LGL TowerExists, path (2)).
    hom_pw          φ(a^n) = φ(a)^n for φ preserving products and 1
    div_map         x ∈ t^N R ⇒ φ(x) ∈ φ(t)^N L
    not_div_of_map  φ(t)^N = 0 and φ(x) ≠ 0 in L ⇒ x ∉ t^N R
    zero_test_map   the zero test with the condition c ∉ t^N R replaced by φ(t)^N = 0, φ(c) ≠ 0
    ev_congr        α ≡ β (mod t^N) ⇒ P(α) ≡ P(β) (mod t^N)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RootZeroTest

namespace LibRootZeroHom
open DetChain LibRing LibPoly LibFrobLift LibRootZeroTest

variable {R S : Type} (K : CRing R) (L : CRing S)

theorem hom_pw (φ : R → S) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b)) (hone : φ K.one = L.one) (a : R) :
    ∀ n, φ (pw K a n) = pw L (φ a) n
  | 0 => hone
  | n + 1 => by
    show φ (K.mul (pw K a n) a) = L.mul (pw L (φ a) n) (φ a)
    rw [hmul, hom_pw φ hmul hone a n]

theorem div_map (φ : R → S) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b)) (hone : φ K.one = L.one)
    (t : R) (N : Nat) (x : R) (h : Div K t N x) : Div L (φ t) N (φ x) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨φ s, by rw [hs, hmul, hom_pw K L φ hmul hone]⟩

/-- **x ∉ t^N R, witnessed by one reduction map.** -/
theorem not_div_of_map (φ : R → S) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b)) (hone : φ K.one = L.one)
    (t : R) (N : Nat) (x : R) (ht : pw L (φ t) N = L.zero) (hx : φ x ≠ L.zero) : ¬ Div K t N x := by
  intro h
  obtain ⟨s, hs⟩ := div_map K L φ hmul hone t N x h
  apply hx
  rw [hs, ht]; lib_ring

/-- **Zero test with a reduction map**: φ(t)^N = 0, φ(c) ≠ 0. -/
theorem zero_test_map (hK : NoZD K) (φ : R → S) (hmul : ∀ a b, φ (K.mul a b) = L.mul (φ a) (φ b))
    (hone : φ K.one = L.one) (t : R) (N j : Nat) (c α a : R) (q : List R)
    (hroot : K.mul (pw K α j) (ev K (c :: q) α) = K.zero) (ht : pw L (φ t) N = L.zero) (hc : φ c ≠ L.zero)
    (happ : Div K t N (K.add α (K.neg a))) : α = K.zero ↔ Div K t N a :=
  zero_test K hK t N j c α a q hroot (not_div_of_map K L φ hmul hone t N c ht hc) happ

/-- **α ≡ β (mod t^N) ⇒ P(α) ≡ P(β) (mod t^N).** -/
theorem ev_congr (t : R) (N : Nat) (α β : R) (h : Div K t N (K.add α (K.neg β))) :
    ∀ p : List R, Div K t N (K.add (ev K p α) (K.neg (ev K p β)))
  | [] => ⟨K.zero, by show K.add K.zero (K.neg K.zero) = _; lib_ring⟩
  | c :: p => by
    obtain ⟨u, hu⟩ := h
    obtain ⟨v, hv⟩ := ev_congr t N α β ⟨u, hu⟩ p
    refine ⟨K.add (K.mul u (ev K p α)) (K.mul β v), ?_⟩
    show K.add (K.add c (K.mul α (ev K p α))) (K.neg (K.add c (K.mul β (ev K p β)))) = _
    have e : K.add (K.add c (K.mul α (ev K p α))) (K.neg (K.add c (K.mul β (ev K p β))))
        = K.add (K.mul (K.add α (K.neg β)) (ev K p α)) (K.mul β (K.add (ev K p α) (K.neg (ev K p β)))) := by lib_ring
    rw [e, hu, hv]; lib_ring

end LibRootZeroHom

#print axioms LibRootZeroHom.hom_pw
#print axioms LibRootZeroHom.div_map
#print axioms LibRootZeroHom.not_div_of_map
#print axioms LibRootZeroHom.zero_test_map
#print axioms LibRootZeroHom.ev_congr
