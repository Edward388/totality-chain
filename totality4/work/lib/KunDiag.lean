/-
  lib/KunDiag.lean — T46 shared library: off-diagonal vanishing of the Künneth pairing (agent1 SC S4e/S4h:
  H^N(X × Y) ⊇ ⊕_(P+Q=N) H^P ⊗ H^Q). For normalized φ, ψ and a cross product taken at front degree k ≠ P:
    ezp_cross_off   EZ^*_(P,Q)(φ ×_k ψ)(a, b) = 0     (k ≤ P + Q)
    kun_pair_off    ⟨φ ×_k ψ, γ ×_EZ γ'⟩ = 0 for chains of P- and Q-simplices
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AWEZGen
import lib.EZChain

namespace LibKunDiag
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibCrossProd LibNormCochain LibShufPath LibAWEZ LibShufSign
  LibAWEZGen LibEZChain LibSimpCochainMap

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat) (p1 p2 : Nat → Nat)
  (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)

include hp1 hp2 in
theorem ezp_cross_off (P Q k : Nat) (hk : k ≠ P) (hkn : k ≤ P + Q) (φ ψ : List Nat → R)
    (hφ : Normal K φ) (hψ : Normal K ψ) (a b : List Nat) (ha : a.length = P + 1) (hb : b.length = Q + 1) :
    ezp K pr P Q (cross K p1 p2 k φ ψ) a b = K.zero := by
  cases a with
  | nil => exact nomatch ha
  | cons x a' =>
    cases b with
    | nil => exact nomatch hb
    | cons y b' =>
      show sum (toSemi K) (fun w => K.mul (ssg K w) (cross K p1 p2 k φ ψ (walk pr (x :: a') (y :: b') w))) (sh (P + Q) P)
        = K.zero
      refine sum_sh_zero K P Q _ (fun w hs => ?_)
      show K.mul (ssg K w) (K.mul (φ (((walk pr (x :: a') (y :: b') w).take (k + 1)).map p1))
        (ψ (((walk pr (x :: a') (y :: b') w).drop k).map p2))) = K.zero
      cases Nat.lt_or_ge P k with
      | inl hlt =>
        rw [hφ _ (front_deg_gt pr p1 hp1 hs x a' y b' (Nat.succ.inj ha) (Nat.succ.inj hb) k hlt hkn)]; lib_ring
      | inr hge =>
        have hlt : k < P := by
          cases Nat.lt_or_ge k P with
          | inl h => exact h
          | inr h => exact absurd (Nat.le_antisymm hge h) hk
        rw [hψ _ (back_deg_lt pr p2 hp2 hs x a' y b' (Nat.succ.inj ha) (Nat.succ.inj hb) k hlt)]; lib_ring

include hp1 hp2 in
/-- **off-diagonal Künneth pairing vanishes.** -/
theorem kun_pair_off (P Q k : Nat) (hk : k ≠ P) (hkn : k ≤ P + Q) (φ ψ : List Nat → R)
    (hφ : Normal K φ) (hψ : Normal K ψ) (γ' : Chn R) (h' : AllN Q γ') :
    ∀ γ : Chn R, AllN P γ → ev K (cross K p1 p2 k φ ψ) (ezc K pr P Q γ γ') = K.zero := by
  intro γ h
  rw [ev_ezc]
  have inner : ∀ (e : List Nat × R), e.1.length = P + 1 → ∀ γ1 : Chn R, AllN Q γ1 →
      sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cross K p1 p2 k φ ψ) e.1 e'.1)) γ1 = K.zero := by
    intro e he γ1 h1
    induction γ1 with
    | nil => rfl
    | cons e' γ1 ih =>
      show K.add (K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cross K p1 p2 k φ ψ) e.1 e'.1)) _ = K.zero
      rw [ezp_cross_off K pr p1 p2 hp1 hp2 P Q k hk hkn φ ψ hφ hψ e.1 e'.1 he h1.1, ih h1.2]; lib_ring
  induction γ with
  | nil => rfl
  | cons e γ ih =>
    show K.add (sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cross K p1 p2 k φ ψ) e.1 e'.1)) γ') _
      = K.zero
    rw [inner e h.1 γ' h', ih h.2]; lib_ring

end LibKunDiag

#print axioms LibKunDiag.ezp_cross_off
#print axioms LibKunDiag.kun_pair_off
