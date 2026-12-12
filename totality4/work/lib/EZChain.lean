/-
  lib/EZChain.lean — T46 shared library: the Eilenberg–Zilber product of chains and the Künneth pairing
  (agent1 SC S4e/S4h: fundamental class of X × Y, Künneth matrices). For chains γ of P-simplices of X and γ' of
  Q-simplices of Y,  γ ×_EZ γ' = Σ_(a,c) Σ_(b,c') c c' Σ_(w shuffle) (−1)^w [walk a b w].
    ev_ezs, ev_ezr, ev_ezc   ⟨θ, γ ×_EZ γ'⟩ = Σ Σ c c' EZ^*θ(a, b)
    ezp_cross                EZ^*(φ × ψ)(a, b) = φ(a) ψ(b)  (φ normalized)
    kun_pair                 ⟨φ × ψ, γ ×_EZ γ'⟩ = ⟨φ, γ⟩ ⟨ψ, γ'⟩
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ShufSign
import lib.SimpCap

namespace LibEZChain
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCap LibCrossProd LibNormCochain LibShufPath LibAWEZ LibShufSign

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat)

/-- the shuffle chain of one pair of simplices. -/
def ezs (P Q : Nat) (a b : List Nat) (c : R) : Chn R :=
  (sh (P + Q) P).map (fun w => (walk pr a b w, K.mul c (ssg K w)))

/-- one simplex of X against a chain of Y. -/
def ezr (P Q : Nat) (e : List Nat × R) : Chn R → Chn R
  | [] => []
  | e' :: γ' => ezs K pr P Q e.1 e'.1 (K.mul e.2 e'.2) ++ ezr P Q e γ'

/-- the Eilenberg–Zilber product of chains. -/
def ezc (P Q : Nat) : Chn R → Chn R → Chn R
  | [], _ => []
  | e :: γ, γ' => ezr K pr P Q e γ' ++ ezc P Q γ γ'

theorem ev_ezs (P Q : Nat) (θ : List Nat → R) (a b : List Nat) (c : R) :
    ev K θ (ezs K pr P Q a b c) = K.mul c (ezp K pr P Q θ a b) := by
  show sum (toSemi K) (fun e => K.mul e.2 (θ e.1)) ((sh (P + Q) P).map (fun w => (walk pr a b w, K.mul c (ssg K w)))) = _
  rw [sum_map]
  show _ = K.mul c (sum (toSemi K) (fun w => K.mul (ssg K w) (θ (walk pr a b w))) (sh (P + Q) P))
  refine Eq.trans ?_ (mul_sum (toSemi K) c _ _).symm
  exact sum_ext (toSemi K) _ _ (fun w => by
    show K.mul (K.mul c (ssg K w)) (θ (walk pr a b w)) = K.mul c (K.mul (ssg K w) (θ (walk pr a b w))); lib_ring) _

theorem ev_ezr (P Q : Nat) (θ : List Nat → R) (e : List Nat × R) : ∀ γ' : Chn R,
    ev K θ (ezr K pr P Q e γ') = sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q θ e.1 e'.1)) γ'
  | [] => rfl
  | e' :: γ' => by
    show ev K θ (ezs K pr P Q e.1 e'.1 (K.mul e.2 e'.2) ++ ezr K pr P Q e γ') = _
    rw [ev_app, ev_ezs, ev_ezr P Q θ e γ']; rfl

theorem ev_ezc (P Q : Nat) (θ : List Nat → R) (γ' : Chn R) : ∀ γ : Chn R,
    ev K θ (ezc K pr P Q γ γ')
      = sum (toSemi K) (fun e => sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q θ e.1 e'.1)) γ') γ
  | [] => rfl
  | e :: γ => by
    show ev K θ (ezr K pr P Q e γ' ++ ezc K pr P Q γ γ') = _
    rw [ev_app, ev_ezr, ev_ezc P Q θ γ' γ]; rfl

variable (p1 p2 : Nat → Nat) (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)

include hp1 hp2 in
theorem ezp_cross (P Q : Nat) (φ ψ : List Nat → R) (hφ : Normal K φ) (a b : List Nat)
    (ha : a.length = P + 1) (hb : b.length = Q + 1) : ezp K pr P Q (cross K p1 p2 P φ ψ) a b = K.mul (φ a) (ψ b) := by
  cases a with
  | nil => exact nomatch ha
  | cons x a' =>
    cases b with
    | nil => exact nomatch hb
    | cons y b' =>
      show sum (toSemi K) (fun w => K.mul (ssg K w) (cross K p1 p2 P φ ψ (walk pr (x :: a') (y :: b') w))) (sh (P + Q) P) = _
      rw [aw_ez pr p1 p2 hp1 hp2 K P Q (ssg K) φ ψ hφ x a' y b' (Nat.succ.inj ha) (Nat.succ.inj hb), ssg_idw]
      lib_ring

/-- all simplices of a chain have n + 1 vertices. -/
def AllN (n : Nat) : Chn R → Prop
  | [] => True
  | e :: γ => e.1.length = n + 1 ∧ AllN n γ

include hp1 hp2 in
/-- **the Künneth pairing**: ⟨φ × ψ, γ ×_EZ γ'⟩ = ⟨φ, γ⟩ ⟨ψ, γ'⟩. -/
theorem kun_pair (P Q : Nat) (φ ψ : List Nat → R) (hφ : Normal K φ) (γ' : Chn R) (h' : AllN Q γ') :
    ∀ γ : Chn R, AllN P γ → ev K (cross K p1 p2 P φ ψ) (ezc K pr P Q γ γ') = K.mul (ev K φ γ) (ev K ψ γ')
  | [], _ => by show K.zero = K.mul K.zero _; lib_ring
  | e :: γ, h => by
    have inner : ∀ γ'' : Chn R, AllN Q γ'' →
        sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cross K p1 p2 P φ ψ) e.1 e'.1)) γ''
          = K.mul (K.mul e.2 (φ e.1)) (ev K ψ γ'') := by
      intro γ'' hγ''
      induction γ'' with
      | nil => show K.zero = K.mul _ K.zero; lib_ring
      | cons e' γ'' ih =>
        show K.add (K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cross K p1 p2 P φ ψ) e.1 e'.1)) _
          = K.mul (K.mul e.2 (φ e.1)) (K.add (K.mul e'.2 (ψ e'.1)) (ev K ψ γ''))
        rw [ezp_cross K pr p1 p2 hp1 hp2 P Q φ ψ hφ e.1 e'.1 h.1 hγ''.1, ih hγ''.2]
        lib_ring
    rw [ev_ezc]
    show K.add (sum (toSemi K) (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cross K p1 p2 P φ ψ) e.1 e'.1)) γ')
        (sum (toSemi K) (fun e => sum (toSemi K)
          (fun e' => K.mul (K.mul e.2 e'.2) (ezp K pr P Q (cross K p1 p2 P φ ψ) e.1 e'.1)) γ') γ)
      = K.mul (K.add (K.mul e.2 (φ e.1)) (ev K φ γ)) (ev K ψ γ')
    rw [inner γ' h', ← ev_ezc, kun_pair P Q φ ψ hφ γ' h' γ h.2]
    lib_ring

end LibEZChain

#print axioms LibEZChain.ev_ezs
#print axioms LibEZChain.ev_ezr
#print axioms LibEZChain.ev_ezc
#print axioms LibEZChain.ezp_cross
#print axioms LibEZChain.kun_pair
