/-
  ns/DissBudget.lean — T37 cycle 740 (goal G453): the exact dissipation budget of a Crank–Nicolson Galerkin scheme
  over any commutative ring, and its bound over any ordered ring (ℚ included).

  Lean 4 core plus NSChain (cn_energy, dissipation_nonneg), lib/RingTac (lib_ring).
    budget       E(T) + Σ_{t<T} D_t = E(0),  D_t = h ν Σ_n k_n (a_{t+1}(n) + a_t(n))²     (exact)
    budget_le    Σ_{t<T} D_t ≤ E(0)      (only E(T) ≥ 0 is used)
  The total dissipation over all time is bounded by the initial energy: the discrete form of
  ν ∫₀^∞ ‖∇u‖² dt ≤ ½‖u₀‖².
-/
import NSChain
import lib.RingTac

namespace DissBudget
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R)

def En (a : Nat → Nat → R) (N t : Nat) : R := sumN K (fun n => K.mul (a t n) (a t n)) N
def D (a : Nat → Nat → R) (k : Nat → R) (h nu : R) (N t : Nat) : R :=
  K.mul h (K.mul nu (sumN K (fun n => K.mul (k n) (K.mul (K.add (a (t + 1) n) (a t n)) (K.add (a (t + 1) n) (a t n)))) N))

theorem budget (a : Nat → Nat → R) (k : Nat → R) (Nn : Nat → Nat → R) (h nu : R) (N : Nat)
    (step : ∀ t n, K.add (a (t + 1) n) (K.neg (a t n))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (K.add (a (t + 1) n) (a t n))))) (Nn t n)))
    (neutral : ∀ t, sumN K (fun n => K.mul (K.add (a (t + 1) n) (a t n)) (Nn t n)) N = K.zero) :
    ∀ T, K.add (En K a N T) (sumN K (D K a k h nu N) T) = En K a N 0
  | 0 => by show K.add (En K a N 0) K.zero = En K a N 0; lib_ring
  | T + 1 => by
    have e := cn_energy K (a T) (a (T + 1)) k (Nn T) h nu N (step T) (neutral T)
    have ih := budget a k Nn h nu N step neutral T
    show K.add (En K a N (T + 1)) (K.add (sumN K (D K a k h nu N) T) (D K a k h nu N T)) = En K a N 0
    have r : K.add (En K a N (T + 1)) (K.add (sumN K (D K a k h nu N) T) (D K a k h nu N T))
        = K.add (K.add (En K a N (T + 1)) (D K a k h nu N T)) (sumN K (D K a k h nu N) T) := by lib_ring
    rw [r]
    have e' : K.add (En K a N (T + 1)) (D K a k h nu N T) = En K a N T := e
    rw [e', ih]

theorem budget_le (P : Cone K) (a : Nat → Nat → R) (k : Nat → R) (Nn : Nat → Nat → R) (h nu : R) (N : Nat)
    (step : ∀ t n, K.add (a (t + 1) n) (K.neg (a t n))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (K.add (a (t + 1) n) (a t n))))) (Nn t n)))
    (neutral : ∀ t, sumN K (fun n => K.mul (K.add (a (t + 1) n) (a t n)) (Nn t n)) N = K.zero) (T : Nat) :
    Le K P (sumN K (D K a k h nu N) T) (En K a N 0) :=
  ⟨En K a N T, sq_sum_nonneg K P (a T) N, by
    rw [K.add_comm]; exact budget K a k Nn h nu N step neutral T⟩

end Gen

end DissBudget

#print axioms DissBudget.budget
#print axioms DissBudget.budget_le
