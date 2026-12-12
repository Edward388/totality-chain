/-
  ns/LerayDiscrete.lean — T37 cycle 66: the discrete Leray energy inequality, 2D and 3D.

  Lean 4 core plus NSChain (cn_energy, Cone, Le, sumN). For a run of Crank–Nicolson steps
  a^{t+1} from a^t (every t, energy-neutral nonlinearity — true for every Galerkin truncation in any
  dimension), with E_t = Σ_n (a^t_n)² and D_t = Σ_n k_n (a^{t+1}_n + a^t_n)²:
      E_T + Σ_{t<T} hν D_t = E_0                 (energy equality, every T)       leray_eq
      Σ_{t<T} hν D_t ≤ E_0,   E_T ≤ E_0           (Leray: dissipation bounded)     leray_le
  uniformly in the truncation size N and the number of steps T. This is the a priori bound that every
  3D weak-solution construction rests on; R1 asks for the same uniformity one derivative higher.
    tele_run   E(t+1) + d t = E t  ⇒  E T + Σ_{t<T} d t = E 0
-/
import NSChain
import lib.RingTac

namespace LerayDiscrete
open DetChain NSChain LibRing

section Ring
variable {R : Type} (K : CRing R)

theorem tele_run (E d : Nat → R) (h : ∀ t, K.add (E (t + 1)) (d t) = E t) :
    ∀ T, K.add (E T) (sumN K d T) = E 0
  | 0 => by show K.add (E 0) K.zero = E 0; lib_ring
  | T + 1 => by
    show K.add (E (T + 1)) (K.add (sumN K d T) (d T)) = E 0
    rw [← tele_run E d h T, ← h T]; lib_ring

def En (a : Nat → Nat → R) (N t : Nat) : R := sumN K (fun n => K.mul (a t n) (a t n)) N

def Dn (a : Nat → Nat → R) (k : Nat → R) (h nu : R) (N t : Nat) : R :=
  K.mul h (K.mul nu (sumN K (fun n => K.mul (k n) (K.mul (K.add (a (t + 1) n) (a t n))
    (K.add (a (t + 1) n) (a t n)))) N))

/-- **Energy equality** along a run. -/
theorem leray_eq (a : Nat → Nat → R) (k : Nat → R) (Nn : Nat → Nat → R) (h nu : R) (N : Nat)
    (step : ∀ t n, K.add (a (t + 1) n) (K.neg (a t n))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (K.add (a (t + 1) n) (a t n))))) (Nn t n)))
    (neutral : ∀ t, sumN K (fun n => K.mul (K.add (a (t + 1) n) (a t n)) (Nn t n)) N = K.zero) (T : Nat) :
    K.add (En K a N T) (sumN K (Dn K a k h nu N) T) = En K a N 0 :=
  tele_run K (En K a N) (Dn K a k h nu N)
    (fun t => cn_energy K (a t) (a (t + 1)) k (Nn t) h nu N (step t) (neutral t)) T

/-- **Leray**: total dissipation ≤ initial energy, and E_T ≤ E_0. -/
theorem leray_le (P : Cone K) (a : Nat → Nat → R) (k : Nat → R) (Nn : Nat → Nat → R) (h nu : R) (N : Nat)
    (hh : P.nn h) (hnu : P.nn nu) (hk : ∀ n, P.nn (k n))
    (step : ∀ t n, K.add (a (t + 1) n) (K.neg (a t n))
      = K.mul h (K.add (K.neg (K.mul nu (K.mul (k n) (K.add (a (t + 1) n) (a t n))))) (Nn t n)))
    (neutral : ∀ t, sumN K (fun n => K.mul (K.add (a (t + 1) n) (a t n)) (Nn t n)) N = K.zero) (T : Nat) :
    Le K P (sumN K (Dn K a k h nu N) T) (En K a N 0) ∧ Le K P (En K a N T) (En K a N 0) := by
  have eq := leray_eq K a k Nn h nu N step neutral T
  have hE : P.nn (En K a N T) := sumN_nn K P _ (fun n => P.nn_sq _) N
  have hD : P.nn (sumN K (Dn K a k h nu N) T) :=
    sumN_nn K P _ (fun t => dissipation_nonneg K P h nu k _ N hh hnu hk) T
  refine ⟨⟨En K a N T, hE, ?_⟩, ⟨_, hD, eq⟩⟩
  rw [K.add_comm]; exact eq

end Ring

end LerayDiscrete

#print axioms LerayDiscrete.tele_run
#print axioms LerayDiscrete.leray_eq
#print axioms LerayDiscrete.leray_le
