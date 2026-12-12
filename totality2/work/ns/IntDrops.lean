/-
  ns/IntDrops.lean — T37 cycle 719 (goal G432): in an integer Crank–Nicolson Galerkin scheme the energy drops
  strictly at most E₀ times.

  Lean 4 core plus ns/IntOrd (intR, intCone), NSChain (cn_global), lib/IntRing (lib_int).
    succ_le_of_ne  x ≤ y, x ≠ y  ⇒  x + 1 ≤ y                  (in ℤ)
    drops_le       e(t+1) ≤ e(t) for all t  ⇒  #{t < T : e(t+1) ≠ e(t)} + e(T) ≤ e(0)
    step_mono      CN step with neutral nonlinearity  ⇒  E(t+1) ≤ E(t)   (cn_global on the shifted solution)
    int_drops      #{t < T : E(t+1) ≠ E(t)} ≤ E(0)            for every T
  For integer data the scheme is energy-conserving except at no more than E₀ steps, whatever the time horizon.
-/
import ns.IntOrd

namespace IntDrops
open DetChain NSChain DyadicSmallGlobal LibInt IntOrd

theorem succ_le_of_ne (x y : Int) (h : Le intR intCone x y) (hne : x ≠ y) : Le intR intCone (x + 1) y := by
  cases h with
  | intro d hd =>
    cases hd.1 with
    | intro n hn =>
      match n, hn with
      | 0, hn =>
        have e : x = y := by
          have h2 : x + d = y := hd.2
          rw [← h2, hn]; show x = x + 0; lib_int
        exact absurd e hne
      | n + 1, hn =>
        refine ⟨Int.ofNat n, ⟨n, rfl⟩, ?_⟩
        have h2 : x + d = y := hd.2
        rw [← h2, hn]
        show x + 1 + Int.ofNat n = x + (Int.ofNat n + 1)
        lib_int

def dr (e : Nat → Int) (t : Nat) : Int :=
  match Int.decEq (e (t + 1)) (e t) with
  | isTrue _ => 0
  | isFalse _ => 1

theorem dr_step (e : Nat → Int) (t : Nat) (h : Le intR intCone (e (t + 1)) (e t)) :
    Le intR intCone (dr e t + e (t + 1)) (e t) := by
  unfold dr
  cases Int.decEq (e (t + 1)) (e t) with
  | isTrue q =>
    show Le intR intCone (0 + e (t + 1)) (e t)
    have z : (0 : Int) + e (t + 1) = e (t + 1) := by lib_int
    rw [z]; exact h
  | isFalse q =>
    show Le intR intCone (1 + e (t + 1)) (e t)
    have z : (1 : Int) + e (t + 1) = e (t + 1) + 1 := by lib_int
    rw [z]; exact succ_le_of_ne _ _ h q

theorem drops_le (e : Nat → Int) (mono : ∀ t, Le intR intCone (e (t + 1)) (e t)) :
    ∀ T, Le intR intCone (sumN intR (dr e) T + e T) (e 0)
  | 0 => by
    show Le intR intCone (0 + e 0) (e 0)
    have z : (0 : Int) + e 0 = e 0 := by lib_int
    rw [z]; exact le_refl' intR intCone _
  | T + 1 => by
    have r : sumN intR (dr e) (T + 1) + e (T + 1) = sumN intR (dr e) T + (dr e T + e (T + 1)) := by
      show sumN intR (dr e) T + dr e T + e (T + 1) = sumN intR (dr e) T + (dr e T + e (T + 1)); lib_int
    rw [r]
    exact le_trans' intR intCone _ _ _
      (le_add2 (sumN intR (dr e) T) _ _ (dr_step e T (mono T))) (drops_le e mono T)
where
  le_add2 (s x y : Int) (h : Le intR intCone x y) : Le intR intCone (s + x) (s + y) := by
    cases h with
    | intro d hd => exact ⟨d, hd.1, by rw [← hd.2]; show s + x + d = s + (x + d); lib_int⟩

def En (a : Nat → Nat → Int) (N t : Nat) : Int := sumN intR (fun n => intR.mul (a t n) (a t n)) N

theorem step_mono (a : Nat → Nat → Int) (k : Nat → Int) (Nn : Nat → Nat → Int) (h nu : Int) (N : Nat)
    (hh : NN h) (hnu : NN nu) (hk : ∀ n, NN (k n))
    (step : ∀ t n, intR.add (a (t + 1) n) (intR.neg (a t n))
      = intR.mul h (intR.add (intR.neg (intR.mul nu (intR.mul (k n) (intR.add (a (t + 1) n) (a t n))))) (Nn t n)))
    (neutral : ∀ t, sumN intR (fun n => intR.mul (intR.add (a (t + 1) n) (a t n)) (Nn t n)) N = intR.zero)
    (t : Nat) : Le intR intCone (En a N (t + 1)) (En a N t) :=
  (cn_global intR intCone (fun u => a (t + u)) k (fun u => Nn (t + u)) h nu N hh hnu hk
    (fun u n => step (t + u) n) (fun u => neutral (t + u))).1 1

theorem int_drops (a : Nat → Nat → Int) (k : Nat → Int) (Nn : Nat → Nat → Int) (h nu : Int) (N : Nat)
    (hh : NN h) (hnu : NN nu) (hk : ∀ n, NN (k n))
    (step : ∀ t n, intR.add (a (t + 1) n) (intR.neg (a t n))
      = intR.mul h (intR.add (intR.neg (intR.mul nu (intR.mul (k n) (intR.add (a (t + 1) n) (a t n))))) (Nn t n)))
    (neutral : ∀ t, sumN intR (fun n => intR.mul (intR.add (a (t + 1) n) (a t n)) (Nn t n)) N = intR.zero)
    (T : Nat) : Le intR intCone (sumN intR (dr (En a N)) T) (En a N 0) := by
  have d := drops_le (En a N) (step_mono a k Nn h nu N hh hnu hk step neutral) T
  have hE : NN (En a N T) := sq_sum_nonneg intR intCone (a T) N
  exact le_trans' intR intCone _ _ _ ⟨_, hE, rfl⟩ d

end IntDrops

#print axioms IntDrops.succ_le_of_ne
#print axioms IntDrops.dr_step
#print axioms IntDrops.drops_le
#print axioms IntDrops.step_mono
#print axioms IntDrops.int_drops
