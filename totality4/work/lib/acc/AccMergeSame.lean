/-
  lib/acc/AccMergeSame.lean — T46 shared library, P vs NP cell 5' (round 1099). Merging two MOD_3 gates on the same
  input set in an XOR circuit: the pointwise XOR tx of two period-3 gate functions computes the XOR of the two gates
  (ev_tx), so the last two gates of xsF with S (r+1) = S r are one gate with function tx (gates_merge, via xsF_merge).
  This is the normalization needed before the kill-consistency statement for large gates (PNP_MAG 1098).
    tx, rot_tx, ev_tx, tx_self, xor_assoc', xsF_merge, gates_merge
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubXor
import lib.acc.AccSubXorTop
import lib.acc.AccFacetCount
namespace LibAccMergeSame
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev rot)
open LibAccSubXorTop (xsF)
open LibAccFacetCount (cntS)

/-- pointwise XOR of two period-3 gate functions. -/
def tx (t u : T3) : T3 := ⟨xor t.a u.a, xor t.b u.b, xor t.c u.c⟩

theorem rot_tx (t u : T3) : rot (tx t u) = tx (rot t) (rot u) := rfl

/-- **Two gates on the same count merge into one**: ev t c xor ev u c = ev (tx t u) c. -/
theorem ev_tx : ∀ (c : Nat) (t u : T3), xor (ev t c) (ev u c) = ev (tx t u) c
  | 0, _, _ => rfl
  | c + 1, t, u => by
    show xor (ev (rot t) c) (ev (rot u) c) = ev (rot (tx t u)) c
    rw [rot_tx]; exact ev_tx c (rot t) (rot u)

/-- the merged gate is constant exactly when the two gate functions agree up to a constant flip. -/
theorem tx_self (t : T3) : nc (tx t t) = false := by
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **Merging the last two gates of an XOR circuit.** -/
theorem xsF_merge (F : Nat → (Nat → Bool) → Bool) (r : Nat) (G : (Nat → Bool) → Bool)
    (hF : ∀ y, xor (F r y) (F (r + 1) y) = G y) (y : Nat → Bool) :
    xsF F (r + 2) y = xor (xsF F r y) (G y) := by
  show xor (xor (xsF F r y) (F r y)) (F (r + 1) y) = xor (xsF F r y) (G y)
  rw [xor_assoc', hF y]

/-- **Two MOD_3 gates on the same set merge**: for the gate family ev (t g) (cntS (S g) y n) with S r = S (r+1),
    the last two gates are one gate with function tx (t r) (t (r+1)). -/
theorem gates_merge (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (hS : S (r + 1) = S r) (y : Nat → Bool) :
    xsF (fun g y => ev (t g) (cntS (S g) y n)) (r + 2) y =
      xor (xsF (fun g y => ev (t g) (cntS (S g) y n)) r y) (ev (tx (t r) (t (r + 1))) (cntS (S r) y n)) := by
  exact xsF_merge (fun g y => ev (t g) (cntS (S g) y n)) r (fun y => ev (tx (t r) (t (r + 1))) (cntS (S r) y n))
    (fun y => by
      show xor (ev (t r) (cntS (S r) y n)) (ev (t (r + 1)) (cntS (S (r + 1)) y n)) = ev (tx (t r) (t (r + 1))) (cntS (S r) y n)
      rw [hS]; exact ev_tx _ _ _) y

end LibAccMergeSame

#print axioms LibAccMergeSame.rot_tx
#print axioms LibAccMergeSame.ev_tx
#print axioms LibAccMergeSame.tx_self
#print axioms LibAccMergeSame.xor_assoc'
#print axioms LibAccMergeSame.xsF_merge
#print axioms LibAccMergeSame.gates_merge
