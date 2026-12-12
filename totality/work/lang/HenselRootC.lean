/-
  lang/HenselRootC — Newton's method for a root whose derivative is not a unit (LGL P2d-0, T4, Tr23f-3c: roots of
  a separable polynomial lifted from a precision controlled by the discriminant; the root form of lang/HenselIter).
  In a commutative ring R, fix p, u, constants c, l, H, t and put m = c l. A state (a, e, s, d) satisfies Inv Q when
      p(a) = c (Q m) e + H s,       p'(a) u = c + m d + H t.
  The explicit Newton step (no division) a' = a − (Q m)(e u), with X = (dq_a (dq_a p))(a′) and Y = (dq_a p′)(a′),
      e' = − e d + Q (e e u u) X,    s' = s − Q m e t,    d' = d − Q (e u Y u),
  keeps the invariant at scale Q l (inv_stepR): p(a') = c ((Q l) m) e' + H s′ and p'(a') u = c + m d' + H t. The
  sequence seqR (Q_k = Q0 l^k) satisfies Inv Q_k for all k (hensel_root_c), with a_(k+1) − a_k = −(Q_k m)(e_k u)
  (seqR_diff): with c = ℓ^ρ and m = ℓ^(ρ+1), the root converges ℓ-adically once p(a_0) ≡ 0 modulo ℓ^(2ρ+1).
    nxt, stpR, InvR, step_val, step_der, inv_stepR, invR_congr, seqR, hensel_root_c, seqR_diff
  Lean 4 core plus lang/HenselPoly; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselPoly

namespace HenselRootC

open DetChain LibRing LibPoly HenselPoly

section
variable {R : Type} (K : CRing R)

/-- the Newton point a' = a − (Q m)(e u), m = c l. -/
def nxt (u c l Q a e : R) : R := sub K a (K.mul (K.mul Q (K.mul c l)) (K.mul e u))

/-- **the value after one step.** -/
theorem step_val (p : List R) (u c l H t Q a e s d : R)
    (hp : ev K p a = K.add (K.mul (K.mul c (K.mul Q (K.mul c l))) e) (K.mul H s))
    (hu : K.mul (ev K (derivP K p) a) u = K.add c (K.add (K.mul (K.mul c l) d) (K.mul H t))) :
    ev K p (nxt K u c l Q a e)
      = K.add (K.mul (K.mul c (K.mul (K.mul Q l) (K.mul c l)))
          (K.add (K.neg (K.mul e d)) (K.mul Q (K.mul (K.mul e (K.mul e (K.mul u u)))
            (ev K (dq K a (dq K a p)) (nxt K u c l Q a e))))))
        (K.mul H (sub K s (K.mul Q (K.mul (K.mul c l) (K.mul e t))))) := by
  rw [taylor1 K (nxt K u c l Q a e) a p, taylor1 K (nxt K u c l Q a e) a (dq K a p), dq_at K a p, hp]
  show K.add _ (K.mul (sub K (sub K a (K.mul (K.mul Q (K.mul c l)) (K.mul e u))) a)
    (K.add (ev K (derivP K p) a) (K.mul (sub K (sub K a (K.mul (K.mul Q (K.mul c l)) (K.mul e u))) a) _))) = _
  calc _ = K.add (K.add (K.mul (K.mul c (K.mul Q (K.mul c l))) e) (K.mul H s))
          (K.add (K.neg (K.mul (K.mul Q (K.mul (K.mul c l) e)) (K.mul (ev K (derivP K p) a) u)))
            (K.mul (K.mul (K.mul Q (K.mul (K.mul c l) (K.mul e u))) (K.mul Q (K.mul (K.mul c l) (K.mul e u))))
              (ev K (dq K a (dq K a p)) (nxt K u c l Q a e)))) := by lib_ring
    _ = _ := by rw [hu]; lib_ring

/-- **the derivative after one step.** -/
theorem step_der (p : List R) (u c l H t Q a e d : R)
    (hu : K.mul (ev K (derivP K p) a) u = K.add c (K.add (K.mul (K.mul c l) d) (K.mul H t))) :
    K.mul (ev K (derivP K p) (nxt K u c l Q a e)) u
      = K.add c (K.add (K.mul (K.mul c l) (sub K d (K.mul Q (K.mul e (K.mul u
          (K.mul (ev K (dq K a (derivP K p)) (nxt K u c l Q a e)) u)))))) (K.mul H t)) := by
  rw [taylor1 K (nxt K u c l Q a e) a (derivP K p)]
  show K.mul (K.add (ev K (derivP K p) a)
    (K.mul (sub K (sub K a (K.mul (K.mul Q (K.mul c l)) (K.mul e u))) a) _)) u = _
  calc _ = K.add (K.mul (ev K (derivP K p) a) u)
          (K.neg (K.mul (K.mul Q (K.mul (K.mul c l) (K.mul e u)))
            (K.mul (ev K (dq K a (derivP K p)) (nxt K u c l Q a e)) u))) := by lib_ring
    _ = _ := by rw [hu]; lib_ring

/-- one step on the state (a, e, s, d). -/
def stpR (p : List R) (u c l t Q : R) (st : R × R × R × R) : R × R × R × R :=
  (nxt K u c l Q st.1 st.2.1,
   K.add (K.neg (K.mul st.2.1 st.2.2.2)) (K.mul Q (K.mul (K.mul st.2.1 (K.mul st.2.1 (K.mul u u)))
     (ev K (dq K st.1 (dq K st.1 p)) (nxt K u c l Q st.1 st.2.1)))),
   sub K st.2.2.1 (K.mul Q (K.mul (K.mul c l) (K.mul st.2.1 t))),
   sub K st.2.2.2 (K.mul Q (K.mul st.2.1 (K.mul u
     (K.mul (ev K (dq K st.1 (derivP K p)) (nxt K u c l Q st.1 st.2.1)) u)))))

/-- the invariant at scale Q. -/
def InvR (p : List R) (u c l H t Q : R) (st : R × R × R × R) : Prop :=
  ev K p st.1 = K.add (K.mul (K.mul c (K.mul Q (K.mul c l))) st.2.1) (K.mul H st.2.2.1) ∧
  K.mul (ev K (derivP K p) st.1) u = K.add c (K.add (K.mul (K.mul c l) st.2.2.2) (K.mul H t))

theorem inv_stepR (p : List R) (u c l H t Q : R) (st : R × R × R × R) (h : InvR K p u c l H t Q st) :
    InvR K p u c l H t (K.mul Q l) (stpR K p u c l t Q st) :=
  ⟨step_val K p u c l H t Q st.1 st.2.1 st.2.2.1 st.2.2.2 h.1 h.2,
   step_der K p u c l H t Q st.1 st.2.1 st.2.2.2 h.2⟩

theorem invR_congr (p : List R) (u c l H t Q Q' : R) (st : R × R × R × R) (hQ : Q = Q')
    (h : InvR K p u c l H t Q st) : InvR K p u c l H t Q' st := hQ ▸ h

/-- **the sequence**: Q_k = Q0 l^k. -/
def seqR (p : List R) (u c l t Q0 : R) (st0 : R × R × R × R) : Nat → R × R × R × R
  | 0 => st0
  | k + 1 => stpR K p u c l t (K.mul Q0 (pw K l k)) (seqR p u c l t Q0 st0 k)

/-- **Newton's method with a non-unit derivative**: the invariant holds at scale Q0 l^k for every k. -/
theorem hensel_root_c (p : List R) (u c l H t Q0 : R) (st0 : R × R × R × R)
    (h0 : InvR K p u c l H t (K.mul Q0 (pw K l 0)) st0) :
    ∀ k, InvR K p u c l H t (K.mul Q0 (pw K l k)) (seqR K p u c l t Q0 st0 k)
  | 0 => h0
  | k + 1 => by
    have e : K.mul (K.mul Q0 (pw K l k)) l = K.mul Q0 (pw K l (k + 1)) := by
      show _ = K.mul Q0 (K.mul (pw K l k) l); lib_ring
    exact invR_congr K p u c l H t _ _ _ e
      (inv_stepR K p u c l H t _ _ (hensel_root_c p u c l H t Q0 st0 h0 k))

/-- consecutive points differ by −(Q_k m)(e_k u). -/
theorem seqR_diff (p : List R) (u c l t Q0 : R) (st0 : R × R × R × R) (k : Nat) :
    sub K (seqR K p u c l t Q0 st0 (k + 1)).1 (seqR K p u c l t Q0 st0 k).1
      = K.neg (K.mul (K.mul (K.mul Q0 (pw K l k)) (K.mul c l)) (K.mul (seqR K p u c l t Q0 st0 k).2.1 u)) := by
  show sub K (sub K (seqR K p u c l t Q0 st0 k).1 (K.mul (K.mul (K.mul Q0 (pw K l k)) (K.mul c l))
    (K.mul (seqR K p u c l t Q0 st0 k).2.1 u))) (seqR K p u c l t Q0 st0 k).1 = _
  lib_ring

end

end HenselRootC

#print axioms HenselRootC.nxt
#print axioms HenselRootC.step_val
#print axioms HenselRootC.step_der
#print axioms HenselRootC.stpR
#print axioms HenselRootC.InvR
#print axioms HenselRootC.inv_stepR
#print axioms HenselRootC.invR_congr
#print axioms HenselRootC.seqR
#print axioms HenselRootC.hensel_root_c
#print axioms HenselRootC.seqR_diff
