/-
  lang/StdEtaleLift — LGL Shimura step, piece E1 (standard étale algebras are formally étale). For an étale
  certificate a f + b f' = 1 (lang/StdEtale.Cert):
    existence of lifts: a root a_0 of f modulo m (f(a_0) = m c_0) lifts along the Newton sequence of
      lang/HenselPoly with u = b(a_0) to roots modulo every m^(k+1), consecutive terms agreeing modulo m^(k+1)
      (etale_lift; the certificate gives f'(a_0) b(a_0) = 1 − m a(a_0) c_0, unit_mod);
    uniqueness of lifts: two roots x, y of f with x ≡ y mod m are congruent modulo every m^(k+1) (lift_unique):
      Taylor twice gives 0 = (x − y)(f'(y) + (x − y) r), and b(y) f'(y) = 1 turns this into x − y = −(x − y)² r b(y).
  The two derivatives of the chain (StdEtale.derP, HenselPoly.derivP) agree (derivP_eq).
    derivP_eq, unit_mod, etale_lift, root_eq, lift_unique
  Lean 4 core plus lang/StdEtale, lang/HenselPoly; proofs by hand (lib_ring), no axioms.
-/
import lang.StdEtale
import lang.HenselPoly

namespace StdEtaleLift

open DetChain LibRing LibPoly StdEtale HenselPoly

section
variable {R : Type} (K : CRing R)

/-- **the two formal derivatives of the chain agree.** -/
theorem derivP_eq : ∀ p : List R, derivP K p = derP K p
  | [] => rfl
  | _ :: p => by
    show addP K p (K.zero :: derivP K p) = addP K p (K.zero :: derP K p)
    rw [derivP_eq p]

/-- **a root modulo m has f'(a_0) b(a_0) ∈ 1 + m R.** -/
theorem unit_mod (f a b : List R) (h : Cert K f a b) (m a0 c0 : R) (h0 : ev K f a0 = K.mul m c0) :
    K.mul (ev K (derivP K f) a0) (ev K b a0) = K.add K.one (K.mul m (K.neg (K.mul (ev K a a0) c0))) := by
  have e := ev_coefEq K a0 _ _ h
  rw [ev_addP K a0 (mulP K a f) (mulP K b (derP K f)), ev_mulP K a0 a f, ev_mulP K a0 b (derP K f), h0,
    ev_one K a0] at e
  rw [derivP_eq, ← e]
  lib_ring

/-- **existence of lifts: the Newton sequence gives roots modulo every m^(k+1), compatible modulo m^(k+1).** -/
theorem etale_lift (f a b : List R) (h : Cert K f a b) (m a0 c0 : R) (h0 : ev K f a0 = K.mul m c0) (k : Nat) :
    (Exists fun c : R => ev K f (henselSeq K f (ev K b a0) a0 k) = K.mul (pw K m (k + 1)) c) ∧
    (Exists fun e : R => sub K (henselSeq K f (ev K b a0) a0 (k + 1)) (henselSeq K f (ev K b a0) a0 k)
      = K.mul (pw K m (k + 1)) e) :=
  match hensel K f m (ev K b a0) a0 c0 (K.neg (K.mul (ev K a a0) c0)) h0 (unit_mod K f a b h m a0 c0 h0) k with
  | ⟨h1, _, h3⟩ => ⟨h1, h3⟩

/-- **two roots satisfy x − y = −(x − y)² r b(y) for some r.** -/
theorem root_eq (f a b : List R) (h : Cert K f a b) (x y : R) (hx : ev K f x = K.zero) (hy : ev K f y = K.zero) :
    Exists fun r : R => sub K x y = K.neg (K.mul (K.mul (sub K x y) (sub K x y)) (K.mul r (ev K b y))) := by
  have t1 := taylor1 K x y f
  rw [hx, hy] at t1
  have e1 : K.mul (sub K x y) (ev K (dq K y f) x) = K.zero := by
    rw [show K.mul (sub K x y) (ev K (dq K y f) x) = K.add K.zero (K.mul (sub K x y) (ev K (dq K y f) x)) from by
      lib_ring]
    exact t1.symm
  have e2 := taylor1 K x y (dq K y f)
  rw [dq_at K y f] at e2
  have e3 : K.mul (ev K b y) (ev K (derivP K f) y) = K.one := by
    rw [derivP_eq]
    exact deriv_unit K f a b h y hy
  refine ⟨ev K (dq K y (dq K y f)) x, ?_⟩
  calc sub K x y
      = K.add (K.mul (sub K x y) (K.mul (ev K b y) (ev K (derivP K f) y)))
          (K.neg (K.mul (ev K b y) (K.mul (sub K x y) (ev K (dq K y f) x)))) := by
        rw [e3, e1]
        lib_ring
    _ = K.neg (K.mul (K.mul (sub K x y) (sub K x y)) (K.mul (ev K (dq K y (dq K y f)) x) (ev K b y))) := by
        rw [e2]
        lib_ring

/-- **uniqueness of lifts: roots congruent modulo m are congruent modulo every m^(k+1).** -/
theorem lift_unique (f a b : List R) (h : Cert K f a b) (m x y e : R) (hx : ev K f x = K.zero)
    (hy : ev K f y = K.zero) (he : sub K x y = K.mul m e) :
    ∀ k : Nat, Exists fun e' : R => sub K x y = K.mul (pw K m (k + 1)) e'
  | 0 => ⟨e, by
      rw [he]
      show K.mul m e = K.mul (K.mul K.one m) e
      lib_ring⟩
  | k + 1 =>
    match lift_unique f a b h m x y e hx hy he k, root_eq K f a b h x y hx hy with
    | ⟨e', he'⟩, ⟨r, hr⟩ => ⟨K.neg (K.mul (K.mul e e') (K.mul r (ev K b y))), by
        show sub K x y = K.mul (K.mul (pw K m (k + 1)) m) (K.neg (K.mul (K.mul e e') (K.mul r (ev K b y))))
        rw [hr]
        have e4 : K.mul (sub K x y) (sub K x y) = K.mul (K.mul m e) (K.mul (pw K m (k + 1)) e') := by
          rw [← he, ← he']
        rw [e4]
        lib_ring⟩

end

end StdEtaleLift

#print axioms StdEtaleLift.derivP_eq
#print axioms StdEtaleLift.unit_mod
#print axioms StdEtaleLift.etale_lift
#print axioms StdEtaleLift.root_eq
#print axioms StdEtaleLift.lift_unique
