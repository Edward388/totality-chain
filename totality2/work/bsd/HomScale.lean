/-
  bsd/HomScale.lean — BSD goal T39F-E1c-4 (first piece): a homogeneous integer polynomial of degree d, evaluated in
  any commutative ring at a scaled point t·x, is t^d times its value at x. This lets the cover of the trivial torsor
  be checked at affine representatives (Z = 1) and carried to every projective representative.
    pow_add, pow_mul     t^(a+b) = t^a t^b, (t x)^e = t^e x^e
    sumL, sumN_eq        the exponent sum of stmt/bsdf/Sha (a left fold) as a right recursion
    mono_scale           monomials: m(t·x) = t^|m| m(x)
    fold_scale, eval_scale   evalG (homogeneous of degree d) at t·x is t^d evalG at x
  Lean 4 core plus stmt/bsdf/Sha and lib/RingTac. Proofs by hand.
-/
import stmt.bsdf.Sha
import lib.RingTac

namespace HomScale
open Open.BSDF LibRing DetChain

theorem pow_add {R : Type} (K : CRing R) (t : R) :
    ∀ (b a : Nat), powG K.mul K.one t (a + b) = K.mul (powG K.mul K.one t a) (powG K.mul K.one t b)
  | 0, a => by
    show powG K.mul K.one t a = K.mul (powG K.mul K.one t a) K.one
    generalize powG K.mul K.one t a = P
    lib_ring
  | b + 1, a => by
    show K.mul (powG K.mul K.one t (a + b)) t = K.mul (powG K.mul K.one t a) (K.mul (powG K.mul K.one t b) t)
    rw [pow_add K t b a]
    generalize powG K.mul K.one t a = P
    generalize powG K.mul K.one t b = P'
    lib_ring

theorem pow_mul {R : Type} (K : CRing R) (t x : R) :
    ∀ e : Nat, powG K.mul K.one (K.mul t x) e = K.mul (powG K.mul K.one t e) (powG K.mul K.one x e)
  | 0 => by
    show K.one = K.mul K.one K.one
    lib_ring
  | e + 1 => by
    show K.mul (powG K.mul K.one (K.mul t x) e) (K.mul t x)
      = K.mul (K.mul (powG K.mul K.one t e) t) (K.mul (powG K.mul K.one x e) x)
    rw [pow_mul K t x e]
    generalize powG K.mul K.one t e = P
    generalize powG K.mul K.one x e = P'
    lib_ring

/-- The sum of a list, by right recursion. -/
def sumL : List Nat → Nat
  | [] => 0
  | a :: l => a + sumL l

theorem foldl_add : ∀ (l : List Nat) (s : Nat), l.foldl (· + ·) s = s + sumL l
  | [], _ => rfl
  | a :: l, s => by
    show l.foldl (· + ·) (s + a) = s + (a + sumL l)
    rw [foldl_add l (s + a)]
    exact Nat.add_assoc s a (sumL l)

theorem sumN_eq (l : List Nat) : sumN l = sumL l := (foldl_add l 0).trans (Nat.zero_add _)

/-- **Monomials scale by the total degree.** -/
theorem mono_scale {R : Type} (K : CRing R) (t : R) :
    ∀ (es : List Nat) (xs : List R), es.length ≤ xs.length →
      monoG K.mul K.one es (xs.map (K.mul t)) = K.mul (powG K.mul K.one t (sumL es)) (monoG K.mul K.one es xs)
  | [], [], _ => by
    show K.one = K.mul K.one K.one
    lib_ring
  | [], _ :: _, _ => by
    show K.one = K.mul K.one K.one
    lib_ring
  | _ :: _, [], h => absurd h (Nat.not_succ_le_zero _)
  | e :: es, x :: xs, h => by
    show K.mul (powG K.mul K.one (K.mul t x) e) (monoG K.mul K.one es (xs.map (K.mul t)))
      = K.mul (powG K.mul K.one t (e + sumL es)) (K.mul (powG K.mul K.one x e) (monoG K.mul K.one es xs))
    rw [mono_scale K t es xs (Nat.le_of_succ_le_succ h), pow_mul K t x e, pow_add K t (sumL es) e]
    generalize powG K.mul K.one t e = P1
    generalize powG K.mul K.one x e = P2
    generalize powG K.mul K.one t (sumL es) = P3
    generalize monoG K.mul K.one es xs = P4
    lib_ring

theorem fold_scale {R : Type} (K : CRing R) (oI : Int → R) (t : R) (d : Nat) (xs : List R) :
    ∀ (p : IPoly) (s : R), (∀ m, m ∈ p → sumN m.2 = d ∧ m.2.length ≤ xs.length) →
      p.foldl (fun s m => K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 (xs.map (K.mul t)))))
          (K.mul (powG K.mul K.one t d) s)
        = K.mul (powG K.mul K.one t d) (p.foldl (fun s m => K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 xs))) s)
  | [], _, _ => rfl
  | m :: p, s, h => by
    have hm := h m (List.Mem.head _)
    show p.foldl (fun s m => K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 (xs.map (K.mul t)))))
          (K.add (K.mul (powG K.mul K.one t d) s) (K.mul (oI m.1) (monoG K.mul K.one m.2 (xs.map (K.mul t)))))
        = K.mul (powG K.mul K.one t d) (p.foldl (fun s m => K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 xs)))
          (K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 xs))))
    rw [mono_scale K t m.2 xs hm.2, ← sumN_eq, hm.1]
    have e : K.add (K.mul (powG K.mul K.one t d) s)
          (K.mul (oI m.1) (K.mul (powG K.mul K.one t d) (monoG K.mul K.one m.2 xs)))
        = K.mul (powG K.mul K.one t d) (K.add s (K.mul (oI m.1) (monoG K.mul K.one m.2 xs))) := by
      generalize powG K.mul K.one t d = T
      generalize oI m.1 = c
      generalize monoG K.mul K.one m.2 xs = M0
      lib_ring
    rw [e]
    exact fold_scale K oI t d xs p _ (fun m' h' => h m' (List.Mem.tail _ h'))

/-- **A homogeneous polynomial of degree d scales by t^d.** -/
theorem eval_scale {R : Type} (K : CRing R) (oI : Int → R) (t : R) (d : Nat) (xs : List R) (p : IPoly)
    (hH : Homog p d) (hl : ∀ m, m ∈ p → m.2.length ≤ xs.length) :
    evalG K.add K.mul K.zero K.one oI p (xs.map (K.mul t))
      = K.mul (powG K.mul K.one t d) (evalG K.add K.mul K.zero K.one oI p xs) := by
  have e0 : K.mul (powG K.mul K.one t d) K.zero = K.zero := by
    generalize powG K.mul K.one t d = T
    lib_ring
  have f := fold_scale K oI t d xs p K.zero (fun m h => ⟨hH m h, hl m h⟩)
  rw [e0] at f
  exact f

end HomScale

#print axioms HomScale.pow_add
#print axioms HomScale.pow_mul
#print axioms HomScale.sumL
#print axioms HomScale.foldl_add
#print axioms HomScale.sumN_eq
#print axioms HomScale.mono_scale
#print axioms HomScale.fold_scale
#print axioms HomScale.eval_scale
