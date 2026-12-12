/-
  lang/KronZero — a polynomial with too many roots is zero (Kronecker's factorisation, step K3: a polynomial of
  degree ≤ d is determined by its values at d + 1 distinct nodes). Over a commutative ring without zero divisors,
  for low-first coefficient lists (LibPoly.ev):
    divQ r p          the quotient of p by x − r (synthetic division; the remainder is p(r))
    len_divQ          the quotient of a :: t has the length of t
    div_ev            p(x) = (x − r) q(x) + p(r)
    AllZ p            every coefficient of p is 0
    allz_of           q all zero and p(r) = 0 ⇒ p all zero
    sub_nz            x ≠ r ⇒ x − r ≠ 0
    DistL xs          the nodes are pairwise distinct
    zero_of_roots     length p ≤ n, n distinct roots ⇒ p all zero
  Lean 4 core plus lib/Poly; proofs by hand (lib_ring), no axioms.
-/
import lib.Poly
import lib.RingTac

namespace KronZero

open DetChain (CRing NoZD)
open LibPoly (ev)

variable {R : Type} (K : CRing R)

/-- the quotient of p by x − r. -/
def divQ (r : R) : List R → List R
  | [] => []
  | [_] => []
  | _ :: b :: t => ev K (b :: t) r :: divQ r (b :: t)

theorem len_divQ (r a : R) : ∀ t : List R, (divQ K r (a :: t)).length = t.length
  | [] => rfl
  | b :: t => congrArg Nat.succ (len_divQ r b t)

theorem div_ev (r x : R) : ∀ p : List R,
    ev K p x = K.add (K.mul (K.add x (K.neg r)) (ev K (divQ K r p) x)) (ev K p r)
  | [] => by
    show K.zero = K.add (K.mul (K.add x (K.neg r)) K.zero) K.zero
    lib_ring
  | [a] => by
    show K.add a (K.mul x K.zero) = K.add (K.mul (K.add x (K.neg r)) K.zero) (K.add a (K.mul r K.zero))
    lib_ring
  | a :: b :: t => by
    show K.add a (K.mul x (ev K (b :: t) x))
      = K.add (K.mul (K.add x (K.neg r)) (K.add (ev K (b :: t) r) (K.mul x (ev K (divQ K r (b :: t)) x))))
          (K.add a (K.mul r (ev K (b :: t) r)))
    rw [div_ev r x (b :: t)]
    lib_ring

/-- every coefficient is 0. -/
def AllZ : List R → Prop
  | [] => True
  | a :: t => a = K.zero ∧ AllZ t

theorem allz_of (r : R) : ∀ p : List R, AllZ K (divQ K r p) → ev K p r = K.zero → AllZ K p
  | [], _, _ => True.intro
  | [a], _, h0 => by
    refine And.intro ?_ True.intro
    have e : K.add a (K.mul r K.zero) = K.zero := h0
    calc a = K.add a (K.mul r K.zero) := by lib_ring
      _ = K.zero := e
  | a :: b :: t, hq, h0 => by
    have h1 : ev K (b :: t) r = K.zero := hq.1
    have h2 : AllZ K (b :: t) := allz_of r (b :: t) hq.2 h1
    refine And.intro ?_ h2
    have e : K.add a (K.mul r (ev K (b :: t) r)) = K.zero := h0
    rw [h1] at e
    calc a = K.add a (K.mul r K.zero) := by lib_ring
      _ = K.zero := e

theorem sub_nz (x r : R) (h : x = r → False) (hz : K.add x (K.neg r) = K.zero) : False :=
  h (calc x = K.add (K.add x (K.neg r)) r := by lib_ring
    _ = K.add K.zero r := by rw [hz]
    _ = r := by lib_ring)

/-- the nodes are pairwise distinct. -/
def DistL : List R → Prop
  | [] => True
  | x :: xs => (∀ y, List.Mem y xs → y = x → False) ∧ DistL xs

/-- **a polynomial of length ≤ n with n distinct roots is zero**. -/
theorem zero_of_roots (hK : NoZD K) : ∀ (n : Nat) (p xs : List R), p.length ≤ n → xs.length = n → DistL xs →
    (∀ x, List.Mem x xs → ev K p x = K.zero) → AllZ K p
  | 0, [], _, _, _, _, _ => True.intro
  | 0, _ :: _, _, hl, _, _, _ => nomatch hl
  | n + 1, p, [], _, hx, _, _ => nomatch hx
  | n + 1, p, x0 :: xs, hl, hx, hd, hr => by
    have h0 : ev K p x0 = K.zero := hr x0 (List.Mem.head xs)
    have hq : AllZ K (divQ K x0 p) := by
      cases p with
      | nil => exact True.intro
      | cons a t =>
        refine zero_of_roots hK n (divQ K x0 (a :: t)) xs ?_ (Nat.succ.inj hx) hd.2 ?_
        · rw [len_divQ]
          exact Nat.le_of_succ_le_succ hl
        · intro x hxm
          have e := div_ev K x0 x (a :: t)
          rw [hr x (List.Mem.tail x0 hxm), h0] at e
          have e2 : K.mul (K.add x (K.neg x0)) (ev K (divQ K x0 (a :: t)) x) = K.zero := by
            calc K.mul (K.add x (K.neg x0)) (ev K (divQ K x0 (a :: t)) x)
                = K.add (K.mul (K.add x (K.neg x0)) (ev K (divQ K x0 (a :: t)) x)) K.zero := by lib_ring
              _ = K.zero := e.symm
          match hK _ _ e2 with
          | Or.inl hz => exact False.elim (sub_nz K x x0 (hd.1 x hxm) hz)
          | Or.inr hz => exact hz
    exact allz_of K x0 p hq h0

end KronZero

#print axioms KronZero.len_divQ
#print axioms KronZero.div_ev
#print axioms KronZero.allz_of
#print axioms KronZero.sub_nz
#print axioms KronZero.zero_of_roots
