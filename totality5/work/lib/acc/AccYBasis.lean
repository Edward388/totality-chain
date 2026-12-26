/-
  lib/acc/AccYBasis.lean — T46 shared library, P vs NP cell 5' (round 223, route (ii) of work/PNP_MAG.md: the
  prime-power slice of Sig3Lang ∉ InAccD by Razborov–Smolensky): multilinear polynomials in the ±1 variables
  y_i = (−1)^{x_i}, with the first variable split off (YP (k+1) = YP k × YP k meaning p.1 + y_0 · p.2), evaluated on
  bit lists (evL). Every function g on {0,1}^k is such a polynomial modulo 3 (interp_ev): since 2·2 ≡ 1 (mod 3),
  g ≡ 2(g_0 + g_1) + y_0 · 2(g_0 − g_1) on the first variable. This is the basis of Smolensky's argument for parity
  over F_3, where parity is the product of all y_i.
    YP, evL, addP, smul, subP, ev_add, ev_smul, ev_sub, Cong, interp, interp_ev
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMultiDeg

namespace LibAccYBasis
open LibAccModOrQ

/-- the ±1 value of a bit. -/
def yv : Bool → Int
  | false => 1
  | true => -1

def YP : Nat → Type
  | 0 => Int
  | k + 1 => YP k × YP k

def evL : (k : Nat) → YP k → List Bool → Int
  | 0, c, _ => c
  | k + 1, p, [] => evL k p.1 [] + evL k p.2 []
  | k + 1, p, b :: x => evL k p.1 x + yv b * evL k p.2 x

def addP : (k : Nat) → YP k → YP k → YP k
  | 0, a, b => Int.add a b
  | k + 1, a, b => (addP k a.1 b.1, addP k a.2 b.2)

def subP : (k : Nat) → YP k → YP k → YP k
  | 0, a, b => Int.sub a b
  | k + 1, a, b => (subP k a.1 b.1, subP k a.2 b.2)

def smul (c : Int) : (k : Nat) → YP k → YP k
  | 0, a => Int.mul c a
  | k + 1, a => (smul c k a.1, smul c k a.2)

theorem ev_add : ∀ (k : Nat) (a b : YP k) (x : List Bool), evL k (addP k a b) x = evL k a x + evL k b x
  | 0, _, _, _ => rfl
  | k + 1, a, b, [] => by
    show evL k (addP k a.1 b.1) [] + evL k (addP k a.2 b.2) [] =
      (evL k a.1 [] + evL k a.2 []) + (evL k b.1 [] + evL k b.2 [])
    rw [ev_add k a.1 b.1, ev_add k a.2 b.2]
    generalize evL k a.1 [] = p; generalize evL k a.2 [] = r; generalize evL k b.1 [] = s; generalize evL k b.2 [] = u
    lib_int
  | k + 1, a, b, c :: x => by
    show evL k (addP k a.1 b.1) x + yv c * evL k (addP k a.2 b.2) x =
      (evL k a.1 x + yv c * evL k a.2 x) + (evL k b.1 x + yv c * evL k b.2 x)
    rw [ev_add k a.1 b.1, ev_add k a.2 b.2]
    generalize evL k a.1 x = p; generalize evL k a.2 x = r; generalize evL k b.1 x = s; generalize evL k b.2 x = u
    generalize yv c = v
    lib_int

theorem ev_sub : ∀ (k : Nat) (a b : YP k) (x : List Bool), evL k (subP k a b) x = evL k a x - evL k b x
  | 0, _, _, _ => rfl
  | k + 1, a, b, [] => by
    show evL k (subP k a.1 b.1) [] + evL k (subP k a.2 b.2) [] =
      (evL k a.1 [] + evL k a.2 []) - (evL k b.1 [] + evL k b.2 [])
    rw [ev_sub k a.1 b.1, ev_sub k a.2 b.2]
    generalize evL k a.1 [] = p; generalize evL k a.2 [] = r; generalize evL k b.1 [] = s; generalize evL k b.2 [] = u
    lib_int
  | k + 1, a, b, c :: x => by
    show evL k (subP k a.1 b.1) x + yv c * evL k (subP k a.2 b.2) x =
      (evL k a.1 x + yv c * evL k a.2 x) - (evL k b.1 x + yv c * evL k b.2 x)
    rw [ev_sub k a.1 b.1, ev_sub k a.2 b.2]
    generalize evL k a.1 x = p; generalize evL k a.2 x = r; generalize evL k b.1 x = s; generalize evL k b.2 x = u
    generalize yv c = v
    lib_int

theorem ev_smul (c : Int) : ∀ (k : Nat) (a : YP k) (x : List Bool), evL k (smul c k a) x = c * evL k a x
  | 0, _, _ => rfl
  | k + 1, a, [] => by
    show evL k (smul c k a.1) [] + evL k (smul c k a.2) [] = c * (evL k a.1 [] + evL k a.2 [])
    rw [ev_smul c k a.1, ev_smul c k a.2]
    generalize evL k a.1 [] = p; generalize evL k a.2 [] = r
    lib_int
  | k + 1, a, b :: x => by
    show evL k (smul c k a.1) x + yv b * evL k (smul c k a.2) x = c * (evL k a.1 x + yv b * evL k a.2 x)
    rw [ev_smul c k a.1, ev_smul c k a.2]
    generalize evL k a.1 x = p; generalize evL k a.2 x = r; generalize yv b = v
    lib_int

/-- congruence modulo 3. -/
def Cong (a b : Int) : Prop := Dv 3 (a - b)

/-- interpolation modulo 3 in the ±1 basis. -/
def interp : (k : Nat) → (List Bool → Int) → YP k
  | 0, g => g []
  | k + 1, g =>
    (smul 2 k (addP k (interp k (fun x => g (false :: x))) (interp k (fun x => g (true :: x)))),
     smul 2 k (subP k (interp k (fun x => g (false :: x))) (interp k (fun x => g (true :: x)))))

/-- **Every function on the cube is a ±1-multilinear polynomial modulo 3.** -/
theorem interp_ev : ∀ (k : Nat) (g : List Bool → Int) (x : List Bool), x.length = k → Cong (evL k (interp k g) x) (g x)
  | 0, g, [], _ => ⟨0, by show g [] - g [] = 3 * 0; lib_int⟩
  | 0, _, _ :: _, h => Nat.noConfusion h
  | k + 1, _, [], h => Nat.noConfusion h
  | k + 1, g, b :: x, h => by
    have hx : x.length = k := Nat.succ.inj h
    obtain ⟨t0, h0⟩ := interp_ev k (fun x => g (false :: x)) x hx
    obtain ⟨t1, h1⟩ := interp_ev k (fun x => g (true :: x)) x hx
    show Dv 3 (evL k (smul 2 k (addP k (interp k (fun x => g (false :: x))) (interp k (fun x => g (true :: x))))) x +
      yv b * evL k (smul 2 k (subP k (interp k (fun x => g (false :: x))) (interp k (fun x => g (true :: x))))) x
      - g (b :: x))
    rw [ev_smul, ev_smul, ev_add, ev_sub]
    generalize evL k (interp k (fun x => g (false :: x))) x = A0 at h0 ⊢
    generalize evL k (interp k (fun x => g (true :: x))) x = A1 at h1 ⊢
    have e0 : g (false :: x) = A0 - 3 * t0 := by rw [← h0]; generalize g (false :: x) = u; lib_int
    have e1 : g (true :: x) = A1 - 3 * t1 := by rw [← h1]; generalize g (true :: x) = u; lib_int
    match b with
    | false =>
      refine ⟨A0 + t0, ?_⟩
      show 2 * (A0 + A1) + 1 * (2 * (A0 - A1)) - g (false :: x) = 3 * (A0 + t0)
      rw [e0]; lib_int
    | true =>
      refine ⟨A1 + t1, ?_⟩
      show 2 * (A0 + A1) + -1 * (2 * (A0 - A1)) - g (true :: x) = 3 * (A1 + t1)
      rw [e1]; lib_int

end LibAccYBasis

#print axioms LibAccYBasis.ev_add
#print axioms LibAccYBasis.ev_sub
#print axioms LibAccYBasis.ev_smul
#print axioms LibAccYBasis.interp_ev
