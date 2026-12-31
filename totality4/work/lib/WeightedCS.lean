/-
  lib/WeightedCS.lean — T46 shared library, cycle 246: weighted Cauchy–Schwarz and log-convexity of moments.

  Positive cone (LibCS.Pos), list of triples l = [(w, x, y), …]:
    wA, wB, wC       Σ w x², Σ w y², Σ w x y
    wlagrange        wA·wB − wC² = Σ_{i<j} w_i w_j (x_i y_j − x_j y_i)²       (any commutative ring)
    weighted_cs      all w ≥ 0 ⇒ wC² ≤ wA·wB
    mom S k          Σ_i u_i^k
    log_convex       u_i ≥ 0 ⇒ S_{k+1}² ≤ S_k · S_{k+2}                       (Lyapunov)
    mom_cs           S_{a+b}² ≤ S_{2a} · S_{2b}                                (all u)
  (agent2 ns/L3Interp.l3_l2l4 ((Σu³)² ≤ Σu² Σu⁴) is the case k = 2 of log_convex.)
  Lean 4 core only, no axioms.
-/
import lib.SecondMoment
import lib.Euler

namespace LibWCS
open DetChain LibRing LibCS LibGron LibSum

variable {R : Type} (K : CRing R)

def wA : List (R × R × R) → R
  | [] => K.zero
  | t :: l => K.add (K.mul t.1 (K.mul t.2.1 t.2.1)) (wA l)
def wB : List (R × R × R) → R
  | [] => K.zero
  | t :: l => K.add (K.mul t.1 (K.mul t.2.2 t.2.2)) (wB l)
def wC : List (R × R × R) → R
  | [] => K.zero
  | t :: l => K.add (K.mul t.1 (K.mul t.2.1 t.2.2)) (wC l)

def wcross (w x y : R) : List (R × R × R) → R
  | [] => K.zero
  | q :: l => K.add (K.mul (K.mul w q.1) (K.mul (sub K (K.mul x q.2.2) (K.mul q.2.1 y)) (sub K (K.mul x q.2.2) (K.mul q.2.1 y))))
      (wcross w x y l)

def wlag : List (R × R × R) → R
  | [] => K.zero
  | t :: l => K.add (wcross K t.1 t.2.1 t.2.2 l) (wlag l)

theorem wcross_eq (w x y : R) : ∀ l : List (R × R × R),
    wcross K w x y l = K.mul w (sub K (K.add (K.mul (K.mul x x) (wB K l)) (K.mul (K.mul y y) (wA K l)))
      (K.mul (castZ K 2) (K.mul (K.mul x y) (wC K l))))
  | [] => by
    show K.zero = K.mul w (sub K (K.add (K.mul (K.mul x x) K.zero) (K.mul (K.mul y y) K.zero)) (K.mul (castZ K 2) (K.mul (K.mul x y) K.zero)))
    lib_ring
  | q :: l => by
    show K.add (K.mul (K.mul w q.1) (K.mul (sub K (K.mul x q.2.2) (K.mul q.2.1 y)) (sub K (K.mul x q.2.2) (K.mul q.2.1 y))))
        (wcross K w x y l)
      = K.mul w (sub K (K.add (K.mul (K.mul x x) (K.add (K.mul q.1 (K.mul q.2.2 q.2.2)) (wB K l)))
          (K.mul (K.mul y y) (K.add (K.mul q.1 (K.mul q.2.1 q.2.1)) (wA K l))))
          (K.mul (castZ K 2) (K.mul (K.mul x y) (K.add (K.mul q.1 (K.mul q.2.1 q.2.2)) (wC K l)))))
    rw [wcross_eq w x y l]; lib_ring

/-- **Weighted Lagrange identity.** -/
theorem wlagrange : ∀ l : List (R × R × R), sub K (K.mul (wA K l) (wB K l)) (K.mul (wC K l) (wC K l)) = wlag K l
  | [] => by show sub K (K.mul K.zero K.zero) (K.mul K.zero K.zero) = K.zero; lib_ring
  | t :: l => by
    show sub K (K.mul (K.add (K.mul t.1 (K.mul t.2.1 t.2.1)) (wA K l)) (K.add (K.mul t.1 (K.mul t.2.2 t.2.2)) (wB K l)))
        (K.mul (K.add (K.mul t.1 (K.mul t.2.1 t.2.2)) (wC K l)) (K.add (K.mul t.1 (K.mul t.2.1 t.2.2)) (wC K l)))
      = K.add (wcross K t.1 t.2.1 t.2.2 l) (wlag K l)
    rw [wcross_eq, ← wlagrange l]; lib_ring

variable (P : Pos K)

theorem nn_wcross (w x y : R) (hw : P.nn w) : ∀ l : List (R × R × R), (∀ q, q ∈ l → P.nn q.1) → P.nn (wcross K w x y l)
  | [], _ => P.nn_zero
  | q :: l, h => P.nn_add _ _ (P.nn_mul _ _ (P.nn_mul _ _ hw (h q (.head _))) (P.nn_sq _))
      (nn_wcross w x y hw l (fun q' hq => h q' (.tail _ hq)))

theorem nn_wlag : ∀ l : List (R × R × R), (∀ q, q ∈ l → P.nn q.1) → P.nn (wlag K l)
  | [], _ => P.nn_zero
  | t :: l, h => P.nn_add _ _ (nn_wcross K P t.1 t.2.1 t.2.2 (h t (.head _)) l (fun q hq => h q (.tail _ hq)))
      (nn_wlag l (fun q hq => h q (.tail _ hq)))

/-- **Weighted Cauchy–Schwarz.** -/
theorem weighted_cs (l : List (R × R × R)) (h : ∀ q, q ∈ l → P.nn q.1) :
    le K P (K.mul (wC K l) (wC K l)) (K.mul (wA K l) (wB K l)) := by
  show P.nn (sub K (K.mul (wA K l) (wB K l)) (K.mul (wC K l) (wC K l)))
  rw [wlagrange]; exact nn_wlag K P l h

/-! ## Moments -/

def mom {A : Type} (u : A → R) (k : Nat) (l : List A) : R := sum (toSemi K) (fun i => pw K (u i) k) l

theorem nn_pw (a : R) (ha : P.nn a) : ∀ k, P.nn (pw K a k)
  | 0 => by
    have := P.nn_sq K.one; rw [show K.mul K.one K.one = K.one by lib_ring] at this; exact this
  | k + 1 => P.nn_mul _ _ (nn_pw a ha k) ha

theorem nn_one : P.nn K.one := by
  have := P.nn_sq K.one; rw [show K.mul K.one K.one = K.one by lib_ring] at this; exact this

/-- Each element of a mapped list has positive first component (without List.exists_of_mem_map). -/
theorem nn_map {A : Type} (F : A → R × R × R) (hF : ∀ i, P.nn (F i).1) : ∀ l : List A, ∀ q, q ∈ l.map F → P.nn q.1
  | [], _, h => nomatch h
  | i :: l, q, h => by
    cases h with
    | head => exact hF i
    | tail _ h' => exact nn_map F hF l q h'

def trip {A : Type} (u : A → R) (k : Nat) (l : List A) : List (R × R × R) := l.map (fun i => (pw K (u i) k, K.one, u i))

theorem trip_A {A : Type} (u : A → R) (k : Nat) : ∀ l : List A, wA K (trip K u k l) = mom K u k l
  | [] => rfl
  | i :: l => by
    show K.add (K.mul (pw K (u i) k) (K.mul K.one K.one)) (wA K (trip K u k l)) = K.add (pw K (u i) k) (mom K u k l)
    rw [trip_A u k l]; lib_ring
theorem trip_B {A : Type} (u : A → R) (k : Nat) : ∀ l : List A, wB K (trip K u k l) = mom K u (k + 2) l
  | [] => rfl
  | i :: l => by
    show K.add (K.mul (pw K (u i) k) (K.mul (u i) (u i))) (wB K (trip K u k l)) = K.add (K.mul (K.mul (pw K (u i) k) (u i)) (u i)) (mom K u (k + 2) l)
    rw [trip_B u k l]; lib_ring
theorem trip_C {A : Type} (u : A → R) (k : Nat) : ∀ l : List A, wC K (trip K u k l) = mom K u (k + 1) l
  | [] => rfl
  | i :: l => by
    show K.add (K.mul (pw K (u i) k) (K.mul K.one (u i))) (wC K (trip K u k l)) = K.add (K.mul (pw K (u i) k) (u i)) (mom K u (k + 1) l)
    rw [trip_C u k l]; lib_ring

/-- **Log-convexity of moments.** u ≥ 0 ⇒ S_{k+1}² ≤ S_k S_{k+2}. -/
theorem log_convex {A : Type} (u : A → R) (hu : ∀ i, P.nn (u i)) (k : Nat) (l : List A) :
    le K P (K.mul (mom K u (k + 1) l) (mom K u (k + 1) l)) (K.mul (mom K u k l) (mom K u (k + 2) l)) := by
  have h := weighted_cs K P (trip K u k l) (nn_map K P _ (fun i => nn_pw K P (u i) (hu i) k) l)
  rw [trip_A, trip_B, trip_C] at h; exact h

/-- **S_{a+b}² ≤ S_{2a} S_{2b}** (all u). -/
theorem mom_cs {A : Type} (u : A → R) (a b : Nat) (l : List A) :
    le K P (K.mul (mom K u (a + b) l) (mom K u (a + b) l)) (K.mul (mom K u (2 * a) l) (mom K u (2 * b) l)) := by
  have h := weighted_cs K P (l.map (fun i => (K.one, pw K (u i) a, pw K (u i) b))) (nn_map K P _ (fun _ => nn_one K P) l)
  have eA : ∀ l : List A, wA K (l.map (fun i => (K.one, pw K (u i) a, pw K (u i) b))) = mom K u (2 * a) l := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih =>
      show K.add (K.mul K.one (K.mul (pw K (u i) a) (pw K (u i) a))) _ = K.add (pw K (u i) (2 * a)) (mom K u (2 * a) l)
      rw [ih, show 2 * a = a + a by lib_nat, LibEuler.pw_add_r]
      generalize mom K u (a + a) l = M; lib_ring
  have eB : ∀ l : List A, wB K (l.map (fun i => (K.one, pw K (u i) a, pw K (u i) b))) = mom K u (2 * b) l := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih =>
      show K.add (K.mul K.one (K.mul (pw K (u i) b) (pw K (u i) b))) _ = K.add (pw K (u i) (2 * b)) (mom K u (2 * b) l)
      rw [ih, show 2 * b = b + b by lib_nat, LibEuler.pw_add_r]
      generalize mom K u (b + b) l = M; lib_ring
  have eC : ∀ l : List A, wC K (l.map (fun i => (K.one, pw K (u i) a, pw K (u i) b))) = mom K u (a + b) l := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih =>
      show K.add (K.mul K.one (K.mul (pw K (u i) a) (pw K (u i) b))) _ = K.add (pw K (u i) (a + b)) (mom K u (a + b) l)
      rw [ih, LibEuler.pw_add_r]; lib_ring
  rw [eA, eB, eC] at h; exact h

end LibWCS

#print axioms LibWCS.wlagrange
#print axioms LibWCS.weighted_cs
#print axioms LibWCS.log_convex
#print axioms LibWCS.mom_cs

#print axioms LibWCS.wcross_eq
#print axioms LibWCS.nn_wcross
#print axioms LibWCS.nn_wlag
#print axioms LibWCS.nn_pw
#print axioms LibWCS.nn_one
#print axioms LibWCS.nn_map
#print axioms LibWCS.trip_A
#print axioms LibWCS.trip_B
#print axioms LibWCS.trip_C
