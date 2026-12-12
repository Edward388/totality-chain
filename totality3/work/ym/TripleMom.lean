/-
  ym/TripleMom — T45, G44 route 8 (moments of the finite Jacobi product at z = ±1, pure algebra, no derivatives):
  multiplying a Laurent coefficient list c (offset N) by f(z) = (1 + a z)(1 + a/z) = a z⁻¹ + (1 + a²) + a z gives d (offset N+1),
  and with ε² = 1,
    M₀(d) = ε (1 + εa)² M₀(c),     M₂(d) = ε [ (1 + εa)² M₂(c) + 2εa M₀(c) ],
  where M₀ = Σ c_j εʲ, M₂ = Σ c_j εʲ (j − N)². Iterating: M₂/M₀ = Σ_n 2εa_n/(1 + εa_n)² (the Lambert sum S±).
  Lean 4 core only, no axioms.
-/
import ym.HeatPair

namespace TripleMom

open YMChain LinkIntegral SU2Char SU2Haar HeatPair

variable {R : Type} (K : DetChain.CRing R)

/-- multiply by a z⁻¹ + (1+a²) + a z (offset grows by one) -/
def mulF (a : R) (c : List R) : List R :=
  addL K (smulL K a c) (addL K (K.zero :: smulL K (K.add K.one (K.mul a a)) c) (K.zero :: K.zero :: smulL K a c))

def M0 (e : R) (c : List R) : R := dot K 0 c (fun j => pwR K e j)

def M2 (e : R) (N : Nat) (c : List R) : R :=
  dot K 0 c (fun j => K.mul (pwR K e j) (K.mul (K.add (cN K j) (K.neg (cN K N))) (K.add (cN K j) (K.neg (cN K N)))))

theorem dot_cons0 (f : Nat → R) (p : List R) : dot K 0 (K.zero :: p) f = dot K 0 p (fun j => f (j + 1)) := by
  rw [dot_shift, dot_off K f 1 p]
  exact dot_ext K _ _ (fun j => by rw [show 1 + j = j + 1 by lib_nat]) 0 p

theorem dot_cons00 (f : Nat → R) (p : List R) : dot K 0 (K.zero :: K.zero :: p) f = dot K 0 p (fun j => f (j + 2)) := by
  rw [dot_cons0, dot_cons0]

theorem M0_mulF (e a : R) (he : K.mul e e = K.one) (c : List R) :
    M0 K e (mulF K a c) = K.mul (K.mul e (K.mul (K.add K.one (K.mul e a)) (K.add K.one (K.mul e a)))) (M0 K e c) := by
  unfold M0 mulF
  rw [dot_addL, dot_addL, dot_cons0, dot_cons00, dot_smulL, dot_smulL, dot_smulL]
  rw [dot_ext K (fun j => pwR K e (j + 1)) (fun j => K.mul e (pwR K e j)) (fun j => by show K.mul (pwR K e j) e = _; lib_ring),
    dot_ext K (fun j => pwR K e (j + 2)) (fun j => K.mul (K.mul e e) (pwR K e j))
      (fun j => by show K.mul (K.mul (pwR K e j) e) e = _; lib_ring), dot_fsmul, dot_fsmul, he]
  generalize dot K 0 c (fun j => pwR K e j) = A
  rw [show K.mul (K.mul e (K.mul (K.add K.one (K.mul e a)) (K.add K.one (K.mul e a)))) A
      = K.add (K.mul e A) (K.add (K.mul (K.mul e e) (K.mul (K.add a a) A)) (K.mul (K.mul e e) (K.mul e (K.mul (K.mul a a) A))))
      by lib_ring, he]
  lib_ring

def sq (x : R) : R := K.mul x x

theorem pt (e a W D : R) (he : K.mul e e = K.one) :
    K.add (K.mul a (K.mul W (sq K (K.add D (K.neg K.one)))))
      (K.add (K.mul (K.add K.one (K.mul a a)) (K.mul (K.mul W e) (sq K D))) (K.mul a (K.mul (K.mul (K.mul W e) e) (sq K (K.add D K.one)))))
    = K.mul e (K.add (K.mul (sq K (K.add K.one (K.mul e a))) (K.mul W (sq K D))) (K.mul (K.add (K.mul e a) (K.mul e a)) W)) := by
  unfold sq
  rw [show K.mul a (K.mul (K.mul (K.mul W e) e) (K.mul (K.add D K.one) (K.add D K.one)))
      = K.mul (K.mul e e) (K.mul a (K.mul W (K.mul (K.add D K.one) (K.add D K.one)))) by lib_ring,
    show K.mul e (K.add (K.mul (K.mul (K.add K.one (K.mul e a)) (K.add K.one (K.mul e a))) (K.mul W (K.mul D D))) (K.mul (K.add (K.mul e a) (K.mul e a)) W))
      = K.add (K.mul e (K.mul W (K.mul D D))) (K.add (K.mul (K.mul e e) (K.mul (K.add a a) (K.mul W (K.mul D D))))
          (K.add (K.mul (K.mul e e) (K.mul e (K.mul (K.mul a a) (K.mul W (K.mul D D))))) (K.mul (K.mul e e) (K.mul (K.add a a) W)))) by lib_ring,
    he]
  lib_ring

theorem M2_mulF (e a : R) (he : K.mul e e = K.one) (N : Nat) (c : List R) :
    M2 K e (N + 1) (mulF K a c) = K.mul e (K.add (K.mul (sq K (K.add K.one (K.mul e a))) (M2 K e N c))
      (K.mul (K.add (K.mul e a) (K.mul e a)) (M0 K e c))) := by
  have cN1 : ∀ n, cN K (n + 1) = K.add (cN K n) K.one := fun n => by rw [cN_add, SU2CharExp.cN_one]
  have cN2 : ∀ n, cN K (n + 2) = K.add (cN K n) (K.add K.one K.one) := fun n => by
    rw [cN_add, show (2 : Nat) = 1 + 1 from rfl, cN_add, SU2CharExp.cN_one]
  have hR : K.mul e (K.add (K.mul (sq K (K.add K.one (K.mul e a))) (M2 K e N c)) (K.mul (K.add (K.mul e a) (K.mul e a)) (M0 K e c)))
      = dot K 0 c (fun j => K.mul e (K.add (K.mul (sq K (K.add K.one (K.mul e a))) (K.mul (pwR K e j)
          (sq K (K.add (cN K j) (K.neg (cN K N)))))) (K.mul (K.add (K.mul e a) (K.mul e a)) (pwR K e j)))) := by
    rw [dot_fsmul, dot_fadd, dot_fsmul, dot_fsmul]; rfl
  rw [hR]
  unfold M2 mulF
  rw [dot_addL, dot_addL, dot_cons0, dot_cons00, dot_smulL, dot_smulL, dot_smulL, ← dot_fsmul, ← dot_fsmul, ← dot_fsmul,
    ← dot_fadd, ← dot_fadd]
  apply dot_ext
  intro j
  have p := pt K e a (pwR K e j) (K.add (cN K j) (K.neg (cN K N))) he
  unfold sq at p ⊢
  rw [← p, cN1 j, cN1 N, cN2 j]
  show K.add (K.mul a (K.mul (pwR K e j) _)) (K.add (K.mul (K.add K.one (K.mul a a)) (K.mul (K.mul (pwR K e j) e) _))
    (K.mul a (K.mul (K.mul (K.mul (pwR K e j) e) e) _))) = _
  generalize pwR K e j = W; generalize cN K j = x; generalize cN K N = y
  lib_ring

section Iter
variable (O : ORing K) (F : OField.OF K O)

/-- ∏_{n<N} (1 + a_n z)(1 + a_n/z) as a coefficient list with offset N -/
def prodC (a : Nat → R) : Nat → List R
  | 0 => [K.one]
  | N + 1 => mulF K (a N) (prodC a N)

def Pp (e : R) (a : Nat → R) : Nat → R
  | 0 => K.one
  | N + 1 => K.mul (Pp e a N) (sq K (K.add K.one (K.mul e (a N))))

def Lp (e : R) (a : Nat → R) : Nat → R
  | 0 => K.zero
  | N + 1 => K.add (Lp e a N) (K.mul (K.add (K.mul e (a N)) (K.mul e (a N))) (F.inv (sq K (K.add K.one (K.mul e (a N))))))

/-- **moments of the finite Jacobi product at z = ε**: M₀ = εᴺ ∏(1+εa)², M₂ = M₀ · Σ 2εa/(1+εa)² -/
theorem moments (e : R) (he : K.mul e e = K.one) (a : Nat → R) (hne : ∀ n, sq K (K.add K.one (K.mul e (a n))) ≠ K.zero) :
    ∀ N, M0 K e (prodC K a N) = K.mul (pwR K e N) (Pp K e a N) ∧
      M2 K e N (prodC K a N) = K.mul (K.mul (pwR K e N) (Pp K e a N)) (Lp K O F e a N)
  | 0 => by
    constructor
    · show K.add (K.mul K.one K.one) K.zero = K.mul K.one K.one; lib_ring
    · show K.add (K.mul K.one (K.mul K.one (K.mul (K.add (cN K 0) (K.neg (cN K 0))) (K.add (cN K 0) (K.neg (cN K 0)))))) K.zero
        = K.mul (K.mul K.one K.one) K.zero
      show K.add (K.mul K.one (K.mul K.one (K.mul (K.add K.zero (K.neg K.zero)) (K.add K.zero (K.neg K.zero))))) K.zero
        = K.mul (K.mul K.one K.one) K.zero
      lib_ring
  | N + 1 => by
    obtain ⟨h0, h2⟩ := moments e he a hne N
    have i := F.mul_inv _ (hne N)
    constructor
    · show M0 K e (mulF K (a N) (prodC K a N)) = _
      rw [M0_mulF K e (a N) he, h0]
      show _ = K.mul (K.mul (pwR K e N) e) (K.mul (Pp K e a N) (sq K (K.add K.one (K.mul e (a N)))))
      unfold sq; lib_ring
    · show M2 K e (N + 1) (mulF K (a N) (prodC K a N)) = _
      rw [M2_mulF K e (a N) he, h0, h2]
      show _ = K.mul (K.mul (K.mul (pwR K e N) e) (K.mul (Pp K e a N) (sq K (K.add K.one (K.mul e (a N))))))
        (K.add (Lp K O F e a N) (K.mul (K.add (K.mul e (a N)) (K.mul e (a N))) (F.inv (sq K (K.add K.one (K.mul e (a N)))))))
      generalize F.inv (sq K (K.add K.one (K.mul e (a N)))) = v at i ⊢
      generalize sq K (K.add K.one (K.mul e (a N))) = u at i ⊢
      generalize Lp K O F e a N = L; generalize Pp K e a N = P; generalize pwR K e N = E
      generalize K.add (K.mul e (a N)) (K.mul e (a N)) = w
      rw [show K.mul (K.mul (K.mul E e) (K.mul P u)) (K.add L (K.mul w v))
          = K.add (K.mul e (K.mul u (K.mul (K.mul E P) L))) (K.mul (K.mul u v) (K.mul e (K.mul w (K.mul E P)))) by lib_ring, i]
      lib_ring
end Iter

end TripleMom

#print axioms TripleMom.M0_mulF
#print axioms TripleMom.M2_mulF
#print axioms TripleMom.pt
#print axioms TripleMom.moments
