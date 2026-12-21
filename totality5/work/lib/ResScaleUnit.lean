/-
  lib/ResScaleUnit.lean — T46 shared library: closed form of the weights in lib/ResScaleX and the scaling law
  for a unit c (any commutative ring):
    tri n = 0 + 1 + … + (n − 1),  tri (n + m) = tri n + tri m + n m
    pF_rowW      Π row weights = c^(tri n + tri m)
    pF_powk      Π_(k<N) c^k = c^(tri N)
    res_scaleX_tri   c^(tri n + tri m) Res_n(f(cx), g(cx)) = c^(tri n + tri m) c^(n m) Res_n(f, g)
    res_scaleX_unit  c u = 1 ⇒ Res_n(f(cx), g(cx)) = c^(n m) Res_n(f, g)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResScaleX

namespace LibResScaleUnit
open DetChain LibRing LibDet LibPoly LibSylvRes LibVandEval LibResScaleX

variable {R : Type} (K : CRing R)

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

theorem tri_add (n : Nat) : ∀ m, tri (n + m) = tri n + tri m + n * m
  | 0 => by show tri n = tri n + 0 + n * 0; lib_nat
  | m + 1 => by
    show tri (n + m) + (n + m) = tri n + (tri m + m) + n * (m + 1)
    rw [tri_add n m]; lib_nat

theorem pw_add (c : R) (a : Nat) : ∀ b, pw K c (a + b) = K.mul (pw K c a) (pw K c b)
  | 0 => by show pw K c a = K.mul (pw K c a) K.one; lib_ring
  | b + 1 => by
    show K.mul (pw K c (a + b)) c = K.mul (pw K c a) (K.mul (pw K c b) c)
    rw [pw_add c a b]; lib_ring

theorem pw_mul_base (a b : R) : ∀ k, pw K (K.mul a b) k = K.mul (pw K a k) (pw K b k)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | k + 1 => by
    show K.mul (pw K (K.mul a b) k) (K.mul a b) = K.mul (K.mul (pw K a k) a) (K.mul (pw K b k) b)
    rw [pw_mul_base a b k]; lib_ring

theorem pF_ext' : ∀ (N : Nat) (w w' : Nat → R), (∀ k, k < N → w k = w' k) → pF K w N = pF K w' N
  | 0, _, _, _ => rfl
  | N + 1, w, w', h => by
    show K.mul (w 0) (pF K (fun i => w (i + 1)) N) = K.mul (w' 0) (pF K (fun i => w' (i + 1)) N)
    rw [h 0 (Nat.zero_lt_succ N), pF_ext' N _ _ (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))]

theorem pF_split : ∀ (n m : Nat) (w : Nat → R), pF K w (n + m) = K.mul (pF K w n) (pF K (fun k => w (n + k)) m)
  | 0, m, w => by
    rw [show 0 + m = m by lib_nat]
    show _ = K.mul K.one _
    rw [pF_ext' K m w (fun k => w (0 + k)) (fun k _ => by rw [show 0 + k = k by lib_nat])]; lib_ring
  | n + 1, m, w => by
    rw [show n + 1 + m = (n + m) + 1 by lib_nat]
    show K.mul (w 0) (pF K (fun i => w (i + 1)) (n + m)) = K.mul (K.mul (w 0) (pF K (fun i => w (i + 1)) n)) _
    rw [pF_split n m (fun i => w (i + 1)),
      pF_ext' K m (fun k => w (n + k + 1)) (fun k => w (n + 1 + k)) (fun k _ => by rw [show n + k + 1 = n + 1 + k by lib_nat])]
    lib_ring

theorem pF_powk (c : R) : ∀ (N a : Nat), pF K (fun k => pw K c (a + k)) N = pw K c (a * N + tri N)
  | 0, a => by show K.one = pw K c (a * 0 + 0); rw [show a * 0 + 0 = 0 by lib_nat]; rfl
  | N + 1, a => by
    show K.mul (pw K c (a + 0)) (pF K (fun i => pw K c (a + (i + 1))) N) = _
    rw [pF_ext' K N (fun i => pw K c (a + (i + 1))) (fun i => pw K c ((a + 1) + i))
      (fun i _ => by rw [show a + (i + 1) = a + 1 + i by lib_nat]), pF_powk c N (a + 1), ← pw_add,
      show a + 0 + ((a + 1) * N + tri N) = a * (N + 1) + tri (N + 1) by show _ = a * (N + 1) + (tri N + N); lib_nat]

theorem pF_pw (c : R) (N : Nat) : pF K (fun k => pw K c k) N = pw K c (tri N) := by
  rw [pF_ext' K N (fun k => pw K c k) (fun k => pw K c (0 + k)) (fun k _ => by rw [show 0 + k = k by lib_nat]),
    pF_powk, show 0 * N + tri N = tri N by lib_nat]

theorem blt_add_false : ∀ n k : Nat, Nat.blt (n + k) n = false
  | 0, _ => rfl
  | n + 1, k => by rw [show n + 1 + k = (n + k) + 1 by lib_nat]; exact blt_add_false n k

theorem pF_rowW (n m : Nat) (c : R) : pF K (rowW K n c) (n + m) = pw K c (tri n + tri m) := by
  rw [pF_split, pw_add,
    pF_ext' K n (rowW K n c) (fun k => pw K c k) (fun k hk => by
      show cond (Nat.blt k n) _ _ = _
      rw [LibResMulA.blt_of_lt hk]; rfl),
    pF_ext' K m (fun k => rowW K n c (n + k)) (fun k => pw K c k) (fun k _ => by
      show cond (Nat.blt (n + k) n) _ _ = _
      rw [blt_add_false, LibSylvRes.add_sub_left']; rfl),
    pF_pw, pF_pw]

/-- **c^(tri n + tri m) Res_n(f(cx), g(cx)) = c^(tri n + tri m) (c^(n m) Res_n(f, g)).** -/
theorem res_scaleX_tri (n m : Nat) (c : R) (f g : List R) :
    K.mul (pw K c (tri n + tri m)) (det K (n + m) (sylv K n (scaleX K c f) (scaleX K c g)))
      = K.mul (pw K c (tri n + tri m)) (K.mul (pw K c (n * m)) (det K (n + m) (sylv K n f g))) := by
  rw [← pF_rowW K n m c, res_scaleX_mul, pF_pw, tri_add, pw_add, pF_rowW]; lib_ring

theorem one_pw : ∀ k, pw K K.one k = K.one
  | 0 => rfl
  | k + 1 => by show K.mul (pw K K.one k) K.one = K.one; rw [one_pw k]; lib_ring

/-- **c u = 1 ⇒ Res_n(f(cx), g(cx)) = c^(n m) Res_n(f, g).** -/
theorem res_scaleX_unit (n m : Nat) (c u : R) (hu : K.mul c u = K.one) (f g : List R) :
    det K (n + m) (sylv K n (scaleX K c f) (scaleX K c g)) = K.mul (pw K c (n * m)) (det K (n + m) (sylv K n f g)) := by
  have h := congrArg (K.mul (pw K u (tri n + tri m))) (res_scaleX_tri K n m c f g)
  have h1 : K.mul (pw K u (tri n + tri m)) (pw K c (tri n + tri m)) = K.one := by
    rw [← pw_mul_base, show K.mul u c = K.one by rw [← hu]; lib_ring]
    exact one_pw K _
  calc _ = K.mul (K.mul (pw K u (tri n + tri m)) (pw K c (tri n + tri m)))
          (det K (n + m) (sylv K n (scaleX K c f) (scaleX K c g))) := by rw [h1]; lib_ring
    _ = K.mul (K.mul (pw K u (tri n + tri m)) (pw K c (tri n + tri m)))
          (K.mul (pw K c (n * m)) (det K (n + m) (sylv K n f g))) := by
        calc _ = K.mul (pw K u (tri n + tri m)) (K.mul (pw K c (tri n + tri m))
                  (det K (n + m) (sylv K n (scaleX K c f) (scaleX K c g)))) := by lib_ring
          _ = _ := h
          _ = _ := by lib_ring
    _ = _ := by rw [h1]; lib_ring

end LibResScaleUnit
#print axioms LibResScaleUnit.tri_add
#print axioms LibResScaleUnit.pw_add
#print axioms LibResScaleUnit.pw_mul_base
#print axioms LibResScaleUnit.pF_ext'
#print axioms LibResScaleUnit.pF_split
#print axioms LibResScaleUnit.pF_powk
#print axioms LibResScaleUnit.pF_pw
#print axioms LibResScaleUnit.blt_add_false
#print axioms LibResScaleUnit.pF_rowW
#print axioms LibResScaleUnit.res_scaleX_tri
#print axioms LibResScaleUnit.one_pw
#print axioms LibResScaleUnit.res_scaleX_unit
