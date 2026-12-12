/-
  lib/RootOfRep.lean — T46 shared library (G2339, for agent1 T48–T51): the converse of lib/RedList.split_gen.
  If n = x² + xy + Ky² with xv − yu = 1 (a primitive representation completed to SL₂(ℤ)), then
      t = xu + yu + K yv   satisfies   t² + t + K = n · (u² + uv + Kv²),
  so n ∣ t² + t + K.  (The transformed form f(xX + uY, yX + vY) = nX² + (2t + 1)XY + f(u, v)Y² has the same
  discriminant; equivalently the Cauchy–Schwarz identity of lib/NormCS with ad − bc = 1.)
    root_of_rep    the identity
    dvd_of_rep     n ∣ t² + t + K
  Lean 4 core only, proofs by lib_lc / lib_int, no axioms.
-/
import lib.NormCS

namespace LibRootOfRep
open LibInt LibGcd LibNormCS

theorem key (K x y u v : Int) :
    N K x y * N K u v - ((x * u + y * u + K * (y * v)) * (x * u + y * u + K * (y * v)) + (x * u + y * u + K * (y * v)) + K)
      = (x * v - y * u - 1) * (x * u + y * u + K * (y * v) + K * (x * v) - K * (y * u) + K) := by
  unfold N; lib_int

/-- **A primitive representation gives a root**: t² + t + K = n · f(u, v). -/
theorem root_of_rep (K x y u v : Int) (h : x * v - y * u = 1) :
    (x * u + y * u + K * (y * v)) * (x * u + y * u + K * (y * v)) + (x * u + y * u + K * (y * v)) + K
      = N K x y * N K u v := by
  have e := key K x y u v
  rw [h] at e
  have e2 : N K x y * N K u v - ((x * u + y * u + K * (y * v)) * (x * u + y * u + K * (y * v)) + (x * u + y * u + K * (y * v)) + K) = 0 := by
    rw [e]; lib_int
  have e3 : N K x y * N K u v = (N K x y * N K u v - ((x * u + y * u + K * (y * v)) * (x * u + y * u + K * (y * v)) + (x * u + y * u + K * (y * v)) + K))
      + ((x * u + y * u + K * (y * v)) * (x * u + y * u + K * (y * v)) + (x * u + y * u + K * (y * v)) + K) := by lib_int
  rw [e3, e2]; lib_int

/-- **n ∣ t² + t + K** for t = xu + yu + Kyv. -/
theorem dvd_of_rep (K x y u v : Int) (h : x * v - y * u = 1) :
    IDv (N K x y) ((x * u + y * u + K * (y * v)) * (x * u + y * u + K * (y * v)) + (x * u + y * u + K * (y * v)) + K) :=
  ⟨N K u v, root_of_rep K x y u v h⟩

end LibRootOfRep

#print axioms LibRootOfRep.key
#print axioms LibRootOfRep.root_of_rep
#print axioms LibRootOfRep.dvd_of_rep
