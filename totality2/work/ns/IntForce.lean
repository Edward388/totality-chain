/-
  ns/IntForce.lean — T37 cycle 1802 (goal G856d): the time-integrated forces of two schemes are Cauchy, over an
  ordered ring. With f_t one component of the force difference of a low mode and D_t the force-difference energy
  (ForceTime):
    comp_le     (a.x)² ≤ |a|²  (and .y, .z)
    tsum_le     f_t ≤ g_t for all t, h ≥ 0  ⇒  Σ_{t<n} h f_t ≤ Σ_{t<n} h g_t
    int_force   f_t² ≤ D_t, D_t ≤ αZ_t + βA_t, νZ_t + hν²A_t ≤ q  ⇒
                ν²·(Σ_{t<n} h f_t)² ≤ (n·h)·(n·(hαν + β)·q)
  Together with SchemeTele.tele (x_n − x_0 = Σh(N_t − νw x_{t+1}) exactly, for each scheme) and TruncCoef (the
  coefficients are Cauchy), every term of the integral equation is Cauchy with an explicit modulus in q: the
  limit coefficients satisfy x(T) = x(0) + ∫₀ᵀ (N − νwx) in the Bishop sense.
  Lean 4 core plus ns/ForceTime, ns/TeleCS.
-/
import ns.ForceTime
import ns.TeleCS

namespace IntForce
open DetChain NSChain DyadicSmallGlobal DyadicLarge LibRing FourierGalerkin ForceBound SchemeTele

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem comp_le (a : V3 R) : Le K O.toCone (K.mul a.x a.x) (dot3 K a a) :=
  ⟨K.add (K.mul a.y a.y) (K.mul a.z a.z), O.nn_add _ _ (O.nn_sq _) (O.nn_sq _),
    by show K.add (K.mul a.x a.x) (K.add (K.mul a.y a.y) (K.mul a.z a.z))
      = K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z); lib_ring⟩

theorem tsum_le (h : R) (hh : O.nn h) (f g : Nat → R) (hfg : ∀ t, Le K O.toCone (f t) (g t)) :
    ∀ n, Le K O.toCone (tsum K (fun t => K.mul h (f t)) n) (tsum K (fun t => K.mul h (g t)) n)
  | 0 => le_refl' K O.toCone _
  | n + 1 => le_add' K O.toCone _ _ _ _ (tsum_le h hh f g hfg n) (le_mul_nn K O.toCone h _ _ hh (hfg n))

theorem int_force (ν h α β q : R) (f D Z A : Nat → R) (hν : O.nn ν) (hh : O.nn h) (hα : O.nn α) (hβ : O.nn β)
    (hZ : ∀ t, O.nn (Z t)) (hA : ∀ t, O.nn (A t)) (hf : ∀ t, Le K O.toCone (K.mul (f t) (f t)) (D t))
    (hD : ∀ t, Le K O.toCone (D t) (K.add (K.mul α (Z t)) (K.mul β (A t))))
    (hQ : ∀ t, Le K O.toCone (K.add (K.mul ν (Z t)) (K.mul (K.mul h (K.mul ν ν)) (A t))) q) (n : Nat) :
    Le K O.toCone (K.mul (K.mul ν ν) (K.mul (tsum K (fun t => K.mul h (f t)) n) (tsum K (fun t => K.mul h (f t)) n)))
      (K.mul (K.mul (castN K n) h) (K.mul (castN K n) (K.mul (K.add (K.mul (K.mul h α) ν) β) q))) := by
  have nnh : O.nn (K.mul (castN K n) h) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone n) hh
  have cs := TeleCS.tsum_cs K O h f n
  have mono := tsum_le K O h hh _ _ hf n
  have ft := ForceTime.force_time K O ν h α β q Z A D hν hh hα hβ hZ hA hD hQ n
  have c1 := le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) cs
  have c2 := le_mul_nn K O.toCone (K.mul (K.mul ν ν) (K.mul (castN K n) h)) _ _ (O.nn_mul _ _ (O.nn_sq ν) nnh) mono
  have c3 := le_mul_nn K O.toCone (K.mul (castN K n) h) _ _ nnh ft
  refine le_trans' K O.toCone _ _ _ c1 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_trans' K O.toCone _ _ _ c2 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ c3)))
  · generalize tsum K (fun t => K.mul h (K.mul (f t) (f t))) n = S
    generalize castN K n = c
    lib_ring
  · generalize tsum K (fun t => K.mul h (D t)) n = S
    generalize castN K n = c
    lib_ring

end Gen
end IntForce

#print axioms IntForce.comp_le
#print axioms IntForce.tsum_le
#print axioms IntForce.int_force
