/-
  lib/JTPFinite.lean — T46 shared library (G917): finite product of the Jacobi triple product, two-variable double-sum form (any commutative ring).

    prodF f m             Π_{i<m} f(i)   (appending form)
    P_eq_prodF            LibQBinom.P x m t = Π_{i<m}(1 + xⁱt)
    tri_sq                tri a + tri a + a = a·a
    half_prod             Π_{n<N}(1 + q^{2n+1}z) = Σ_{a≤N} q^{a²}[N; a]_{q²} zᵃ
    jtp_two               Π_{n<N}(1 + q^{2n+1}z)(1 + q^{2n+1}w) = Σ_a Σ_b q^{a²+b²}[N;a]_{q²}[N;b]_{q²} zᵃwᵇ
  (Setting zw = 1 and collecting via q-Vandermonde gives the MacMahon form Σ_k q^{k²}[2N; N+k]_{q²} zᵏ — next piece.) Toward the truncated Jacobi triple product in agent3 REQUESTS.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QBinom

namespace LibJTPFinite
open DetChain LibRing LibSum LibSemi LibQBinom

variable {R : Type} (K : CRing R)

def prodF (f : Nat → R) : Nat → R
  | 0 => K.one
  | m + 1 => K.mul (prodF f m) (f m)

theorem prodF_head (f : Nat → R) : ∀ m, prodF K f (m + 1) = K.mul (f 0) (prodF K (fun i => f (i + 1)) m)
  | 0 => by show K.mul K.one (f 0) = K.mul (f 0) K.one; lib_ring
  | m + 1 => by
    show K.mul (prodF K f (m + 1)) (f (m + 1)) = K.mul (f 0) (K.mul (prodF K (fun i => f (i + 1)) m) (f (m + 1)))
    rw [prodF_head f m]; lib_ring

theorem prodF_ext (f g : Nat → R) (h : ∀ i, f i = g i) : ∀ m, prodF K f m = prodF K g m
  | 0 => rfl
  | m + 1 => by show K.mul _ (f m) = K.mul _ (g m); rw [prodF_ext f g h m, h]

theorem prodF_mul (f g : Nat → R) : ∀ m, prodF K (fun i => K.mul (f i) (g i)) m = K.mul (prodF K f m) (prodF K g m)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | m + 1 => by
    show K.mul (prodF K (fun i => K.mul (f i) (g i)) m) (K.mul (f m) (g m)) = K.mul (K.mul (prodF K f m) (f m)) (K.mul (prodF K g m) (g m))
    rw [prodF_mul f g m]; lib_ring

/-- Rothe's P is the ordinary product. -/
theorem P_eq_prodF (x : R) : ∀ m t, P K x m t = prodF K (fun i => K.add K.one (K.mul (pw K x i) t)) m
  | 0, _ => rfl
  | m + 1, t => by
    show K.mul (K.add K.one t) (P K x m (K.mul x t)) = _
    rw [P_eq_prodF x m (K.mul x t), prodF_head]
    have e : ∀ i, K.add K.one (K.mul (pw K x i) (K.mul x t)) = K.add K.one (K.mul (pw K x (i + 1)) t) := by
      intro i; show _ = K.add K.one (K.mul (K.mul (pw K x i) x) t); lib_ring
    rw [prodF_ext K _ _ e m]
    show _ = K.mul (K.add K.one (K.mul K.one t)) _
    lib_ring

theorem tri_sq : ∀ a, tri a + tri a + a = a * a
  | 0 => rfl
  | a + 1 => by
    show tri a + a + (tri a + a) + (a + 1) = (a + 1) * (a + 1)
    have e : tri a + a + (tri a + a) + (a + 1) = (tri a + tri a + a) + (a + a + 1) := by lib_nat
    rw [e, tri_sq a]; lib_nat

/-- **Half product.** Π_{n<N}(1 + q^{2n+1}z) = Σ_{a≤N} q^{a²}[N; a]_{q²} zᵃ. -/
theorem half_prod (q z : R) (N : Nat) :
    prodF K (fun n => K.add K.one (K.mul (pw K q (n + n + 1)) z)) N
      = sum (toSemi K) (fun a => K.mul (K.mul (pw K q (a * a)) (gb K (K.mul q q) N a)) (pw K z a)) (rng (N + 1)) := by
  have e : ∀ n, K.add K.one (K.mul (pw K q (n + n + 1)) z) = K.add K.one (K.mul (pw K (K.mul q q) n) (K.mul q z)) := by
    intro n
    rw [pw_mul' K q q n]
    show K.add K.one (K.mul (K.mul (pw K q (n + n)) q) z) = _
    rw [pw_add' K q n n]; lib_ring
  rw [prodF_ext K _ _ e N, ← P_eq_prodF, rothe]
  refine sum_ext (toSemi K) _ _ (fun a => ?_) _
  rw [pw_mul' K q q (tri a), pw_mul' K q z a, ← tri_sq a, pw_add' K q (tri a + tri a) a, pw_add' K q (tri a) (tri a)]
  lib_ring

/-- **Two-variable finite product.** -/
theorem jtp_two (q z w : R) (N : Nat) :
    prodF K (fun n => K.mul (K.add K.one (K.mul (pw K q (n + n + 1)) z)) (K.add K.one (K.mul (pw K q (n + n + 1)) w))) N
      = sum (toSemi K) (fun a => sum (toSemi K) (fun b =>
          K.mul (K.mul (K.mul (pw K q (a * a)) (gb K (K.mul q q) N a)) (pw K z a))
            (K.mul (K.mul (pw K q (b * b)) (gb K (K.mul q q) N b)) (pw K w b))) (rng (N + 1))) (rng (N + 1)) := by
  rw [prodF_mul, half_prod, half_prod]
  exact sum_mul_sum (toSemi K) _ _ _ _

end LibJTPFinite

#print axioms LibJTPFinite.prodF_head
#print axioms LibJTPFinite.P_eq_prodF
#print axioms LibJTPFinite.tri_sq
#print axioms LibJTPFinite.half_prod
#print axioms LibJTPFinite.jtp_two

#print axioms LibJTPFinite.prodF_ext
#print axioms LibJTPFinite.prodF_mul
