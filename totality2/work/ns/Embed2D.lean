/-
  ns/Embed2D.lean — T37 goal s6g route (2), structured class: for planar fields embedded in the 3D Fourier–Galerkin
  frame (wave vectors k_p = (k2_p, 0), velocities u_p = ψ_p k_p^⊥), the 3D enstrophy rate of the nonlinearity
      B(k, u, u, w),  w_r = |k_r|² u_r,
  vanishes for every truncation, over every commutative ring in which 6x = 0 forces x = 0.
  So the vortex-stretching term is absent on this class, as in 2D.

    emb, perp, sc   the embedding (x, y) ↦ (x, y, 0), the rotated velocity ψ(−y, x, 0), scaling
    perp_div        u_p · k_p = 0
    dotA, dotB      u_p · k_q = ψ_p J(k_p, k_q),  u_q · w_r = |k_r|² ψ_q ψ_r (k_q · k_r)
    core_hex        one triad, six orders: the weights cancel, (P − Q)R + (Q − R)P + (R − P)Q = 0
    hex_zero        the same for the integrand with a symmetric triad indicator
    enst_embed      the statement B = 0

  Lean 4 core plus ns/Galerkin2D (S3, triple_cycle), ns/FourierGalerkin (B, lsum_swap), lib/RingTac. Proofs by hand.
-/
import ns.Galerkin2D
import lib.RingTac

namespace Embed2D
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Galerkin2D

section Ring
variable {R : Type} (K : CRing R) {I : Type}

def emb (v : V2 R) : V3 R := ⟨v.x, v.y, K.zero⟩
def perp (ψ : R) (v : V2 R) : V3 R := ⟨K.neg (K.mul ψ v.y), K.mul ψ v.x, K.zero⟩
def sc (c : R) (v : V3 R) : V3 R := ⟨K.mul c v.x, K.mul c v.y, K.mul c v.z⟩
def dot2 (a b : V2 R) : R := K.add (K.mul a.x b.x) (K.mul a.y b.y)

theorem perp_div (ψ : R) (v : V2 R) : dot3 K (perp K ψ v) (emb K v) = K.zero := by
  show K.add (K.add (K.mul (K.neg (K.mul ψ v.y)) v.x) (K.mul (K.mul ψ v.x) v.y)) (K.mul K.zero K.zero) = K.zero
  generalize v.x = a
  generalize v.y = b
  lib_ring

theorem dotA (s : R) (x y : V2 R) : dot3 K (perp K s x) (emb K y) = K.mul s (J K x y) := by
  show K.add (K.add (K.mul (K.neg (K.mul s x.y)) y.x) (K.mul (K.mul s x.x) y.y)) (K.mul K.zero K.zero)
    = K.mul s (K.add (K.mul x.x y.y) (K.neg (K.mul x.y y.x)))
  generalize x.x = a
  generalize x.y = b
  generalize y.x = c
  generalize y.y = d
  lib_ring

theorem dotB (t n u : R) (y z : V2 R) :
    dot3 K (perp K t y) (sc K n (perp K u z)) = K.mul n (K.mul t (K.mul u (dot2 K y z))) := by
  show K.add (K.add (K.mul (K.neg (K.mul t y.y)) (K.mul n (K.neg (K.mul u z.y))))
      (K.mul (K.mul t y.x) (K.mul n (K.mul u z.x)))) (K.mul K.zero (K.mul n K.zero))
    = K.mul n (K.mul t (K.mul u (K.add (K.mul y.x z.x) (K.mul y.y z.y))))
  generalize y.x = a
  generalize y.y = b
  generalize z.x = c
  generalize z.y = d
  lib_ring

theorem Jneg (x y : V2 R) : J K y x = K.neg (J K x y) := by
  show K.add (K.mul y.x x.y) (K.neg (K.mul y.y x.x)) = K.neg (K.add (K.mul x.x y.y) (K.neg (K.mul x.y y.x)))
  generalize x.x = a
  generalize x.y = b
  generalize y.x = c
  generalize y.y = d
  lib_ring

/-- The weight of the ordered triple (p, q, r) with δ = 1. -/
def core (ι : R) (ψp ψq ψr : R) (p q r : V2 R) : R :=
  K.mul (K.mul ι (K.mul ψp (J K p q))) (K.mul (n2 K r) (K.mul ψq (K.mul ψr (dot2 K q r))))

theorem core_hex (ι a b c : R) (p q r : V2 R) (t : Triad K p q r) :
    K.add (K.add (K.add (K.add (K.add (core K ι a b c p q r) (core K ι b a c q p r)) (core K ι b c a q r p))
      (core K ι c b a r q p)) (core K ι c a b r p q)) (core K ι a c b p r q) = K.zero := by
  unfold core
  rw [Jneg K p q, Jneg K q r, Jneg K r p, J_cyclic2 K p q r t, J_cyclic1 K p q r t]
  generalize J K q r = j
  unfold n2 dot2
  rw [t.1, t.2]
  generalize q.x = x1
  generalize q.y = y1
  generalize r.x = x2
  generalize r.y = y2
  lib_ring

/-- The integrand of B(k, u, u, w) for the embedded planar field. -/
def g (k2 : I → V2 R) (δ : I → I → I → R) (ι : R) (ψ : I → R) (p q r : I) : R :=
  K.mul (K.mul (δ p q r) (K.mul ι (dot3 K (perp K (ψ p) (k2 p)) (emb K (k2 q)))))
    (dot3 K (perp K (ψ q) (k2 q)) (sc K (n2 K (k2 r)) (perp K (ψ r) (k2 r))))

theorem g_eq (k2 : I → V2 R) (δ : I → I → I → R) (ι : R) (ψ : I → R) (p q r : I) :
    g K k2 δ ι ψ p q r = K.mul (δ p q r) (core K ι (ψ p) (ψ q) (ψ r) (k2 p) (k2 q) (k2 r)) := by
  unfold g core
  rw [dotA, dotB]
  generalize δ p q r = d
  generalize J K (k2 p) (k2 q) = j
  generalize n2 K (k2 r) = n
  generalize dot2 K (k2 q) (k2 r) = e
  generalize ψ p = a
  generalize ψ q = b
  generalize ψ r = c
  lib_ring

theorem hex_zero (k2 : I → V2 R) (δ : I → I → I → R) (ι : R) (ψ : I → R)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2 p) (k2 q) (k2 r))) (p q r : I) :
    K.add (K.add (K.add (K.add (K.add (g K k2 δ ι ψ p q r) (g K k2 δ ι ψ q p r)) (g K k2 δ ι ψ q r p))
      (g K k2 δ ι ψ r q p)) (g K k2 δ ι ψ r p q)) (g K k2 δ ι ψ p r q) = K.zero := by
  have e1 : δ q p r = δ p q r := hsw p q r
  have e2 : δ q r p = δ p q r := hs1 p q r
  have e3 : δ r q p = δ p q r := ((hs1 p r q).trans (hs1 q p r)).trans (hsw p q r)
  have e4 : δ r p q = δ p q r := (hs1 r p q).symm
  have e5 : δ p r q = δ p q r := (hs1 q p r).trans (hsw p q r)
  rw [g_eq, g_eq, g_eq, g_eq, g_eq, g_eq, e1, e2, e3, e4, e5]
  cases htri p q r with
  | inl h0 =>
    rw [h0]
    generalize core K ι (ψ p) (ψ q) (ψ r) (k2 p) (k2 q) (k2 r) = c1
    generalize core K ι (ψ q) (ψ p) (ψ r) (k2 q) (k2 p) (k2 r) = c2
    generalize core K ι (ψ q) (ψ r) (ψ p) (k2 q) (k2 r) (k2 p) = c3
    generalize core K ι (ψ r) (ψ q) (ψ p) (k2 r) (k2 q) (k2 p) = c4
    generalize core K ι (ψ r) (ψ p) (ψ q) (k2 r) (k2 p) (k2 q) = c5
    generalize core K ι (ψ p) (ψ r) (ψ q) (k2 p) (k2 r) (k2 q) = c6
    lib_ring
  | inr h1 =>
    rw [h1.1, K.one_mul, K.one_mul, K.one_mul, K.one_mul, K.one_mul, K.one_mul]
    exact core_hex K ι (ψ p) (ψ q) (ψ r) (k2 p) (k2 q) (k2 r) h1.2

theorem S3_add2 (F G : I → I → I → R) (l : List I) :
    K.add (S3 K F l) (S3 K G l) = S3 K (fun p q r => K.add (F p q r) (G p q r)) l := by
  unfold S3
  rw [← lsum_add]
  apply lsum_ext; intro p
  rw [← lsum_add]
  apply lsum_ext; intro q
  rw [← lsum_add]

theorem S3_swap (F : I → I → I → R) (l : List I) : S3 K (fun p q r => F q p r) l = S3 K F l :=
  FourierGalerkin.lsum_swap K (fun p q => lsum K (fun r => F q p r) l) l l

/-- **The embedded planar class has zero enstrophy production**: B(k, u, u, |k|²u) = 0. -/
theorem enst_embed (k2 : I → V2 R) (δ : I → I → I → R) (ι : R) (ψ : I → R) (l : List I)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2 p) (k2 q) (k2 r)))
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero) :
    B K l δ ι (fun p => emb K (k2 p)) (fun p => perp K (ψ p) (k2 p)) (fun p => perp K (ψ p) (k2 p))
      (fun r => sc K (n2 K (k2 r)) (perp K (ψ r) (k2 r))) = K.zero := by
  show S3 K (g K k2 δ ι ψ) l = K.zero
  apply h6
  have s1 : S3 K (fun p q r => g K k2 δ ι ψ q p r) l = S3 K (g K k2 δ ι ψ) l := S3_swap K _ l
  have s2 : S3 K (fun p q r => g K k2 δ ι ψ q r p) l = S3 K (g K k2 δ ι ψ) l := triple_cycle K _ l
  have s3 : S3 K (fun p q r => g K k2 δ ι ψ r p q) l = S3 K (g K k2 δ ι ψ) l :=
    (triple_cycle K (fun p q r => g K k2 δ ι ψ q r p) l).trans s2
  have s4 : S3 K (fun p q r => g K k2 δ ι ψ r q p) l = S3 K (g K k2 δ ι ψ) l :=
    (triple_cycle K (fun p q r => g K k2 δ ι ψ q p r) l).trans s1
  have s5 : S3 K (fun p q r => g K k2 δ ι ψ p r q) l = S3 K (g K k2 δ ι ψ) l :=
    ((triple_cycle K (fun p q r => g K k2 δ ι ψ r q p) l).trans
      (triple_cycle K (fun p q r => g K k2 δ ι ψ q p r) l)).trans s1
  calc _ = K.add (K.add (K.add (K.add (K.add (S3 K (g K k2 δ ι ψ) l) (S3 K (fun p q r => g K k2 δ ι ψ q p r) l))
          (S3 K (fun p q r => g K k2 δ ι ψ q r p) l)) (S3 K (fun p q r => g K k2 δ ι ψ r q p) l))
          (S3 K (fun p q r => g K k2 δ ι ψ r p q) l)) (S3 K (fun p q r => g K k2 δ ι ψ p r q) l) := by
        rw [s1, s2, s3, s4, s5]
    _ = S3 K (fun p q r => K.add (K.add (K.add (K.add (K.add (g K k2 δ ι ψ p q r) (g K k2 δ ι ψ q p r))
          (g K k2 δ ι ψ q r p)) (g K k2 δ ι ψ r q p)) (g K k2 δ ι ψ r p q)) (g K k2 δ ι ψ p r q)) l := by
        rw [S3_add2, S3_add2, S3_add2, S3_add2, S3_add2]
    _ = K.zero := by
        unfold S3
        apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l); intro p
        apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l); intro q
        apply (lsum_ext K _ (fun _ => K.zero) _ l).trans (lsum_zero K l); intro r
        exact hex_zero K k2 δ ι ψ hs1 hsw htri p q r

end Ring
end Embed2D

#print axioms Embed2D.perp_div
#print axioms Embed2D.dotA
#print axioms Embed2D.dotB
#print axioms Embed2D.Jneg
#print axioms Embed2D.core_hex
#print axioms Embed2D.g_eq
#print axioms Embed2D.hex_zero
#print axioms Embed2D.S3_add2
#print axioms Embed2D.S3_swap
#print axioms Embed2D.enst_embed
