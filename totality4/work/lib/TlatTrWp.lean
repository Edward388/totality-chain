/-
  lib/TlatTrWp.lean — T46 shared library: the trace from Gamma_0(N p) to Gamma_0(N) (lib/TlatTrace2) through the
  p-part Atkin–Lehner matrix. With p x w − y N z = 1 put G_b = [[x, x b + y], [N z, N z b + p w]] (b < p), so that
  W_p [[1, b], [0, p]] = p G_b for W_p = [[p x, y], [p N z, p w]]. Then I, G_0, …, G_{p−1} are again coset
  representatives: L_j ~ G_{j+1} and L_{p−1} ~ G_0, so
    tr_split      Tr f = f + Σ_{b<p} f ∘ G_b          (f Gamma_0(N p)-invariant, N u − p v = 1)
    wp_up_mat     W_p U_b = p G_b
    up_wp         U_p (f ∘ W_p) = Σ_{b<p} f(p · G_b ·), hence for f(p ω) = c f(ω):
    up_wp_tr      U_p (f ∘ W_p) + c f = c Tr f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrace2
import lib.TlatUp
import lib.TlatAL
import lib.VietaGen

namespace LibTlatTrWp
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibCastZ LibHeckeAct
  LibHeckePPs LibTlatTrace2 LibTlatUp LibTlatAL

/-- G_b = [[x, x b + y], [N z, N z b + p w]]. -/
def G (P N x y z w : Int) (b : Nat) : M2 Int :=
  ⟨x, Z.add (Z.mul x (b : Int)) y, Z.mul N z, Z.add (Z.mul (Z.mul N z) (b : Int)) (Z.mul P w)⟩

theorem g_g0 (P N x y z w : Int) (hd : sub Z (Z.mul (Z.mul P x) w) (Z.mul (Z.mul y N) z) = Z.one) (b : Nat) :
    G0 Z N (G P N x y z w b) := by
  refine ⟨?_, ⟨z, rfl⟩⟩
  show Z.add (Z.mul x (Z.add (Z.mul (Z.mul N z) (b : Int)) (Z.mul P w))) (Z.neg (Z.mul (Z.add (Z.mul x (b : Int)) y) (Z.mul N z))) = Z.one
  rw [← hd]; unfold sub; lib_ring

/-- L_j and G_{j+1} lie in the same coset (the lower-left entry of L_j adj(G_{j+1}) is p (z v + u w)). -/
theorem dv_succ (P N u v x y z w : Int) (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul P v)) = Z.one) (j : Nat) :
    dv Z P (cross (bot (Rep (Z.mul N u) (j + 1))) (bot (G P N x y z w (j + 1)))) := by
  refine ⟨Z.mul N (Z.add (Z.mul z v) (Z.mul u w)), ?_⟩
  have e : ((j + 1 : Nat) : Int) = Z.add (j : Int) Z.one := rfl
  show Z.add (Z.mul (Z.mul N u) (Z.add (Z.mul (Z.mul N z) ((j + 1 : Nat) : Int)) (Z.mul P w)))
      (Z.neg (Z.mul (Z.add (Z.mul (Z.mul N u) (j : Int)) Z.one) (Z.mul N z))) = _
  rw [e]
  calc _ = Z.add (Z.mul P (Z.mul N (Z.add (Z.mul z v) (Z.mul u w))))
          (Z.mul (Z.mul N z) (Z.add (Z.add (Z.mul N u) (Z.neg (Z.mul P v))) (Z.neg Z.one))) := by lib_ring
    _ = _ := by rw [h1]; lib_ring

/-- L_{p−1} and G_0 lie in the same coset. -/
theorem dv_last (q : Nat) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) :
    dv Z ((q + 2 : Nat) : Int) (cross (bot (Rep (Z.mul N u) (q + 2))) (bot (G ((q + 2 : Nat) : Int) N x y z w 0))) := by
  have e : ((q + 2 : Nat) : Int) = Z.add ((q + 1 : Nat) : Int) Z.one := rfl
  refine ⟨Z.mul N (Z.add (Z.add (Z.mul u w) (Z.neg (Z.mul (Z.mul u N) z))) (Z.mul v z)), ?_⟩
  show Z.add (Z.mul (Z.mul N u) (Z.add (Z.mul (Z.mul N z) ((0 : Nat) : Int)) (Z.mul ((q + 2 : Nat) : Int) w)))
      (Z.neg (Z.mul (Z.add (Z.mul (Z.mul N u) ((q + 1 : Nat) : Int)) Z.one) (Z.mul N z))) = _
  rw [show ((0 : Nat) : Int) = Z.zero from rfl]
  rw [e] at h1 ⊢
  calc _ = Z.add (Z.mul (Z.add ((q + 1 : Nat) : Int) Z.one)
            (Z.mul N (Z.add (Z.add (Z.mul u w) (Z.neg (Z.mul (Z.mul u N) z))) (Z.mul v z))))
          (Z.mul (Z.mul N z) (Z.add (Z.add (Z.mul N u) (Z.neg (Z.mul (Z.add ((q + 1 : Nat) : Int) Z.one) v))) (Z.neg Z.one))) := by
        lib_ring
    _ = _ := by rw [h1]; lib_ring

/-- **W_p U_b = p G_b.** -/
theorem wp_up_mat (q : Nat) (N x y z w : Int) (b : Nat) :
    mmul Z (WQ ((q + 2 : Nat) : Int) N x y z w) (U 1 b (q + 2))
      = (⟨Z.mul ((q + 2 : Nat) : Int) (G ((q + 2 : Nat) : Int) N x y z w b).m00,
          Z.mul ((q + 2 : Nat) : Int) (G ((q + 2 : Nat) : Int) N x y z w b).m01,
          Z.mul ((q + 2 : Nat) : Int) (G ((q + 2 : Nat) : Int) N x y z w b).m10,
          Z.mul ((q + 2 : Nat) : Int) (G ((q + 2 : Nat) : Int) N x y z w b).m11⟩ : M2 Int) := by
  rw [show U 1 b (q + 2) = (⟨Z.one, (b : Int), Z.zero, ((q + 2 : Nat) : Int)⟩ : M2 Int) from rfl]
  apply m2_ext <;> (dsimp only [mmul, WQ, G] <;> lib_ring)

section
variable {V : Type} (K : CRing V)

theorem same (Nn P u v : Int) (h1 : Z.add (Z.mul Nn u) (Z.neg (Z.mul P v)) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul Nn P) γ → ∀ ω, f (actC K γ ω) = f ω) {A B : M2 Int} (hA : G0 Z Nn A) (hB : G0 Z Nn B)
    (hx : dv Z P (cross (bot A) (bot B))) (ω : V × V) : f (actC K A ω) = f (actC K B ω) := by
  rw [← adj_cancel A B hB.1, actC_mul]
  exact hf _ (rel_g0 Nn P u v h1 hA hB hx) _

/-- **Trace through G_b**: Tr f = f + Σ_{b<p} f ∘ G_b. -/
theorem tr_split (q : Nat) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Tr2 K q (Z.mul N u) f ω
      = K.add (f ω) (sum (toSemi K) (fun b => f (actC K (G ((q + 2 : Nat) : Int) N x y z w b) ω)) (rng (q + 2))) := by
  have sm : ∀ i b, dv Z ((q + 2 : Nat) : Int) (cross (bot (Rep (Z.mul N u) i)) (bot (G ((q + 2 : Nat) : Int) N x y z w b))) →
      f (actC K (Rep (Z.mul N u) i) ω) = f (actC K (G ((q + 2 : Nat) : Int) N x y z w b) ω) := fun i b hx =>
    same K N _ u v h1 f hf (rep_g0 N u i) (g_g0 _ N x y z w hd b) hx ω
  let g := fun i => f (actC K (Rep (Z.mul N u) i) ω)
  let h := fun b => f (actC K (G ((q + 2 : Nat) : Int) N x y z w b) ω)
  have eL : Tr2 K q (Z.mul N u) f ω = K.add (g 0) (sum (toSemi K) (fun j => g (j + 1)) (rng (q + 2))) :=
    LibVietaGen.sum_shift1 K g (q + 2)
  have eL2 : sum (toSemi K) (fun j => g (j + 1)) (rng (q + 1 + 1))
      = K.add (sum (toSemi K) (fun j => g (j + 1)) (rng (q + 1))) (g (q + 1 + 1)) := sum_rng_succ (toSemi K) _ (q + 1)
  have eR : sum (toSemi K) h (rng (q + 1 + 1)) = K.add (h 0) (sum (toSemi K) (fun j => h (j + 1)) (rng (q + 1))) :=
    LibVietaGen.sum_shift1 K h (q + 1)
  have e0 : g 0 = f ω := congrArg f (actC_id K ω)
  have eS : sum (toSemi K) (fun j => g (j + 1)) (rng (q + 1)) = sum (toSemi K) (fun j => h (j + 1)) (rng (q + 1)) :=
    sum_ext (toSemi K) _ _ (fun j => sm (j + 1) (j + 1) (dv_succ _ N u v x y z w h1 j)) _
  have eT : g (q + 1 + 1) = h 0 := sm (q + 2) 0 (dv_last q N u v x y z w h1)
  show Tr2 K q (Z.mul N u) f ω = K.add (f ω) (sum (toSemi K) h (rng (q + 1 + 1)))
  rw [eL, eL2, eR, e0, eS, eT]
  show K.add (f ω) (K.add _ (h 0)) = _
  lib_ring
/-- **U_p after W_p**: U_p (f ∘ W_p) ω = Σ_{b<p} f(p · G_b ω). -/
theorem up_wp (q : Nat) (N x y z w : Int) (f : V × V → V) (ω : V × V) :
    Up K q (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w')) ω
      = sum (toSemi K) (fun b => f (scl K (castZ K ((q + 2 : Nat) : Int)) (actC K (G ((q + 2 : Nat) : Int) N x y z w b) ω)))
          (rng (q + 2)) :=
  sum_ext (toSemi K) _ _ (fun b => by
    show f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) (actC K (U 1 b (q + 2)) ω)) = _
    rw [← actC_mul, wp_up_mat, act_scalarQ]) _

/-- **U_p (f ∘ W_p) and the trace**: for f(p ω) = c f(ω), U_p (f ∘ W_p) + c f = c Tr f. -/
theorem up_wp_tr (q : Nat) (N u v x y z w : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y N) z) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hc : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω)) (ω : V × V) :
    K.add (Up K q (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) N x y z w) w')) ω) (K.mul c (f ω))
      = K.mul c (Tr2 K q (Z.mul N u) f ω) := by
  rw [up_wp, tr_split K q N u v x y z w h1 hd f hf ω,
    sum_ext (toSemi K) _ (fun b => K.mul c (f (actC K (G ((q + 2 : Nat) : Int) N x y z w b) ω))) (fun b => hc _)]
  have hm := (mul_sum (toSemi K) c (fun b => f (actC K (G ((q + 2 : Nat) : Int) N x y z w b) ω)) (rng (q + 2))).symm
  refine (congrArg (fun s => K.add s (K.mul c (f ω))) hm).trans ?_
  show K.add (K.mul c _) (K.mul c (f ω)) = K.mul c (K.add (f ω) _)
  lib_ring
end

end LibTlatTrWp

#print axioms LibTlatTrWp.g_g0
#print axioms LibTlatTrWp.dv_succ
#print axioms LibTlatTrWp.dv_last
#print axioms LibTlatTrWp.same
#print axioms LibTlatTrWp.tr_split
#print axioms LibTlatTrWp.wp_up_mat
#print axioms LibTlatTrWp.up_wp
#print axioms LibTlatTrWp.up_wp_tr
