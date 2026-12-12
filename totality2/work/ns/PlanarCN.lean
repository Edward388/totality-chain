/-
  ns/PlanarCN.lean — T37 goal s6g route (2), third piece: the Crank–Nicolson step of the 3D Fourier–Galerkin
  scheme with the Leray-projected force does not increase the enstrophy on the planar class, for every datum
  (no smallness, no cutoff dependence).
  Scheme per mode r and component c (s = a' + a, the doubled midpoint, F_r = P_r Nl_r(s, s)):
      a'_c − a_c = h(−ν w_r s_c + F_c),   w_r = |k_r|².
    StepV, mode3   the per-mode identity  w|a'|² + hν w²|s|² = w|a|² + h w (s · F)
    cn_sum         the sum over the modes
    cn_le          Σ w|a'|² ≤ Σ w|a|² once Σ w (s · F) = 0
    emb_div        k · s = 0 for planar divergence-free s
    planar_neutral Σ w_r s_r · P_r Nl_r(s, s) = 0 when s is planar and divergence-free (Planar3D.enst_planar)
    planar_cn      the statement: Z(a') ≤ Z(a)

  Lean 4 core plus ns/Planar3D, ns/GalerkinForce (Nl, B_eq), ns/LerayProj2 (proj_test), lib/RingTac. Proofs by hand.
-/
import ns.Planar3D

namespace PlanarCN
open DetChain NSChain LibRing FourierGalerkin Enstrophy2D Galerkin2D Embed2D GalerkinForce Planar3D
  LerayProj LerayProj2

section Ring
variable {R : Type} (K : CRing R) {I : Type}

/-- One Crank–Nicolson step on one mode, componentwise. -/
def StepV (h ν w : R) (a' a F : V3 R) : Prop :=
  K.add a'.x (K.neg a.x) = K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.x a.x)))) F.x) ∧
  K.add a'.y (K.neg a.y) = K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.y a.y)))) F.y) ∧
  K.add a'.z (K.neg a.z) = K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add a'.z a.z)))) F.z)

theorem mode3 (h ν w : R) (a' a F : V3 R) (st : StepV K h ν w a' a F) :
    K.add (K.mul w (dot3 K a' a')) (K.mul (K.mul h ν) (K.mul w (K.mul w (dot3 K (add3 K a' a) (add3 K a' a)))))
      = K.add (K.mul w (dot3 K a a)) (K.mul h (K.mul w (dot3 K (add3 K a' a) F))) := by
  have px := per_mode K a.x a'.x w F.x h ν st.1
  have py := per_mode K a.y a'.y w F.y h ν st.2.1
  have pz := per_mode K a.z a'.z w F.z h ν st.2.2
  show K.add (K.mul w (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z)))
      (K.mul (K.mul h ν) (K.mul w (K.mul w (K.add (K.add (K.mul (K.add a'.x a.x) (K.add a'.x a.x))
        (K.mul (K.add a'.y a.y) (K.add a'.y a.y))) (K.mul (K.add a'.z a.z) (K.add a'.z a.z))))))
    = K.add (K.mul w (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z)))
      (K.mul h (K.mul w (K.add (K.add (K.mul (K.add a'.x a.x) F.x) (K.mul (K.add a'.y a.y) F.y))
        (K.mul (K.add a'.z a.z) F.z))))
  rw [px, py, pz]
  generalize K.add a'.x a.x = sx
  generalize K.add a'.y a.y = sy
  generalize K.add a'.z a.z = sz
  generalize a.x = x
  generalize a.y = y
  generalize a.z = z
  generalize F.x = fx
  generalize F.y = fy
  generalize F.z = fz
  lib_ring

theorem cn_sum (w : I → R) (h ν : R) (a a' F : I → V3 R) (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (F r)) :
    ∀ l : List I,
    K.add (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l)
      (K.mul (K.mul h ν) (lsum K (fun r => K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l))
    = K.add (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l)
      (K.mul h (lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r))) l))
  | [] => by
    show K.add K.zero (K.mul (K.mul h ν) K.zero) = K.add K.zero (K.mul h K.zero)
    lib_ring
  | r :: l => by
    have ih := cn_sum w h ν a a' F st l
    have m := mode3 K h ν (w r) (a' r) (a r) (F r) (st r)
    show K.add (K.add (K.mul (w r) (dot3 K (a' r) (a' r))) (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l))
        (K.mul (K.mul h ν) (K.add (K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r)))))
          (lsum K (fun r => K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l)))
      = K.add (K.add (K.mul (w r) (dot3 K (a r) (a r))) (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l))
        (K.mul h (K.add (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r)))
          (lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r))) l)))
    revert ih m
    generalize lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l = L1
    generalize lsum K (fun r => K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l = LY
    generalize lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l = L0
    generalize lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r))) l = LP
    generalize K.mul (w r) (dot3 K (a' r) (a' r)) = X1
    generalize K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r)))) = Y
    generalize K.mul (w r) (dot3 K (a r) (a r)) = X0
    generalize K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r)) = Pp
    intro ih m
    have e1 : K.add (K.add X1 L1) (K.mul (K.mul h ν) (K.add Y LY))
        = K.add (K.add X1 (K.mul (K.mul h ν) Y)) (K.add L1 (K.mul (K.mul h ν) LY)) := by lib_ring
    have e2 : K.add (K.add X0 (K.mul h Pp)) (K.add L0 (K.mul h LP))
        = K.add (K.add X0 L0) (K.mul h (K.add Pp LP)) := by lib_ring
    rw [e1, m, ih, e2]

theorem d3nn (P : Cone K) (a : V3 R) : P.nn (dot3 K a a) :=
  P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _)

theorem lnn (P : Cone K) (f : I → R) (hf : ∀ i, P.nn (f i)) : ∀ l : List I, P.nn (lsum K f l)
  | [] => P.nn_zero
  | r :: l => P.nn_add _ _ (hf r) (lnn P f hf l)

theorem cn_le (P : Cone K) (w : I → R) (h ν : R) (a a' F : I → V3 R) (l : List I)
    (hw : ∀ r, P.nn (w r)) (hh : P.nn h) (hν : P.nn ν)
    (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (F r))
    (neutral : lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r))) l = K.zero) :
    Le K P (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l) (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l) :=
  ⟨_, P.nn_mul _ _ (P.nn_mul _ _ hh hν) (lnn K P _ (fun r => P.nn_mul _ _ (hw r) (P.nn_mul _ _ (hw r) (d3nn K P _))) l),
    (cn_sum K w h ν a a' F st l).trans (by rw [neutral, mul_zero K, add_zero'])⟩

theorem emb_div (k : V2 R) (s : V3 R) (hdiv : K.add (K.mul s.x k.x) (K.mul s.y k.y) = K.zero) :
    dot3 K (emb K k) s = K.zero := by
  have e : dot3 K (emb K k) s = K.add (K.add (K.mul s.x k.x) (K.mul s.y k.y)) (K.mul K.zero s.z) := by
    show K.add (K.add (K.mul k.x s.x) (K.mul k.y s.y)) (K.mul K.zero s.z)
      = K.add (K.add (K.mul s.x k.x) (K.mul s.y k.y)) (K.mul K.zero s.z)
    generalize k.x = a
    generalize k.y = b
    generalize s.x = c
    generalize s.y = d
    generalize s.z = f
    lib_ring
  rw [e, hdiv]
  generalize s.z = f
  lib_ring

theorem w_dot (c : R) (s N : V3 R) : K.mul c (dot3 K s N) = dot3 K (sc K c s) N := by
  show K.mul c (K.add (K.add (K.mul s.x N.x) (K.mul s.y N.y)) (K.mul s.z N.z))
    = K.add (K.add (K.mul (K.mul c s.x) N.x) (K.mul (K.mul c s.y) N.y)) (K.mul (K.mul c s.z) N.z)
  generalize s.x = a
  generalize s.y = b
  generalize s.z = d
  generalize N.x = e
  generalize N.y = f
  generalize N.z = g
  lib_ring

/-- **Planar neutrality of the projected force.** -/
theorem planar_neutral (k2 : I → V2 R) (κ κ' : I → R) (δ : I → I → I → R) (ι : R) (s : I → V3 R) (l : List I)
    (hκ : ∀ p, K.mul (κ p) (n2 K (k2 p)) = K.one) (hz : ∀ p, (s p).z = K.zero)
    (hdiv : ∀ p, K.add (K.mul (s p).x (k2 p).x) (K.mul (s p).y (k2 p).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2 p) (k2 q) (k2 r)))
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero) :
    lsum K (fun r => K.mul (n2 K (k2 r)) (dot3 K (s r)
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) s s r)))) l = K.zero := by
  have e : ∀ r, K.mul (n2 K (k2 r)) (dot3 K (s r)
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) s s r)))
      = dot3 K (sc K (n2 K (k2 r)) (s r)) (Nl K l δ ι (fun p => emb K (k2 p)) s s r) := fun r => by
    rw [proj_test K (κ' r) (emb K (k2 r)) (s r) _ (emb_div K (k2 r) (s r) (hdiv r))]
    exact w_dot K _ _ _
  exact ((lsum_ext K _ _ e l).trans
    (B_eq K l δ ι (fun p => emb K (k2 p)) s s (fun r => sc K (n2 K (k2 r)) (s r))).symm).trans
    (enst_planar K k2 κ δ ι s l hκ hz hdiv hs1 hsw htri h6)

/-- **Planar CN enstrophy**: for planar divergence-free doubled midpoints, the projected CN step does not
increase Z = Σ |k|²|a|², for every datum. -/
theorem planar_cn (P : Cone K) (k2 : I → V2 R) (κ κ' : I → R) (δ : I → I → I → R) (ι h ν : R)
    (a a' : I → V3 R) (l : List I) (hh : P.nn h) (hν : P.nn ν)
    (hκ : ∀ p, K.mul (κ p) (n2 K (k2 p)) = K.one) (hz : ∀ p, (add3 K (a' p) (a p)).z = K.zero)
    (hdiv : ∀ p, K.add (K.mul (add3 K (a' p) (a p)).x (k2 p).x) (K.mul (add3 K (a' p) (a p)).y (k2 p).y) = K.zero)
    (hs1 : ∀ p q r, δ q r p = δ p q r) (hsw : ∀ p q r, δ q p r = δ p q r)
    (htri : ∀ p q r, δ p q r = K.zero ∨ (δ p q r = K.one ∧ Triad K (k2 p) (k2 q) (k2 r)))
    (h6 : ∀ x : R, K.add (K.add (K.add (K.add (K.add x x) x) x) x) x = K.zero → x = K.zero)
    (st : ∀ r, StepV K h ν (n2 K (k2 r)) (a' r) (a r)
      (proj K (κ' r) (emb K (k2 r)) (Nl K l δ ι (fun p => emb K (k2 p)) (fun p => add3 K (a' p) (a p))
        (fun p => add3 K (a' p) (a p)) r))) :
    Le K P (lsum K (fun r => K.mul (n2 K (k2 r)) (dot3 K (a' r) (a' r))) l)
      (lsum K (fun r => K.mul (n2 K (k2 r)) (dot3 K (a r) (a r))) l) :=
  cn_le K P (fun r => n2 K (k2 r)) h ν a a' _ l (fun _ => P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) hh hν st
    (planar_neutral K k2 κ κ' δ ι (fun p => add3 K (a' p) (a p)) l hκ hz hdiv hs1 hsw htri h6)

end Ring
end PlanarCN

#print axioms PlanarCN.mode3
#print axioms PlanarCN.cn_sum
#print axioms PlanarCN.d3nn
#print axioms PlanarCN.lnn
#print axioms PlanarCN.cn_le
#print axioms PlanarCN.emb_div
#print axioms PlanarCN.w_dot
#print axioms PlanarCN.planar_neutral
#print axioms PlanarCN.planar_cn
