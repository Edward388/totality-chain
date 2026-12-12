/-
  ns/CNSerrin.lean — T37 cycle 218 (goal G1, step 5): the discrete Prodi–Serrin bound for a Crank–Nicolson run of a
  3D Galerkin truncation, from the step equations and the transfer bound.

  Lean 4 core plus ns/SerrinMid, ns/MidpointStep, ns/Midpoint, ns/LocalCont (le_of_mul_le), lib/OField. For each time
  t: modes i ∈ l, a_{t+1,i} − a_{t,i} = h(−ν k_i s_i + N_{t,i}), s = a_{t+1} + a_t, weights w ≥ 0,
  σ_t² = Σ w k s², ρ_t² = Σ w s², and the transfer bound h Σ w s N_t ≤ h c X_t ρ_t σ_t (TriadLinf.stretch). Then
  with b_t = (2ν)⁻¹ h c² X_t², 0 ≤ b_t ≤ 1 and S_N = Σ_{t<N} b_t ≤ 1:
      Z_N (1 − S_N)² ≤ Z_0,   Z_t = Σ_i w_i a_{t,i}²                                   (cn_serrin)
-/
import ns.SerrinMid
import ns.MidpointStep
import ns.Midpoint
import ns.LocalCont

namespace CNSerrin
open DetChain NSChain LibRing LibCS LibGron LibOF SerrinDiscrete SerrinSum SerrinMid MidpointStep Midpoint
  EnstrophyStep LocalCont

variable {R : Type} (K : CRing R) {I : Type}

def bk (P : Pos K) (F : OF K P) (h c ν : R) (X : Nat → R) (t : Nat) : R :=
  K.mul (F.inv (K.add ν ν)) (K.mul h (K.mul (K.mul c c) (K.mul (X t) (X t))))

theorem cn_serrin (P : Pos K) (F : OF K P) (w k : I → R) (a Nn : Nat → I → R) (X ρ σ : Nat → R) (h c ν : R)
    (l : List I) (hw : ∀ i, P.nn (w i)) (hh : P.nn h) (hν : P.nn ν) (hν0 : K.add ν ν ≠ K.zero)
    (h4 : K.add (K.add ν ν) (K.add ν ν) ≠ K.zero)
    (step : ∀ t i, sub K (a (t + 1) i) (a t i)
      = K.mul h (K.add (K.neg (K.mul ν (K.mul (k i) (K.add (a (t + 1) i) (a t i))))) (Nn t i)))
    (hσ : ∀ t, K.mul (σ t) (σ t)
      = lsum K (fun i => K.mul (w i) (K.mul (k i) (K.mul (K.add (a (t + 1) i) (a t i)) (K.add (a (t + 1) i) (a t i))))) l)
    (hρ : ∀ t, K.mul (ρ t) (ρ t) = lsum K (fun i => K.mul (w i) (K.mul (K.add (a (t + 1) i) (a t i)) (K.add (a (t + 1) i) (a t i)))) l)
    (hT : ∀ t, le K P (K.mul h (lsum K (fun i => K.mul (w i) (K.mul (K.add (a (t + 1) i) (a t i)) (Nn t i))) l))
      (K.mul h (K.mul (K.mul (K.mul c (X t)) (ρ t)) (σ t))))
    (hb1 : ∀ t, P.nn (sub K K.one (bk K P F h c ν X t)))
    (N : Nat) (hS : P.nn (sub K K.one (sumA K (bk K P F h c ν X) N))) :
    le K P (K.mul (Zw K w (a N) l) (K.mul (sub K K.one (sumA K (bk K P F h c ν X) N))
      (sub K K.one (sumA K (bk K P F h c ν X) N)))) (Zw K w (a 0) l) := by
  have hone := nn_one K P
  have hinv := nn_inv K P F _ (P.nn_add _ _ hν hν) hν0
  have hi := F.mul_inv _ hν0
  have hb : ∀ t, P.nn (bk K P F h c ν X t) := fun t =>
    P.nn_mul _ _ hinv (P.nn_mul _ _ hh (P.nn_mul _ _ (P.nn_sq c) (P.nn_sq (X t))))
  have hZ : ∀ t, P.nn (Zw K w (a t) l) := fun t => by
    unfold Zw
    have g : ∀ l : List I, P.nn (lsum K (fun i => K.mul (w i) (K.mul (a t i) (a t i))) l) := by
      intro l; induction l with
      | nil => exact P.nn_zero
      | cons x l ih => exact P.nn_add _ _ (P.nn_mul _ _ (hw x) (P.nn_sq _)) ih
    exact g l
  apply serrin_mid K P (fun t => Zw K w (a t) l) (bk K P F h c ν X) hb hb1 hone hZ _ N hS
  intro t
  have es := enstrophy_step K P w (a t) (a (t + 1)) k (Nn t) h ν c (X t) (ρ t) (σ t) l (step t) (hσ t) (hT t)
  have mp := midpoint K P w (a t) (a (t + 1)) hw l
  rw [← hρ t] at mp
  have ms := midpoint_step K P (Zw K w (a t) l) (Zw K w (a (t + 1)) l) h c (X t) (ρ t) (σ t) ν hh hν es
    (by
      unfold le at mp ⊢
      rw [show sub K (K.add (K.add (Zw K w (a t) l) (Zw K w (a t) l)) (K.add (Zw K w (a (t + 1)) l) (Zw K w (a (t + 1)) l)))
          (K.mul (ρ t) (ρ t))
        = sub K (K.add (K.add (Zw K w (a (t + 1)) l) (Zw K w (a (t + 1)) l)) (K.add (Zw K w (a t) l) (Zw K w (a t) l)))
          (K.mul (ρ t) (ρ t)) by lib_ring]
      exact mp)
  -- divide 2·(2ν)·[(1 − b) Z'] ≤ 2·(2ν)·[(1 + b) Z] by 2·2ν
  apply le_of_mul_le K P F _ _ (K.add (K.add ν ν) (K.add ν ν)) (P.nn_add _ _ (P.nn_add _ _ hν hν) (P.nn_add _ _ hν hν)) h4
  unfold bk
  generalize Zw K w (a (t + 1)) l = Z' at ms ⊢
  generalize Zw K w (a t) l = Z at ms ⊢
  generalize K.mul h (K.mul (K.mul c c) (K.mul (X t) (X t))) = A at ms ⊢
  unfold le at ms ⊢
  have e1 : K.mul (K.add (K.add ν ν) (K.add ν ν)) (K.mul (K.add K.one (K.mul (F.inv (K.add ν ν)) A)) Z)
      = K.add (K.mul (K.add (K.add ν ν) (K.mul (K.mul (K.add ν ν) (F.inv (K.add ν ν))) A)) Z)
              (K.mul (K.add (K.add ν ν) (K.mul (K.mul (K.add ν ν) (F.inv (K.add ν ν))) A)) Z) := by lib_ring
  have e2 : K.mul (K.add (K.add ν ν) (K.add ν ν)) (K.mul Z' (sub K K.one (K.mul (F.inv (K.add ν ν)) A)))
      = K.add (K.mul (sub K (K.add ν ν) (K.mul (K.mul (K.add ν ν) (F.inv (K.add ν ν))) A)) Z')
              (K.mul (sub K (K.add ν ν) (K.mul (K.mul (K.add ν ν) (F.inv (K.add ν ν))) A)) Z') := by lib_ring
  rw [e1, e2, hi, show K.mul K.one A = A by lib_ring]
  exact ms

end CNSerrin

#print axioms CNSerrin.cn_serrin
