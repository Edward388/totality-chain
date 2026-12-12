/-
  ns/CNEndpoint.lean — T37 goal s6g (CN, endpoint control): for one projected Crank–Nicolson step of the 3D
  Fourier–Galerkin scheme on integer modes with weights |k_r|² ≤ W, the new state is controlled by the doubled
  midpoint s = a' + a once Z(s) ≤ λ:
      4 Z(a') ≤ (2 + 4h²ν²W² + 4h²W·(135ι²λ)·W) · Z(s).
  This is the hypothesis hc of CNEventual at fixed truncation.
    comp_end    one component: 4p² + 4q² + 2h²(νw(p+q) + f)² = 2(p+q)² + 2h²(2ν²w²(p+q)² + 2f²)  (from the step)
    mode_end    4|a'|² ≤ 2|s|² + 2h²(2ν²w²|s|² + 2|F|²)
    mono_alg    weighting by 0 ≤ w ≤ W
    a_le_wz     A(s) ≤ W·Z(s)
    cn_endpoint the statement

  Lean 4 core plus ns/CNSmall. Proofs by hand.
-/
import ns.CNSmall

namespace CNEndpoint
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin LerayProj PlanarCN CNYoung CNSmall

section Gen
variable {R : Type} (K : CRing R)

def two : R := K.add K.one K.one

def CL (p q f h ν w : R) : R :=
  K.add (K.mul (K.add (two K) (two K)) (K.mul p p))
    (K.add (K.mul (K.add (two K) (two K)) (K.mul q q))
      (K.mul (K.mul (two K) (K.mul h h)) (K.mul (K.add (K.mul (K.mul ν w) (K.add p q)) f) (K.add (K.mul (K.mul ν w) (K.add p q)) f))))

def CR (p q f h ν w : R) : R :=
  K.add (K.mul (two K) (K.mul (K.add p q) (K.add p q)))
    (K.mul (K.mul (two K) (K.mul h h)) (K.add (K.mul (two K) (K.mul (K.mul ν ν) (K.mul (K.mul w w) (K.mul (K.add p q) (K.add p q)))))
      (K.mul (two K) (K.mul f f))))

theorem comp_end (p q f h ν w : R)
    (st : K.add p (K.neg q) = K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add p q)))) f)) :
    CL K p q f h ν w = CR K p q f h ν w := by
  have z : K.add (K.add p (K.neg q)) (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add p q)))) f))) = K.zero := by
    rw [st]; lib_ring
  unfold CL CR two
  calc _ = K.add (K.add (K.mul (K.add K.one K.one) (K.mul (K.add p q) (K.add p q)))
          (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν)
            (K.mul (K.mul w w) (K.mul (K.add p q) (K.add p q))))) (K.mul (K.add K.one K.one) (K.mul f f)))))
          (K.mul (K.add K.one K.one) (K.mul (K.add (K.add p (K.neg q)) (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add p q)))) f))))
            (K.add (K.add p (K.neg q)) (K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add p q)))) f))))) := by lib_ring
    _ = _ := by rw [z]; lib_ring

end Gen

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem two_nn : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)

theorem mode_end (h ν w : R) (a' a F : V3 R) (st : StepV K h ν w a' a F) :
    Le K O.toCone (K.mul (K.add (two K) (two K)) (dot3 K a' a'))
      (K.add (K.mul (two K) (dot3 K (add3 K a' a) (add3 K a' a)))
        (K.mul (K.mul (two K) (K.mul h h)) (K.add (K.mul (two K) (K.mul (K.mul ν ν) (K.mul (K.mul w w) (dot3 K (add3 K a' a) (add3 K a' a)))))
          (K.mul (two K) (dot3 K F F))))) := by
  refine ⟨K.add (K.mul (K.add (two K) (two K)) (dot3 K a a))
      (K.mul (K.mul (two K) (K.mul h h)) (dot3 K (add3 K (smul3 K (K.mul ν w) (add3 K a' a)) F) (add3 K (smul3 K (K.mul ν w) (add3 K a' a)) F))),
    O.nn_add _ _ (O.nn_mul _ _ (O.nn_add _ _ (two_nn K O) (two_nn K O)) (d3nn K O.toCone _))
      (O.nn_mul _ _ (O.nn_mul _ _ (two_nn K O) (O.nn_sq h)) (d3nn K O.toCone _)), ?_⟩
  have ex := comp_end K a'.x a.x F.x h ν w st.1
  have ey := comp_end K a'.y a.y F.y h ν w st.2.1
  have ez := comp_end K a'.z a.z F.z h ν w st.2.2
  show (K.add (K.mul (K.add (two K) (two K)) (K.add (K.add (K.mul a'.x a'.x) (K.mul a'.y a'.y)) (K.mul a'.z a'.z))) (K.add (K.mul (K.add (two K) (two K)) (K.add (K.add (K.mul a.x a.x) (K.mul a.y a.y)) (K.mul a.z a.z))) (K.mul (K.mul (two K) (K.mul h h)) (K.add (K.add (K.mul (K.add (K.mul (K.mul ν w) (K.add a'.x a.x)) F.x) (K.add (K.mul (K.mul ν w) (K.add a'.x a.x)) F.x)) (K.mul (K.add (K.mul (K.mul ν w) (K.add a'.y a.y)) F.y) (K.add (K.mul (K.mul ν w) (K.add a'.y a.y)) F.y))) (K.mul (K.add (K.mul (K.mul ν w) (K.add a'.z a.z)) F.z) (K.add (K.mul (K.mul ν w) (K.add a'.z a.z)) F.z))))))
      = (K.add (K.mul (two K) (K.add (K.add (K.mul (K.add a'.x a.x) (K.add a'.x a.x)) (K.mul (K.add a'.y a.y) (K.add a'.y a.y))) (K.mul (K.add a'.z a.z) (K.add a'.z a.z)))) (K.mul (K.mul (two K) (K.mul h h)) (K.add (K.mul (two K) (K.mul (K.mul ν ν) (K.mul (K.mul w w) (K.add (K.add (K.mul (K.add a'.x a.x) (K.add a'.x a.x)) (K.mul (K.add a'.y a.y) (K.add a'.y a.y))) (K.mul (K.add a'.z a.z) (K.add a'.z a.z)))))) (K.mul (two K) (K.add (K.add (K.mul F.x F.x) (K.mul F.y F.y)) (K.mul F.z F.z))))))
  calc _ = K.add (K.add (CL K a'.x a.x F.x h ν w) (CL K a'.y a.y F.y h ν w)) (CL K a'.z a.z F.z h ν w) := by
        unfold CL
        generalize two K = t
        generalize a'.x = p1; generalize a'.y = p2; generalize a'.z = p3
        generalize a.x = q1; generalize a.y = q2; generalize a.z = q3
        generalize F.x = f1; generalize F.y = f2; generalize F.z = f3
        lib_ring
    _ = K.add (K.add (CR K a'.x a.x F.x h ν w) (CR K a'.y a.y F.y h ν w)) (CR K a'.z a.z F.z h ν w) := by rw [ex, ey, ez]
    _ = _ := by
        unfold CR
        generalize two K = t
        generalize a'.x = p1; generalize a'.y = p2; generalize a'.z = p3
        generalize a.x = q1; generalize a.y = q2; generalize a.z = q3
        generalize F.x = f1; generalize F.y = f2; generalize F.z = f3
        lib_ring

theorem mono_alg (w W P x y h ν : R) (hw : O.nn w) (hwW : Le K O.toCone w W) (hx : O.nn x) (hy : O.nn y)
    (base : Le K O.toCone (K.mul (K.add (two K) (two K)) P)
      (K.add (K.mul (two K) x) (K.mul (K.mul (two K) (K.mul h h)) (K.add (K.mul (two K) (K.mul (K.mul ν ν) (K.mul (K.mul w w) x)))
        (K.mul (two K) y))))) :
    Le K O.toCone (K.mul (K.add (two K) (two K)) (K.mul w P))
      (K.add (K.add (K.mul (two K) (K.mul w x))
          (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) (K.mul (K.mul ν ν) (K.mul W W))) (K.mul w x)))
        (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) W) y)) :=
  match base, hwW with
  | ⟨d0, hd0, e0⟩, ⟨e, he, eW⟩ =>
    ⟨K.add (K.mul w d0) (K.add (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) (K.mul ν ν))
        (K.mul (K.add (K.mul (two K) (K.mul w e)) (K.mul e e)) (K.mul w x)))
        (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) e) y)),
      O.nn_add _ _ (O.nn_mul _ _ hw hd0) (O.nn_add _ _
        (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ (two_nn K O) (two_nn K O)) (O.nn_sq h)) (O.nn_sq ν))
          (O.nn_mul _ _ (O.nn_add _ _ (O.nn_mul _ _ (two_nn K O) (O.nn_mul _ _ hw he)) (O.nn_sq e)) (O.nn_mul _ _ hw hx)))
        (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ (two_nn K O) (two_nn K O)) (O.nn_sq h)) he) hy)), by
      subst eW
      calc _ = K.add (K.mul w (K.add (K.mul (K.add (two K) (two K)) P) d0))
            (K.add (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) (K.mul ν ν))
              (K.mul (K.add (K.mul (two K) (K.mul w e)) (K.mul e e)) (K.mul w x)))
              (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) e) y)) := by
            generalize two K = t
            lib_ring
        _ = _ := by
            rw [e0]
            unfold two
            lib_ring⟩

theorem a_le_wz (l : List I) (kz : I → TriadSparse.Mode) (W : R) (hW : ∀ r, Le K O.toCone (wt K kz r) W) (b : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r) (dot3 K (b r) (b r)))) l) (K.mul W (Zv K l kz b)) := by
  have t := lsum_le2 K O.toCone (fun r => K.mul (wt K kz r) (K.mul (wt K kz r) (dot3 K (b r) (b r))))
    (fun r => K.mul W (K.mul (wt K kz r) (dot3 K (b r) (b r))))
    (fun r => le_mul_right' K O.toCone (hW r) (O.nn_mul _ _ (d3nn K O.toCone (kv K kz r)) (d3nn K O.toCone (b r)))) l
  rw [lsum_mul_left] at t
  exact t

include mul_inv h10 in
/-- **Endpoint control of the 3D CN step** at fixed truncation. -/
theorem cn_endpoint (l : List I) (kz : I → TriadSparse.Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (κ : I → R) (a a' : I → V3 R)
    (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one) (hκn : ∀ r, O.nn (κ r))
    (st : ∀ r, StepV K h ν (wt K kz r) (a' r) (a r) (proj K (κ r) (kv K kz r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a' p) (a p)) (fun p => add3 K (a' p) (a p)) r)))
    (W lam : R) (hW : ∀ r, Le K O.toCone (wt K kz r) W) (hWn : O.nn W)
    (hZ : Le K O.toCone (Zv K l kz (fun p => add3 K (a' p) (a p))) lam) (hlam : O.nn lam) :
    Le K O.toCone (K.mul (K.add (two K) (two K)) (Zv K l kz a'))
      (K.mul (K.add (K.add (two K) (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) (K.mul (K.mul ν ν) (K.mul W W))))
          (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) W)
            (K.mul (K.mul (K.mul (castN K 135) (K.mul ι ι)) lam) W)))
        (Zv K l kz (fun p => add3 K (a' p) (a p)))) := by
  have t1 := lsum_le2 K O.toCone _ _ (fun r => mono_alg K O (wt K kz r) W (dot3 K (a' r) (a' r))
    (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))) (dot3 K _ _) h ν (d3nn K O.toCone (kv K kz r)) (hW r)
    (d3nn K O.toCone _) (d3nn K O.toCone _) (mode_end K O h ν (wt K kz r) (a' r) (a r) _ (st r))) l
  rw [lsum_add, lsum_add, lsum_mul_left, lsum_mul_left, lsum_mul_left, lsum_mul_left] at t1
  have cn : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  have An : O.nn (lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r)
      (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l) :=
    lnn K O.toCone _ (fun r => O.nn_mul _ _ (d3nn K O.toCone (kv K kz r)) (O.nn_mul _ _ (d3nn K O.toCone (kv K kz r))
      (d3nn K O.toCone _))) l
  have fs := force_sq K O inv mul_inv h10 l kz hd h1 M hM ι κ (fun p => add3 K (a' p) (a p)) hκ hκn
  have f2 := le_trans' K O.toCone _ _ _ fs (le_mul_right' K O.toCone (le_mul_nn K O.toCone _ _ _ cn hZ) An)
  have f3 := le_trans' K O.toCone _ _ _ f2 (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ cn hlam)
    (a_le_wz K O l kz W hW (fun p => add3 K (a' p) (a p))))
  have c2n : O.nn (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) W) :=
    O.nn_mul _ _ (O.nn_mul _ _ (O.nn_add _ _ (two_nn K O) (two_nn K O)) (O.nn_sq h)) hWn
  have t2 : Le K O.toCone (K.mul (K.add (two K) (two K)) (Zv K l kz a'))
      (K.add (K.add (K.mul (two K) (Zv K l kz (fun p => add3 K (a' p) (a p))))
          (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) (K.mul (K.mul ν ν) (K.mul W W)))
            (Zv K l kz (fun p => add3 K (a' p) (a p)))))
        (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) W)
          (K.mul (K.mul (K.mul (castN K 135) (K.mul ι ι)) lam) (K.mul W (Zv K l kz (fun p => add3 K (a' p) (a p))))))) :=
    le_trans' K O.toCone _ _ _ t1 (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) (le_mul_nn K O.toCone _ _ _ c2n f3))
  have e : K.add (K.add (K.mul (two K) (Zv K l kz (fun p => add3 K (a' p) (a p))))
          (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) (K.mul (K.mul ν ν) (K.mul W W)))
            (Zv K l kz (fun p => add3 K (a' p) (a p)))))
        (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) W)
          (K.mul (K.mul (K.mul (castN K 135) (K.mul ι ι)) lam) (K.mul W (Zv K l kz (fun p => add3 K (a' p) (a p))))))
      = K.mul (K.add (K.add (two K) (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) (K.mul (K.mul ν ν) (K.mul W W))))
          (K.mul (K.mul (K.mul (K.add (two K) (two K)) (K.mul h h)) W)
            (K.mul (K.mul (K.mul (castN K 135) (K.mul ι ι)) lam) W)))
        (Zv K l kz (fun p => add3 K (a' p) (a p))) := by
    generalize Zv K l kz (fun p => add3 K (a' p) (a p)) = Z
    generalize two K = t
    generalize castN K 135 = c
    lib_ring
  rw [e] at t2
  exact t2

end Ord
end CNEndpoint

#print axioms CNEndpoint.comp_end
#print axioms CNEndpoint.two_nn
#print axioms CNEndpoint.mode_end
#print axioms CNEndpoint.mono_alg
#print axioms CNEndpoint.a_le_wz
#print axioms CNEndpoint.cn_endpoint
