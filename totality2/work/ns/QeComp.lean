/-
  ns/QeComp.lean — T37 cycle 1896 (goal G860e, piece b1): the step-size distance Qe controls each coefficient
  component: for r ∈ l with |k_r|² ≥ 1,
    qe_comp_x/y/z   ν·(u_r.x − v_r.x)² ≤ Qe(u, v)     (likewise y, z)
    div_nu          ν·y ≤ X, ν·iν = 1, iν ≥ 0  ⇒  y ≤ iν·X
  so a level-to-level bound Qe ≤ X·hʲ (StepUniformS) gives the squared component bounds (iν·X)·hʲ needed by
  RiemannInst for the dissipation term A.
  Lean 4 core plus ns/StepCauchy, ns/RealCoef.
-/
import ns.StepCauchy
import ns.RealCoef

namespace QeComp
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin ForceBound EnstDiff EnstGalerkin ForceDiff
  StepCauchy RealCoef DyadicCoef ModeCount CubeCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem qe_term (ν k : R) (hν : O.nn ν) (hk : O.nn k) (l : List I) (kz : I → Mode) (u v : I → V3 R) (r : I)
    (hr : r ∈ l) (hw : Le K O.toCone K.one (wt K kz r)) :
    Le K O.toCone (K.mul ν (dot3 K (dF K u v r) (dF K u v r))) (Qe K ν k l kz u v) := by
  have a := le_mu K O (wt K kz r) _ hw (dot3_nn K O.toCone (dF K u v r))
  have b := term_le K O (fun r => K.mul (wt K kz r) (dot3 K (dF K u v r) (dF K u v r)))
    (fun r => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l r hr
  have c := le_mul_nn K O.toCone ν _ _ hν (le_trans' K O.toCone _ _ _ a b)
  refine le_trans' K O.toCone _ _ _ c ⟨_, O.nn_mul _ _ (O.nn_mul _ _ hk (O.nn_sq ν))
    (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l), rfl⟩

theorem qe_comp (ν k : R) (hν : O.nn ν) (hk : O.nn k) (l : List I) (kz : I → Mode) (u v : I → V3 R) (r : I)
    (hr : r ∈ l) (hw : Le K O.toCone K.one (wt K kz r)) (f : V3 R → R)
    (hfc : ∀ w, Le K O.toCone (K.mul (f w) (f w)) (dot3 K w w)) :
    Le K O.toCone (K.mul ν (K.mul (f (dF K u v r)) (f (dF K u v r)))) (Qe K ν k l kz u v) :=
  le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone ν _ _ hν (hfc _)) (qe_term K O ν k hν hk l kz u v r hr hw)

theorem qe_comp_x (ν k : R) (hν : O.nn ν) (hk : O.nn k) (l : List I) (kz : I → Mode) (u v : I → V3 R) (r : I)
    (hr : r ∈ l) (hw : Le K O.toCone K.one (wt K kz r)) :
    Le K O.toCone (K.mul ν (K.mul (sub K (u r).x (v r).x) (sub K (u r).x (v r).x))) (Qe K ν k l kz u v) :=
  qe_comp K O ν k hν hk l kz u v r hr hw (fun w => w.x) (comp_x K O)

theorem qe_comp_y (ν k : R) (hν : O.nn ν) (hk : O.nn k) (l : List I) (kz : I → Mode) (u v : I → V3 R) (r : I)
    (hr : r ∈ l) (hw : Le K O.toCone K.one (wt K kz r)) :
    Le K O.toCone (K.mul ν (K.mul (sub K (u r).y (v r).y) (sub K (u r).y (v r).y))) (Qe K ν k l kz u v) :=
  qe_comp K O ν k hν hk l kz u v r hr hw (fun w => w.y) (comp_y K O)

theorem qe_comp_z (ν k : R) (hν : O.nn ν) (hk : O.nn k) (l : List I) (kz : I → Mode) (u v : I → V3 R) (r : I)
    (hr : r ∈ l) (hw : Le K O.toCone K.one (wt K kz r)) :
    Le K O.toCone (K.mul ν (K.mul (sub K (u r).z (v r).z) (sub K (u r).z (v r).z))) (Qe K ν k l kz u v) :=
  qe_comp K O ν k hν hk l kz u v r hr hw (fun w => w.z) (comp_z K O)

theorem div_nu (ν iν y X : R) (hi : O.nn iν) (hνi : K.mul ν iν = K.one) (h : Le K O.toCone (K.mul ν y) X) :
    Le K O.toCone y (K.mul iν X) := by
  have a := le_mul_nn K O.toCone iν _ _ hi h
  rw [show K.mul iν (K.mul ν y) = K.mul (K.mul ν iν) y by lib_ring, hνi, show K.mul K.one y = y by lib_ring] at a
  exact a

end Gen
end QeComp

#print axioms QeComp.qe_term
#print axioms QeComp.qe_comp_x
#print axioms QeComp.qe_comp_y
#print axioms QeComp.qe_comp_z
#print axioms QeComp.div_nu
