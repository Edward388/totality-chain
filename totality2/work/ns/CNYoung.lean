/-
  ns/CNYoung.lean — T37 goal s6g (CN small data, piece 1): the Young form of the exact Crank–Nicolson enstrophy
  identity of the 3D Fourier–Galerkin scheme, for every datum, over any cone:
      2ν Z(a') + hν² Σ w²|s|² ≤ 2ν Z(a) + h Σ |F|²,    s = a' + a,  Z(b) = Σ w|b|².
    young_mode   2ν w (s·F) ≤ ν² w²|s|² + |F|²   (the square |νws − F|²)
    lsum_le2     sums of termwise inequalities
    cancel_le    x + c ≤ y + c ⇒ x ≤ y
    cn_young     the statement (PlanarCN.cn_sum, times 2ν, Young, cancel)
  With a force bound Σ|F|² ≤ C·A(s)·Z(s) this is the CN form of EnstStep (small data next).

  Lean 4 core plus ns/PlanarCN, lib/RingTac. Proofs by hand.
-/
import ns.PlanarCN

namespace CNYoung
open DetChain NSChain LibRing FourierGalerkin LerayProj PlanarCN

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem young_mode (ν w : R) (s F : V3 R) :
    Le K P (K.mul (K.add ν ν) (K.mul w (dot3 K s F)))
      (K.add (K.mul (K.mul ν ν) (K.mul w (K.mul w (dot3 K s s)))) (dot3 K F F)) := by
  refine ⟨dot3 K (add3 K (smul3 K (K.mul ν w) s) (neg3 K F)) (add3 K (smul3 K (K.mul ν w) s) (neg3 K F)), d3nn K P _, ?_⟩
  show K.add (K.mul (K.add ν ν) (K.mul w (K.add (K.add (K.mul s.x F.x) (K.mul s.y F.y)) (K.mul s.z F.z))))
      (K.add (K.add (K.mul (K.add (K.mul (K.mul ν w) s.x) (K.neg F.x)) (K.add (K.mul (K.mul ν w) s.x) (K.neg F.x)))
        (K.mul (K.add (K.mul (K.mul ν w) s.y) (K.neg F.y)) (K.add (K.mul (K.mul ν w) s.y) (K.neg F.y))))
        (K.mul (K.add (K.mul (K.mul ν w) s.z) (K.neg F.z)) (K.add (K.mul (K.mul ν w) s.z) (K.neg F.z))))
    = K.add (K.mul (K.mul ν ν) (K.mul w (K.mul w (K.add (K.add (K.mul s.x s.x) (K.mul s.y s.y)) (K.mul s.z s.z)))))
      (K.add (K.add (K.mul F.x F.x) (K.mul F.y F.y)) (K.mul F.z F.z))
  generalize s.x = a
  generalize s.y = b
  generalize s.z = c
  generalize F.x = f
  generalize F.y = g
  generalize F.z = e
  lib_ring

theorem lsum_le2 (f g : I → R) (h : ∀ i, Le K P (f i) (g i)) : ∀ l : List I, Le K P (lsum K f l) (lsum K g l)
  | [] => le_refl' K P _
  | r :: l =>
    match h r, lsum_le2 f g h l with
    | ⟨d, hd, e⟩, ⟨d', hd', e'⟩ => ⟨K.add d d', P.nn_add _ _ hd hd', by
        show K.add (K.add (f r) (lsum K f l)) (K.add d d') = K.add (g r) (lsum K g l)
        rw [← e, ← e']
        generalize f r = x
        generalize lsum K f l = y
        lib_ring⟩

theorem le_mul_nn' (c x y : R) (hc : P.nn c) (h : Le K P x y) : Le K P (K.mul c x) (K.mul c y) :=
  match h with
  | ⟨d, hd, e⟩ => ⟨K.mul c d, P.nn_mul _ _ hc hd, by rw [← e, K.distrib]⟩

theorem cancel_le (x y c : R) (h : Le K P (K.add x c) (K.add y c)) : Le K P x y :=
  match h with
  | ⟨d, hd, e⟩ => ⟨d, hd, by
      have e2 : K.add (K.add (K.add x c) d) (K.neg c) = K.add (K.add y c) (K.neg c) := by rw [e]
      have l1 : K.add (K.add (K.add x c) d) (K.neg c) = K.add x d := by lib_ring
      have l2 : K.add (K.add y c) (K.neg c) = y := by lib_ring
      rw [l1, l2] at e2
      exact e2⟩

/-- **CN enstrophy, Young form.** -/
theorem cn_young (w : I → R) (h ν : R) (hh : P.nn h) (a a' F : I → V3 R) (st : ∀ r, StepV K h ν (w r) (a' r) (a r) (F r))
    (l : List I) :
    Le K P (K.add (K.mul (K.add ν ν) (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l)))
      (K.add (K.mul (K.add ν ν) (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l))
        (K.mul h (lsum K (fun r => dot3 K (F r) (F r)) l))) := by
  have e := cn_sum K w h ν a a' F st l
  have y := lsum_le2 K P _ _ (fun r => young_mode K P ν (w r) (add3 K (a' r) (a r)) (F r)) l
  rw [lsum_mul_left, lsum_add, lsum_mul_left] at y
  have yh := le_mul_nn' K P h _ _ hh y
  revert e yh
  generalize lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l = Z1
  generalize lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l = Z0
  generalize lsum K (fun r => dot3 K (F r) (F r)) l = FF
  generalize lsum K (fun r => K.mul (w r) (K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l = A
  generalize lsum K (fun r => K.mul (w r) (dot3 K (add3 K (a' r) (a r)) (F r))) l = S
  intro e yh
  apply cancel_le K P _ _ (K.mul (K.mul h (K.mul ν ν)) A)
  match yh with
  | ⟨d, hd, ed⟩ =>
    refine ⟨d, hd, ?_⟩
    have key : K.add (K.add (K.add (K.mul (K.add ν ν) Z1) (K.mul (K.mul h (K.mul ν ν)) A)) (K.mul (K.mul h (K.mul ν ν)) A)) d
        = K.add (K.add (K.add (K.add (K.mul (K.add ν ν) Z0) (K.mul h FF)) (K.mul (K.mul h (K.mul ν ν)) A))
            (K.mul (K.add ν ν) (K.add (K.add Z1 (K.mul (K.mul h ν) A)) (K.neg (K.add Z0 (K.mul h S))))))
          (K.add (K.add (K.mul h (K.mul (K.add ν ν) S)) d) (K.neg (K.mul h (K.add (K.mul (K.mul ν ν) A) FF)))) := by
      lib_ring
    rw [key, e, ed]
    lib_ring

end Gen
end CNYoung

#print axioms CNYoung.young_mode
#print axioms CNYoung.lsum_le2
#print axioms CNYoung.le_mul_nn'
#print axioms CNYoung.cancel_le
#print axioms CNYoung.cn_young
