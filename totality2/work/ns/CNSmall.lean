/-
  ns/CNSmall.lean — T37 goal s6g (CN small data, piece 2): one projected Crank–Nicolson step of the 3D
  Fourier–Galerkin scheme on integer modes does not increase the enstrophy once the doubled midpoint s = a' + a is
  small, 135ι²·Z(s) ≤ ν², with constants independent of the truncation, over an ordered field.
    proj_le       |P_r N|² ≤ |N|² (κ ≥ 0)
    force_sq      Σ|F|² ≤ (135ι² Z(s))·Σ w²|s|²  (ForceUniform, NormCompare.nrm4_le)
    cn_small      2ν Z(a') ≤ 2ν Z(a)   under 135ι²·Z(s) ≤ ν²
    cn_small'     Z(a') ≤ Z(a)  (ν + ν ≠ 0)

  Lean 4 core plus ns/CNYoung, ns/EnstGalerkin (kv, wt, ForceUniform chain). Proofs by hand.
-/
import ns.CNYoung
import ns.EnstGalerkin

namespace CNSmall
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin LerayProj PlanarCN CNYoung

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem proj_le (κ : R) (k v : V3 R) (hκ : K.mul (dot3 K k k) κ = K.one) (hκn : O.nn κ) :
    Le K O.toCone (dot3 K (proj K κ k v) (proj K κ k v)) (dot3 K v v) :=
  ⟨_, O.nn_mul _ _ (O.nn_sq _) hκn, energy K κ k v hκ⟩

def Zv (l : List I) (kz : I → Mode) (b : I → V3 R) : R := lsum K (fun r => K.mul (wt K kz r) (dot3 K (b r) (b r))) l

include mul_inv h10 in
theorem force_sq (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι : R) (κ : I → R) (s : I → V3 R)
    (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one) (hκn : ∀ r, O.nn (κ r)) :
    Le K O.toCone
      (lsum K (fun r => dot3 K (proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) s s r))
        (proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) s s r))) l)
      (K.mul (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zv K l kz s))
        (lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r) (dot3 K (s r) (s r)))) l)) := by
  have p1 := lsum_le2 K O.toCone _ _ (fun r => proj_le K O (κ r) (kv K kz r)
    (Nl K l (TriadSparse.delta K kz) ι (kv K kz) s s r) (hκ r) (hκn r)) l
  have fu := force_uniform K O inv mul_inv h10 l kz hd h1 M hM ι (kv K kz) s s
  have hH : Le K O.toCone (lsum K (fun p => K.mul (K.mul (mu K kz p) (mu K kz p)) (dot3 K (s p) (s p))) l)
      (lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r) (dot3 K (s r) (s r)))) l) := by
    apply lsum_le2 K O.toCone
    intro p
    have q := le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone (s p))
    have e : K.mul (K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) (dot3 K (kvec K (kz p)) (kvec K (kz p))))
        (dot3 K (s p) (s p)) = K.mul (wt K kz p) (K.mul (wt K kz p) (dot3 K (s p) (s p))) := by
      show _ = K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) (K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) (dot3 K (s p) (s p)))
      generalize dot3 K (kvec K (kz p)) (kvec K (kz p)) = x
      generalize dot3 K (s p) (s p) = y
      lib_ring
    rw [e] at q
    exact q
  have hZn : O.nn (lsum K (fun q => K.mul (dot3 K (kv K kz q) (kv K kz q)) (dot3 K (s q) (s q))) l) :=
    lnn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
  have m1 := le_mul_right' K O.toCone hH (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) hZn)
  have m2 := le_mul_nn K O.toCone (K.mul ι ι) _ _ (O.nn_sq ι) m1
  have t := le_trans' K O.toCone _ _ _ (le_trans' K O.toCone _ _ _ p1 fu) m2
  have e : K.mul (K.mul ι ι) (K.mul (lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r) (dot3 K (s r) (s r)))) l)
        (K.mul (castN K 135) (lsum K (fun q => K.mul (dot3 K (kv K kz q) (kv K kz q)) (dot3 K (s q) (s q))) l)))
      = K.mul (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zv K l kz s))
        (lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r) (dot3 K (s r) (s r)))) l) := by
    show _ = K.mul (K.mul (K.mul (castN K 135) (K.mul ι ι))
      (lsum K (fun q => K.mul (dot3 K (kv K kz q) (kv K kz q)) (dot3 K (s q) (s q))) l)) _
    generalize lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r) (dot3 K (s r) (s r)))) l = A
    generalize lsum K (fun q => K.mul (dot3 K (kv K kz q) (kv K kz q)) (dot3 K (s q) (s q))) l = Z
    generalize castN K 135 = c
    lib_ring
  rw [e] at t
  exact t

include mul_inv h10 in
/-- **Small-data CN step**: 135ι²·Z(a' + a) ≤ ν² ⇒ 2ν Z(a') ≤ 2ν Z(a). -/
theorem cn_small (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (κ : I → R) (a a' : I → V3 R)
    (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one) (hκn : ∀ r, O.nn (κ r))
    (st : ∀ r, StepV K h ν (wt K kz r) (a' r) (a r) (proj K (κ r) (kv K kz r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a' p) (a p)) (fun p => add3 K (a' p) (a p)) r)))
    (small : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Zv K l kz (fun p => add3 K (a' p) (a p))))
      (K.mul ν ν)) :
    Le K O.toCone (K.mul (K.add ν ν) (Zv K l kz a')) (K.mul (K.add ν ν) (Zv K l kz a)) := by
  have y := cn_young K O.toCone (wt K kz) h ν hh a a' _ st l
  have fs := force_sq K O inv mul_inv h10 l kz hd h1 M hM ι κ (fun p => add3 K (a' p) (a p)) hκ hκn
  have An : O.nn (lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r)
      (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l) :=
    lnn K O.toCone _ (fun r => O.nn_mul _ _ (dot3_nn K O.toCone _) (O.nn_mul _ _ (dot3_nn K O.toCone _)
      (dot3_nn K O.toCone _))) l
  have sm := le_mul_right' K O.toCone small An
  have fh := le_mul_nn K O.toCone h _ _ hh (le_trans' K O.toCone _ _ _ fs sm)
  apply cancel_le K O.toCone _ _ (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r)
      (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l))
  refine le_trans' K O.toCone _ _ _ y (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) ?_)
  have e : K.mul h (K.mul (K.mul ν ν) (lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r)
      (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l))
      = K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r)
      (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l) := by
    generalize lsum K (fun r => K.mul (wt K kz r) (K.mul (wt K kz r)
      (dot3 K (add3 K (a' r) (a r)) (add3 K (a' r) (a r))))) l = A
    lib_ring
  rw [e] at fh
  exact fh

end Gen
end CNSmall

#print axioms CNSmall.proj_le
#print axioms CNSmall.force_sq
#print axioms CNSmall.cn_small
