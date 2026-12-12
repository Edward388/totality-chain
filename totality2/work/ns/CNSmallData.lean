/-
  ns/CNSmallData.lean — T37 goal s6g (CN small data, piece 4): a small-data theorem for the projected
  Crank–Nicolson Fourier–Galerkin scheme of 3D Navier–Stokes on integer modes with a condition on the initial datum
  alone. If every weight |k_r|² is at most W and 135ι²·W·4E(a_0) ≤ ν², then Z(a_t) ≤ Z(a_0) for all t.
    tri_int, sym_int   the integer triad indicator satisfies the triad hypotheses of CN3DGlobal
    par_le             |x + y|² ≤ 2|x|² + 2|y|²
    mid_le             Z(a' + a) ≤ W·(2E(a') + 2E(a))
    cn_small_data      the statement (energy bound CN3DGlobal + CNSmallGlobal)
  The constant depends on the truncation through W (the truncation-uniform form is CNSmallGlobal).

  Lean 4 core plus ns/CNSmallGlobal, ns/CN3DGlobal, ns/CastZAdd, lib/IntRing. Proofs by hand.
-/
import ns.CNSmallGlobal
import ns.CN3DGlobal
import ns.CastZAdd

namespace CNSmallData
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin LerayProj PlanarCN CNYoung CNSmall
  CNSmallGlobal CastZAdd

section Gen
variable {R : Type} (K : CRing R) {I : Type}

theorem comp (a b c : Int) (h : a + b + c = 0) : K.add (castZ K b) (castZ K c) = K.neg (castZ K a) := by
  have h' : K.add (K.add (castZ K a) (castZ K b)) (castZ K c) = castZ K 0 := by
    rw [← castZ_add, ← castZ_add, h]
  have z : castZ K (0 : Int) = K.zero := rfl
  rw [z] at h'
  calc K.add (castZ K b) (castZ K c)
      = K.add (K.add (K.add (castZ K a) (castZ K b)) (castZ K c)) (K.neg (castZ K a)) := by
        generalize castZ K a = x
        generalize castZ K b = y
        generalize castZ K c = w
        lib_ring
    _ = K.add K.zero (K.neg (castZ K a)) := by rw [h']
    _ = K.neg (castZ K a) := by
        generalize castZ K a = x
        lib_ring

theorem tri_int (kz : I → TriadSparse.Mode) (p q r : I) :
    TriadSparse.delta K kz p q r = K.zero ∨
      (TriadSparse.delta K kz p q r = K.one ∧ add3 K (kv K kz q) (kv K kz r) = neg3 K (kv K kz p)) := by
  unfold TriadSparse.delta TriadSparse.ind
  generalize hb : decide (TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r) = TriadSparse.zero3) = b
  cases b with
  | false => exact Or.inl rfl
  | true =>
    refine Or.inr ⟨rfl, ?_⟩
    have e := of_decide_eq_true hb
    have e1 : (kz p).1 + (kz q).1 + (kz r).1 = 0 := congrArg (fun m : TriadSparse.Mode => m.1) e
    have e2 : (kz p).2.1 + (kz q).2.1 + (kz r).2.1 = 0 := congrArg (fun m : TriadSparse.Mode => m.2.1) e
    have e3 : (kz p).2.2 + (kz q).2.2 + (kz r).2.2 = 0 := congrArg (fun m : TriadSparse.Mode => m.2.2) e
    show (⟨K.add (castZ K (kz q).1) (castZ K (kz r).1), K.add (castZ K (kz q).2.1) (castZ K (kz r).2.1),
        K.add (castZ K (kz q).2.2) (castZ K (kz r).2.2)⟩ : V3 R)
      = ⟨K.neg (castZ K (kz p).1), K.neg (castZ K (kz p).2.1), K.neg (castZ K (kz p).2.2)⟩
    rw [comp K _ _ _ e1, comp K _ _ _ e2, comp K _ _ _ e3]

theorem sw (x y z : Int) : x + y + z = x + z + y := by
  rw [LibInt.i_add_assoc, LibInt.i_add_comm y z, ← LibInt.i_add_assoc]

theorem sym_int (kz : I → TriadSparse.Mode) (p q r : I) :
    TriadSparse.delta K kz p q r = TriadSparse.delta K kz p r q := by
  have hm : TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r)
      = TriadSparse.tadd (TriadSparse.tadd (kz p) (kz r)) (kz q) := by
    show ((kz p).1 + (kz q).1 + (kz r).1, (kz p).2.1 + (kz q).2.1 + (kz r).2.1, (kz p).2.2 + (kz q).2.2 + (kz r).2.2)
      = ((kz p).1 + (kz r).1 + (kz q).1, (kz p).2.1 + (kz r).2.1 + (kz q).2.1, (kz p).2.2 + (kz r).2.2 + (kz q).2.2)
    rw [sw (kz p).1, sw (kz p).2.1, sw (kz p).2.2]
  unfold TriadSparse.delta
  rw [hm]

theorem par_le (P : Cone K) (x y : V3 R) :
    Le K P (dot3 K (add3 K x y) (add3 K x y)) (K.add (K.add (dot3 K x x) (dot3 K x x)) (K.add (dot3 K y y) (dot3 K y y))) := by
  refine ⟨dot3 K (add3 K x (neg3 K y)) (add3 K x (neg3 K y)), d3nn K P _, ?_⟩
  show K.add (K.add (K.add (K.mul (K.add x.x y.x) (K.add x.x y.x)) (K.mul (K.add x.y y.y) (K.add x.y y.y)))
      (K.mul (K.add x.z y.z) (K.add x.z y.z)))
      (K.add (K.add (K.mul (K.add x.x (K.neg y.x)) (K.add x.x (K.neg y.x))) (K.mul (K.add x.y (K.neg y.y)) (K.add x.y (K.neg y.y))))
        (K.mul (K.add x.z (K.neg y.z)) (K.add x.z (K.neg y.z))))
    = K.add (K.add (K.add (K.add (K.mul x.x x.x) (K.mul x.y x.y)) (K.mul x.z x.z)) (K.add (K.add (K.mul x.x x.x) (K.mul x.y x.y)) (K.mul x.z x.z)))
      (K.add (K.add (K.add (K.mul y.x y.x) (K.mul y.y y.y)) (K.mul y.z y.z)) (K.add (K.add (K.mul y.x y.x) (K.mul y.y y.y)) (K.mul y.z y.z)))
  generalize x.x = a
  generalize x.y = b
  generalize x.z = c
  generalize y.x = d
  generalize y.y = e
  generalize y.z = f
  lib_ring

end Gen

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem mid_le (l : List I) (kz : I → TriadSparse.Mode) (W : R) (hW : ∀ r, Le K O.toCone (wt K kz r) W) (hWn : O.nn W)
    (b b' : I → V3 R) :
    Le K O.toCone (Zv K l kz (fun p => add3 K (b' p) (b p)))
      (K.mul W (K.add (K.add (CN3DGlobal.E K l b') (CN3DGlobal.E K l b')) (K.add (CN3DGlobal.E K l b) (CN3DGlobal.E K l b)))) := by
  have t := lsum_le2 K O.toCone (fun r => K.mul (wt K kz r) (dot3 K (add3 K (b' r) (b r)) (add3 K (b' r) (b r))))
    (fun r => K.mul W (K.add (K.add (dot3 K (b' r) (b' r)) (dot3 K (b' r) (b' r))) (K.add (dot3 K (b r) (b r)) (dot3 K (b r) (b r)))))
    (fun r => le_trans' K O.toCone _ _ _ (le_mul_right' K O.toCone (hW r) (d3nn K O.toCone _))
      (le_mul_nn K O.toCone W _ _ hWn (par_le K O.toCone (b' r) (b r)))) l
  rw [lsum_mul_left, lsum_add, lsum_add, lsum_add] at t
  exact t

include mul_inv h10 in
/-- **Small-data theorem for the 3D CN scheme, condition on the datum.** -/
theorem cn_small_data (l : List I) (kz : I → TriadSparse.Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν2 : K.add ν ν ≠ K.zero) (κ : I → R) (a : Nat → I → V3 R)
    (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one) (hκn : ∀ r, O.nn (κ r))
    (h0 : ∀ r, dot3 K (kv K kz r) (a 0 r) = K.zero) (h2 : ∀ x : R, K.add x x = K.zero → x = K.zero)
    (st : ∀ t r, StepV K h ν (wt K kz r) (a (t + 1) r) (a t r) (proj K (κ r) (kv K kz r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a (t + 1) p) (a t p))
        (fun p => add3 K (a (t + 1) p) (a t p)) r)))
    (W : R) (hW : ∀ r, Le K O.toCone (wt K kz r) W) (hWn : O.nn W)
    (small0 : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul W
      (K.add (K.add (CN3DGlobal.E K l (a 0)) (CN3DGlobal.E K l (a 0))) (K.add (CN3DGlobal.E K l (a 0)) (CN3DGlobal.E K l (a 0))))))
      (K.mul ν ν)) :
    ∀ t, Le K O.toCone (Zv K l kz (a t)) (Zv K l kz (a 0)) := by
  have eb := CN3DGlobal.cn3d_global K O h10 l (TriadSparse.delta K kz) ι h ν (kv K kz) κ (wt K kz) a
    (fun r => d3nn K O.toCone (kv K kz r)) hh hν hκ h0 (fun p q r => tri_int K kz p q r) (fun p q r => sym_int K kz p q r)
    h2 st
  have cn : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  refine cn_small_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν2 κ a hκ hκn st (fun t => ?_)
  have m := mid_le K O l kz W hW hWn (a t) (a (t + 1))
  have e4 := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ (eb (t + 1)) (eb (t + 1)))
    (le_add' K O.toCone _ _ _ _ (eb t) (eb t))
  have m2 := le_trans' K O.toCone _ _ _ m (le_mul_nn K O.toCone W _ _ hWn e4)
  exact le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ cn m2) small0

end Ord
end CNSmallData

#print axioms CNSmallData.comp
#print axioms CNSmallData.tri_int
#print axioms CNSmallData.sw
#print axioms CNSmallData.sym_int
#print axioms CNSmallData.par_le
#print axioms CNSmallData.mid_le
#print axioms CNSmallData.cn_small_data
