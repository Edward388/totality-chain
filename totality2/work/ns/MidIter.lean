/-
  ns/MidIter.lean — T37 goal G795cnB-S6e3a (the midpoint Picard iterates stay in a ball and their differences
  halve): with nu' = nu/2, Z_u = X_u + h nu' D_u and 48 (4 Z_a) <= nu', the iterates
      b_0 = a,   b_{j+1} = midNext a b_j                      (ns/MidNext)
  satisfy
      Z_{b_j} <= 2 Z_a                                         (ball, from ns/MidKeep.mid_keep, nu' /= 0)
      2 nu' Z(b_{j+2} - b_{j+1}) <= nu' Z(b_{j+1} - b_j)       (contr, from ns/MidContr.mid_contr)
      2^J nu' Z(b_{J+1} - b_J) <= nu' Z(b_1 - b_0)             (halve, ns/HalveSeq.halve_pow).
    midIt, Zm, eM     the iterates, the weighted size and the differences
    it_supp, Zm_nn    support and sign
    mid_in            the midpoint of a and a point of the ball has X, h nu' D at most 2 Z_a
    sc_le             Z of u/2 is at most Z_u / 2
    ball, contr, halve   the statements
  Lean 4 core plus ns/MidKeep, ns/PicardSize, ns/HalveSeq. Proofs by hand.
-/
import ns.MidKeep
import ns.PicardSize
import ns.HalveSeq

namespace MidIter
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The midpoint Picard iterates from b_0 = a. -/
def midIt (R : Nat) (h nu : Q) (a : K3 → V) : Nat → K3 → V
  | 0 => a
  | j + 1 => midNext R h nu a (midIt R h nu a j)

/-- Z_u = X_u + h (nu/2) D_u. -/
def Zm (R : Nat) (h nu : Q) (u : K3 → V) : Q := A (wX R u) (M (M h (M nu GalerkinCN.halfQ)) (wD R u))

/-- The differences b_{j+1} - b_j. -/
def eM (R : Nat) (h nu : Q) (a : K3 → V) (j : Nat) : K3 → V :=
  fun q => vadd (midIt R h nu a (j + 1) q) (vneg (midIt R h nu a j q))

theorem it_supp (R : Nat) (h nu : Q) (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz) :
    ∀ j q, inBox R q = false → midIt R h nu a j q = vz
  | 0, q, hq => ha q hq
  | _ + 1, q, hq => mid_supp R h nu a _ q hq

theorem Zm_nn (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (u : K3 → V) : ratPos.nn (Zm R h nu u) :=
  ratPos.nn_add _ _ (MidKeep.wX_nn R u)
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hnu hf_nn)) (MidKeep.wD_nn R u))

/-- **The midpoint of a and a point of the ball 2 Z_a has X and h nu' D at most 2 Z_a.** -/
theorem mid_in (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V)
    (hb : ratPos.nn (A (A (Zm R h nu a) (Zm R h nu a)) (N (Zm R h nu b)))) :
    ratPos.nn (A (A (Zm R h nu a) (Zm R h nu a)) (N (wX R (GalerkinCN.mid a b)))) ∧
    ratPos.nn (A (A (Zm R h nu a) (Zm R h nu a)) (N (M (M h (M nu GalerkinCN.halfQ)) (wD R (GalerkinCN.mid a b))))) := by
  have xm := MidKeep.wX_mid R a b
  have dm := MidKeep.wD_mid R a b
  have hv : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
  have hXa := MidKeep.wX_nn R a
  have hXb := MidKeep.wX_nn R b
  have hDa := MidKeep.wD_nn R a
  have hDb := MidKeep.wD_nn R b
  have hfn : ratPos.nn GalerkinCN.halfQ := hf_nn
  have h2 : A GalerkinCN.halfQ GalerkinCN.halfQ = ratR.one := rfl
  unfold Zm at hb ⊢
  generalize wX R (GalerkinCN.mid a b) = Xm at xm ⊢
  generalize wD R (GalerkinCN.mid a b) = Dm at dm ⊢
  generalize M nu GalerkinCN.halfQ = v at hb hv ⊢
  generalize wX R a = Xa at xm hb hXa ⊢
  generalize wX R b = Xb at xm hb hXb ⊢
  generalize wD R a = Da at dm hb hDa ⊢
  generalize wD R b = Db at dm hb hDb ⊢
  generalize GalerkinCN.halfQ = f at xm dm hfn h2
  have hE : ratPos.nn (M (M h v) Da) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hv) hDa
  have hEb : ratPos.nn (M (M h v) Db) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hv) hDb
  have hZ : ratPos.nn (A Xa (M (M h v) Da)) := ratPos.nn_add _ _ hXa hE
  have z1 : M (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (A ratR.one (N (A f f))) = ratR.zero := by
    rw [h2]
    lib_ring
  have p1 : ratPos.nn (A (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (N Xm)) :=
    nn_eq _ (A (A (A (A (A (A (M f (A Xa Xb)) (N Xm)) (M f (M (M h v) Da)))
        (M f (A (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (N (A Xb (M (M h v) Db))))))
        (M f (M (M h v) Db))) (M f (A Xa (M (M h v) Da))))
        (M (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (A ratR.one (N (A f f))))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ xm
        (ratPos.nn_mul _ _ hfn hE)) (ratPos.nn_mul _ _ hfn hb)) (ratPos.nn_mul _ _ hfn hEb)) (ratPos.nn_mul _ _ hfn hZ))
        (nn_eq _ ratR.zero z1 ratPos.nn_zero))
  have p2 : ratPos.nn (A (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (N (M (M h v) Dm))) :=
    nn_eq _ (A (A (A (A (A (M (M h v) (A (M f (A Da Db)) (N Dm))) (M f Xa))
        (M f (A (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (N (A Xb (M (M h v) Db))))))
        (M f Xb)) (M f (A Xa (M (M h v) Da))))
        (M (A (A Xa (M (M h v) Da)) (A Xa (M (M h v) Da))) (A ratR.one (N (A f f))))) (by lib_ring)
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
        (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hv) dm) (ratPos.nn_mul _ _ hfn hXa)) (ratPos.nn_mul _ _ hfn hb))
        (ratPos.nn_mul _ _ hfn hXb)) (ratPos.nn_mul _ _ hfn hZ))
        (nn_eq _ ratR.zero z1 ratPos.nn_zero))
  exact ⟨p1, p2⟩

/-- **Z of u/2 is at most Z_u / 2.** -/
theorem sc_le (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (u : K3 → V) :
    ratPos.nn (A (M GalerkinCN.halfQ (Zm R h nu u)) (N (Zm R h nu (fun q => vsc GalerkinCN.halfQ (u q))))) := by
  have hx : ∀ q, q ∈ box R → ratPos.nn (A (M GalerkinCN.halfQ (vabs (u q))) (N (vabs (vsc GalerkinCN.halfQ (u q))))) :=
    fun q _ => vabs_sc_le _ _ hf_nn
  have hd : ∀ q, q ∈ box R → ratPos.nn (A (M GalerkinCN.halfQ (M (k2 q) (vabs (u q))))
      (N (M (k2 q) (vabs (vsc GalerkinCN.halfQ (u q)))))) := fun q _ =>
    nn_eq _ (M (k2 q) (A (M GalerkinCN.halfQ (vabs (u q))) (N (vabs (vsc GalerkinCN.halfQ (u q)))))) (by
        generalize vabs (u q) = x
        generalize vabs (vsc GalerkinCN.halfQ (u q)) = t
        generalize GalerkinCN.halfQ = f
        generalize k2 q = w
        lib_ring)
      (ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_sc_le _ _ hf_nn))
  have sx := lsum_le_mem _ _ (box R) hx
  have sd := lsum_le_mem _ _ (box R) hd
  rw [CNStepRes.lsum_sc GalerkinCN.halfQ (fun q => vabs (u q)) (box R)] at sx
  rw [CNStepRes.lsum_sc GalerkinCN.halfQ (fun q => M (k2 q) (vabs (u q))) (box R)] at sd
  have hv : ratPos.nn (M h (M nu GalerkinCN.halfQ)) := ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hnu hf_nn)
  unfold Zm
  unfold wX wD
  generalize lsumK (fun q => vabs (vsc GalerkinCN.halfQ (u q))) (box R) = Xh at sx ⊢
  generalize lsumK (fun q => M (k2 q) (vabs (vsc GalerkinCN.halfQ (u q)))) (box R) = Dh at sd ⊢
  generalize lsumK (fun q => vabs (u q)) (box R) = Xu at sx ⊢
  generalize lsumK (fun q => M (k2 q) (vabs (u q))) (box R) = Du at sd ⊢
  generalize M h (M nu GalerkinCN.halfQ) = c at hv ⊢
  generalize GalerkinCN.halfQ = f at sx sd ⊢
  exact nn_eq _ (A (A (M f Xu) (N Xh)) (M c (A (M f Du) (N Dh)))) (by lib_ring)
    (ratPos.nn_add _ _ sx (ratPos.nn_mul _ _ hv sd))

/-- **The iterates stay in the ball 2 Z_a.** -/
theorem ball (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a))))))) :
    ∀ j, ratPos.nn (A (A (Zm R h nu a) (Zm R h nu a)) (N (Zm R h nu (midIt R h nu a j))))
  | 0 => by
    show ratPos.nn (A (A (Zm R h nu a) (Zm R h nu a)) (N (Zm R h nu a)))
    exact nn_eq _ (Zm R h nu a) (by
      generalize Zm R h nu a = Z
      lib_ring) (Zm_nn R h nu hh hnu a)
  | j + 1 => by
    have k := MidKeep.mid_keep R h nu hh hnu a (midIt R h nu a j) ha (it_supp R h nu a ha j)
      (ball R h nu hh hnu hz a ha hsmall j) hsmall
    have hv : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
    apply PicardSize.nn_cancel (M nu GalerkinCN.halfQ) _ hv hz
    show ratPos.nn (M (M nu GalerkinCN.halfQ) (A (A (Zm R h nu a) (Zm R h nu a))
      (N (Zm R h nu (midNext R h nu a (midIt R h nu a j))))))
    unfold Zm at k ⊢
    generalize wX R (midNext R h nu a (midIt R h nu a j)) = X' at k ⊢
    generalize wD R (midNext R h nu a (midIt R h nu a j)) = D' at k ⊢
    generalize wX R a = Xa at k ⊢
    generalize wD R a = Da at k ⊢
    generalize M nu GalerkinCN.halfQ = v at k ⊢
    exact nn_eq _ _ (by lib_ring) k

/-- **The differences halve: 2 nu' Z(b_{j+2} - b_{j+1}) <= nu' Z(b_{j+1} - b_j).** -/
theorem contr (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a))))))) (j : Nat) :
    ratPos.nn (A (M (M nu GalerkinCN.halfQ) (Zm R h nu (eM R h nu a j)))
      (N (M (A (M nu GalerkinCN.halfQ) (M nu GalerkinCN.halfQ)) (Zm R h nu (eM R h nu a (j + 1)))))) := by
  have hm0 := (mid_in R h nu hh hnu a (midIt R h nu a j) (ball R h nu hh hnu hz a ha hsmall j)).1
  have hm1 := (mid_in R h nu hh hnu a (midIt R h nu a (j + 1)) (ball R h nu hh hnu hz a ha hsmall (j + 1))).2
  have c : ratPos.nn (A (M (M nu GalerkinCN.halfQ) (Zm R h nu (MidDiff.hd (midIt R h nu a j) (midIt R h nu a (j + 1)))))
      (N (M (A (M nu GalerkinCN.halfQ) (M nu GalerkinCN.halfQ)) (Zm R h nu (eM R h nu a (j + 1)))))) :=
    MidContr.mid_contr R h nu (Zm R h nu a) hh hnu a (midIt R h nu a j) (midIt R h nu a (j + 1)) ha
      (it_supp R h nu a ha j) (it_supp R h nu a ha (j + 1)) hsmall hm0 hm1
  have s : ratPos.nn (A (M GalerkinCN.halfQ (Zm R h nu (eM R h nu a j)))
      (N (Zm R h nu (MidDiff.hd (midIt R h nu a j) (midIt R h nu a (j + 1)))))) :=
    sc_le R h nu hh hnu (eM R h nu a j)
  have z0 := Zm_nn R h nu hh hnu (eM R h nu a j)
  have hv : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
  have hfn : ratPos.nn GalerkinCN.halfQ := hf_nn
  have h2 : A GalerkinCN.halfQ GalerkinCN.halfQ = ratR.one := rfl
  generalize Zm R h nu (MidDiff.hd (midIt R h nu a j) (midIt R h nu a (j + 1))) = Zh at c s
  generalize Zm R h nu (eM R h nu a j) = Z0 at s z0 ⊢
  generalize Zm R h nu (eM R h nu a (j + 1)) = Z1 at c ⊢
  generalize M nu GalerkinCN.halfQ = v at c hv ⊢
  generalize GalerkinCN.halfQ = f at s hfn h2
  have z1 : M (M v Z0) (A ratR.one (N (A f f))) = ratR.zero := by
    rw [h2]
    lib_ring
  exact nn_eq _ (A (A (A (A (M v Zh) (N (M (A v v) Z1))) (M v (A (M f Z0) (N Zh)))) (M (M v f) Z0))
      (M (M v Z0) (A ratR.one (N (A f f))))) (by lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ c (ratPos.nn_mul _ _ hv s))
      (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hv hfn) z0)) (nn_eq _ ratR.zero z1 ratPos.nn_zero))

/-- **2^J nu' Z(b_{J+1} - b_J) <= nu' Z(b_1 - b_0).** -/
theorem halve (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a))))))) :
    ∀ J, ratPos.nn (A (M (M nu GalerkinCN.halfQ) (Zm R h nu (eM R h nu a 0)))
      (N (M (HalveSeq.tw J) (M (M nu GalerkinCN.halfQ) (Zm R h nu (eM R h nu a J)))))) :=
  HalveSeq.halve_pow (M nu GalerkinCN.halfQ) (fun j => Zm R h nu (eM R h nu a j))
    (fun j => contr R h nu hh hnu hz a ha hsmall j)

end MidIter

#print axioms MidIter.it_supp
#print axioms MidIter.Zm_nn
#print axioms MidIter.mid_in
#print axioms MidIter.sc_le
#print axioms MidIter.ball
#print axioms MidIter.contr
#print axioms MidIter.halve
