/-
  ym/LinkOsc — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 21): the condition Os of ym/GridIv for a weight
  which depends on one link through its plaquettes.
  x, y are two values of the link, u the rest of a plaquette, S(x,u) = re x u*.
    geo      **S(x,u) ≤ S(y,u) + (1 − S(x,y)) (1 + λ) + (1 − S(x,u)) λ'  when λ λ' = 1**
    geo_l    the same summed over the plaquettes of the link
    ex_o     so the weight ex(C + b Σ S(x,u)) changes by the factor ex(κ) at most, when the defect b Σ (1 − S(x,u)) is at most r and
             b P (1 − t)(1 + λ) + λ' r ≤ κ
    os_1     **ym/GridIv.Os for this weight, when the weight is at most ε for a defect larger than r**
    os_I     Os for a sum over further variables
  With λ' = κ/(2 r) one needs 1 − t of order κ²/(b P r): no condition on the size of the field other than the defect.  That the weight is small for a
  large defect, relative to its integral, is an assumption of os_1.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridIv
import ym.TrNum

namespace LinkOsc

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)
open TwistGap (V3 H4 nr qn)
open CayLink (S_e nr_e)
open CubeMono (I I_c I_ad I_mo)
open StepCost (S)
open SliceGp (Un)
open GaussSum (sm)
open GridIv (Os S_sy)

/-- one coordinate -/
theorem co (x y u lam mu : Q) : ratR.mul mu (ratR.mul (ratR.add (ratR.mul lam (ratR.add x (ratR.neg y))) (ratR.add x (ratR.neg u))) (ratR.add (ratR.mul lam (ratR.add x (ratR.neg y))) (ratR.add x (ratR.neg u)))) =
    ratR.add (ratR.add (ratR.mul (ratR.mul lam mu) (ratR.mul lam (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y y)) (ratR.neg (ratR.add (ratR.mul x y) (ratR.mul x y))))))
      (ratR.mul mu (ratR.add (ratR.add (ratR.mul x x) (ratR.mul u u)) (ratR.neg (ratR.add (ratR.mul x u) (ratR.mul x u))))))
      (ratR.mul (ratR.mul lam mu) (ratR.add (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y u)) (ratR.neg (ratR.add (ratR.mul x u) (ratR.mul x y))))
        (ratR.add (ratR.add (ratR.mul x x) (ratR.mul y u)) (ratR.neg (ratR.add (ratR.mul x u) (ratR.mul x y)))))) := by lib_ring

/-- **the change of one plaquette** -/
theorem geo (l : Q) (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l) (lam mu : Q) (mu0 : ratO.le ratR.zero mu) (h : ratR.mul lam mu = ratR.one)
    (x y u : H4 Q) (ux : qn ratR x = ratR.one) (uy : qn ratR y = ratR.one) (uu : qn ratR u = ratR.one) :
    ratO.le (S ratR x u) (ratR.add (S ratR y u) (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (S ratR x y))) (ratR.add ratR.one lam))
      (ratR.mul (ratR.add ratR.one (ratR.neg (S ratR x u))) mu))) := by
  obtain ⟨x0, ⟨x1, x2, x3⟩⟩ := x
  obtain ⟨y0, ⟨y1, y2, y3⟩⟩ := y
  obtain ⟨u0, ⟨u1, u2, u3⟩⟩ := u
  have a1 : ratR.add (ratR.mul x0 x0) (nr ratR (⟨x1, x2, x3⟩ : V3 Q)) = ratR.one := ux
  have a2 : ratR.add (ratR.mul y0 y0) (nr ratR (⟨y1, y2, y3⟩ : V3 Q)) = ratR.one := uy
  have a3 : ratR.add (ratR.mul u0 u0) (nr ratR (⟨u1, u2, u3⟩ : V3 Q)) = ratR.one := uu
  rw [nr_e] at a1 a2 a3
  have b1 : ratR.add (ratR.mul x0 x0) (ratR.add (ratR.add (ratR.mul x1 x1) (ratR.mul x2 x2)) (ratR.mul x3 x3)) = ratR.one := a1
  have b2 : ratR.add (ratR.mul y0 y0) (ratR.add (ratR.add (ratR.mul y1 y1) (ratR.mul y2 y2)) (ratR.mul y3 y3)) = ratR.one := a2
  have b3 : ratR.add (ratR.mul u0 u0) (ratR.add (ratR.add (ratR.mul u1 u1) (ratR.mul u2 u2)) (ratR.mul u3 u3)) = ratR.one := a3
  rw [S_e, S_e, S_e]
  show ratO.le (ratR.add (ratR.mul x0 u0) (ratR.add (ratR.add (ratR.mul x1 u1) (ratR.mul x2 u2)) (ratR.mul x3 u3)))
    (ratR.add (ratR.add (ratR.mul y0 u0) (ratR.add (ratR.add (ratR.mul y1 u1) (ratR.mul y2 u2)) (ratR.mul y3 u3)))
      (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.add (ratR.mul x0 y0) (ratR.add (ratR.add (ratR.mul x1 y1) (ratR.mul x2 y2)) (ratR.mul x3 y3))))) (ratR.add ratR.one lam))
        (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.add (ratR.mul x0 u0) (ratR.add (ratR.add (ratR.mul x1 u1) (ratR.mul x2 u2)) (ratR.mul x3 u3))))) mu)))
  have q := fun x y u => ratO.mul_nonneg _ _ mu0 (SphPos.sq0 (ratR.add (ratR.mul lam (ratR.add x (ratR.neg y))) (ratR.add x (ratR.neg u))))
  have p := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (q x0 y0 u0) (q x1 y1 u1)) (nn_add ratR ratO _ _ (q x2 y2 u2) (q x3 y3 u3))
  rw [co, co, co, co, h] at p
  have e : ∀ X Y U XY XU YU : Q, X = ratR.one → Y = ratR.one → U = ratR.one →
      ratR.add (ratR.add (ratR.mul ratR.one (ratR.mul lam (ratR.add (ratR.add X Y) (ratR.neg (ratR.add XY XY))))) (ratR.mul mu (ratR.add (ratR.add X U) (ratR.neg (ratR.add XU XU)))))
        (ratR.mul ratR.one (ratR.add (ratR.add (ratR.add X YU) (ratR.neg (ratR.add XU XY))) (ratR.add (ratR.add X YU) (ratR.neg (ratR.add XU XY))))) =
      (fun E => ratR.add E E) (ratR.add (ratR.add YU (ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg XY)) (ratR.add ratR.one lam)) (ratR.mul (ratR.add ratR.one (ratR.neg XU)) mu))) (ratR.neg XU)) := by
    intro X Y U XY XU YU h1 h2 h3
    rw [h1, h2, h3]
    show _ = ratR.add _ _
    lib_ring
  have g := e _ _ _ (ratR.add (ratR.mul x0 y0) (ratR.add (ratR.add (ratR.mul x1 y1) (ratR.mul x2 y2)) (ratR.mul x3 y3)))
    (ratR.add (ratR.mul x0 u0) (ratR.add (ratR.add (ratR.mul x1 u1) (ratR.mul x2 u2)) (ratR.mul x3 u3)))
    (ratR.add (ratR.mul y0 u0) (ratR.add (ratR.add (ratR.mul y1 u1) (ratR.mul y2 u2)) (ratR.mul y3 u3))) b1 b2 b3
  have p2 : ratO.le ratR.zero _ := ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ (Eq.trans (by lib_ring) g))
  have p3 := ratO.mul_nonneg _ _ l0 p2
  have hf : ∀ E, ratR.mul l ((fun E => ratR.add E E) E) = E := fun E => by
    show ratR.mul l (ratR.add E E) = E
    have r : ratR.mul l (ratR.add E E) = ratR.mul (ratR.add l l) E := by lib_ring
    rw [r, hl, ratR.one_mul]
  rw [hf] at p3
  exact of_cert ratR ratO _ _ _ p3 rfl

/-- the sum of S over the plaquettes of the link -/
def Sg (x : H4 Q) (L : List (Un ratR)) : Q := sm ratR (fun u => S ratR x u.1) L
/-- the defect -/
def Df (x : H4 Q) (L : List (Un ratR)) : Q := sm ratR (fun u => ratR.add ratR.one (ratR.neg (S ratR x u.1))) L

theorem geo_l (l : Q) (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l) (lam mu : Q) (mu0 : ratO.le ratR.zero mu) (h : ratR.mul lam mu = ratR.one)
    (x y : H4 Q) (ux : qn ratR x = ratR.one) (uy : qn ratR y = ratR.one) : ∀ L : List (Un ratR),
    ratO.le (Sg x L) (ratR.add (Sg y L) (ratR.add (ratR.mul (cN ratR L.length) (ratR.mul (ratR.add ratR.one (ratR.neg (S ratR x y))) (ratR.add ratR.one lam))) (ratR.mul (Df x L) mu)))
  | [] => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.add ratR.zero (ratR.add (ratR.mul ratR.zero (ratR.mul (ratR.add ratR.one (ratR.neg (S ratR x y))) (ratR.add ratR.one lam))) (ratR.mul ratR.zero mu))
    lib_ring)
  | u :: L => by
    have a := to_sub ratR ratO _ _ (geo l hl l0 lam mu mu0 h x y u.1 ux uy u.2)
    have b := to_sub ratR ratO _ _ (geo_l l hl l0 lam mu mu0 h x y ux uy L)
    show ratO.le (ratR.add (S ratR x u.1) (Sg x L)) (ratR.add (ratR.add (S ratR y u.1) (Sg y L))
      (ratR.add (ratR.mul (ratR.add ratR.one (cN ratR L.length)) (ratR.mul (ratR.add ratR.one (ratR.neg (S ratR x y))) (ratR.add ratR.one lam)))
        (ratR.mul (ratR.add (ratR.add ratR.one (ratR.neg (S ratR x u.1))) (Df x L)) mu)))
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a b) (by lib_ring)

section
variable (l : Q) (hl : ratR.add l l = ratR.one) (l0 : ratO.le ratR.zero l) (lam mu : Q) (la0 : ratO.le ratR.zero lam) (mu0 : ratO.le ratR.zero mu) (h : ratR.mul lam mu = ratR.one)
  (b C r t κ : Q) (b0 : ratO.le ratR.zero b) (κ0 : ratO.le ratR.zero κ) (L : List (Un ratR)) (N : Nat)

/-- the weight -/
def wt (x : Un ratR) : Q := ExpGain.ex N (ratR.add C (ratR.mul b (Sg x.1 L)))

variable (C0 : ∀ x : Un ratR, ratO.le ratR.zero (ratR.add C (ratR.mul b (Sg x.1 L))))
  (hκ : ratO.le (ratR.add (ratR.mul b (ratR.mul (cN ratR L.length) (ratR.mul (ratR.add ratR.one (ratR.neg t)) (ratR.add ratR.one lam)))) (ratR.mul mu r)) κ)

include hl l0 la0 mu0 h b0 κ0 C0 hκ in
theorem ex_o (x y : Un ratR) (ht : ratO.le t (S ratR x.1 y.1)) (hd : ratO.le (ratR.mul b (Df x.1 L)) r) :
    ratO.le (wt b C L N x) (ratR.mul (ExpGain.ex N κ) (wt b C L N y)) := by
  have g := ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ (geo_l l hl l0 lam mu mu0 h x.1 y.1 x.2 y.2 L))
  have la1 := nn_add ratR ratO _ _ LimLe.one_pos.1 la0
  have s1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ b0 (GridBump.cn_nn L.length)) (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ ht) la1)
  have s2 := ratO.mul_nonneg _ _ mu0 (to_sub ratR ratO _ _ hd)
  have k := to_sub ratR ratO _ _ hκ
  have m : ratO.le (ratR.add C (ratR.mul b (Sg x.1 L))) (ratR.add κ (ratR.add C (ratR.mul b (Sg y.1 L)))) := by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ g s1) (nn_add ratR ratO _ _ s2 k)) ?_
    generalize S ratR x.1 y.1 = z
    generalize Sg x.1 L = a1
    generalize Sg y.1 L = a2
    generalize Df x.1 L = a3
    generalize cN ratR L.length = a4
    lib_ring
  exact ratO.le_trans _ _ _ (TrunStep.ex_mo N _ _ (C0 x) m) (TrNum.ex_sub N _ _ κ0 (C0 y))

include hl l0 la0 mu0 h b0 κ0 C0 hκ in
/-- **the change of the weight under one link** -/
theorem os_1 (ε : Q) (ε0 : ratO.le ratR.zero ε) (hs : ∀ x : Un ratR, ratO.le (ratR.mul b (Df x.1 L)) r ∨ ratO.le (wt b C L N x) ε) :
    Os t (ExpGain.ex N κ) ε (wt b C L N) := fun y x ht => by
  have k0 := ratO.mul_nonneg _ _ (ExpGain.ex_nn N κ κ0) (ExpGain.ex_nn N _ (C0 y))
  cases hs x with
  | inl d =>
    rw [S_sy] at ht
    have a := ex_o l hl l0 lam mu la0 mu0 h b C r t κ b0 κ0 L N C0 hκ x y ht d
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) ε0) (by lib_ring)
  | inr d =>
    have k1 : ratO.le ratR.zero (ratR.mul (ExpGain.ex N κ) (wt b C L N y)) := k0
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ k1 (to_sub ratR ratO _ _ d)) (by lib_ring)
end

/-- **the sum over further variables** -/
theorem os_I {Z : Type} (w : Z → Q) (m : List Z) (w0 : ∀ z, ratO.le ratR.zero (w z)) (t τ : Q) (ε : Z → Q) (f : Z → Un ratR → Q) (o : ∀ z, Os t τ (ε z) (f z)) :
    Os t τ (I ratR w m ε) (fun x => I ratR w m (fun z => f z x)) := fun x y ht => by
  have a := I_mo ratR ratO w m w0 _ _ (fun z => o z x y ht)
  rw [I_ad, I_c] at a
  exact a

end LinkOsc
#print axioms LinkOsc.co
#print axioms LinkOsc.geo
#print axioms LinkOsc.geo_l
#print axioms LinkOsc.ex_o
#print axioms LinkOsc.os_1
#print axioms LinkOsc.os_I
