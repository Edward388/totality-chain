/-
  ym/PivSum — T45, CL1-b3 (Band0, region of BandP, step 47m-15am): sums of forms, and the numbers for the comparison of the two boxes.
    plus     a form with pivots plus c ≥ 0 times another form of linear functions of the variables has pivots
    sg_ex    so the form S of ym/RootLow has pivots
    peri     from ∏p(T) = W⁴, ∏p(T) ≤ K S H and m S ≤ W² follows m W² ≤ K H
    anti     from ∏p(T') = A⁴ = A² G follows G = A²
    both     with k A ≤ C W: **k² (m G) ≤ C² (K H)**, the gauge-fixed forms of the antiperiodic and of the periodic box
  W, A are the products of the pivots of the scalar forms.  That the lattice forms are of this kind is not proved here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RootTop

namespace PivSum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open PivAdd PivMove
open PivFun (tv tv_ext Is su ev_tv nr_tv)
open ModeSum (su_ext)
open GaugePiv (Lm)
open RootLow (Sg ip o1)
open NumSys (bas bas_s kr)

/-- a linear form of linear forms -/
theorem cmb (n : Nat) (A : Nat → Vc n) : ∀ (m : Nat) (c : Vc m), ∃ b : Vc n, ∀ x, ev n b x = ev m c (tv m (fun i => ev n (A i) x))
  | 0, _ => ⟨zc n, fun x => by
    show ev n (zc n) x = ratR.zero
    have e : ∀ (n : Nat) (x : Vc n), ev n (zc n) x = ratR.zero := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro x
        show ratR.add (ratR.mul ratR.zero x.1) (ev n (zc n) x.2) = ratR.zero
        rw [ih x.2]
        lib_ring
    exact e n x⟩
  | m + 1, c => by
    obtain ⟨b, hb⟩ := cmb n A m c.2
    exact ⟨ln n c.1 (A m) b, fun x => by
      rw [ev_ln, hb x]
      rfl⟩

theorem plus_v (n : Nat) (A : Nat → Vc n) (c : Q) (c0 : ratO.le ratR.zero c) (D : PD n) (hD : ok n D) : ∀ (m : Nat) (D' : PD m), ok m D' →
    ∃ E : PD n, ok n E ∧ ∀ x, S n E x = ratR.add (S n D x) (ratR.mul c (S m D' (tv m (fun i => ev n (A i) x))))
  | 0, _, _ => ⟨D, hD, fun x => by
    show S n D x = ratR.add (S n D x) (ratR.mul c ratR.zero)
    generalize S n D x = z
    lib_ring⟩
  | m + 1, D', h => by
    obtain ⟨E, e1, e2⟩ := plus_v n A c c0 D hD m D'.2 h.2
    obtain ⟨b, hb⟩ := cmb n A m D'.1.2
    obtain ⟨E', _, f1, _, f2, _, _⟩ := add n E e1 (ln n ratR.one (A m) b) (ratR.mul c D'.1.1) (ratO.mul_nonneg _ _ c0 h.1.1)
    refine ⟨E', f1, fun x => ?_⟩
    rw [f2, e2, ev_ln, hb]
    show _ = ratR.add (S n D x) (ratR.mul c (ratR.add (ratR.mul D'.1.1 (ratR.mul (ratR.add (ev n (A m) x) (ev m D'.1.2 (tv m (fun i => ev n (A i) x)))) (ratR.add (ev n (A m) x) (ev m D'.1.2 (tv m (fun i => ev n (A i) x)))))) (S m D'.2 (tv m (fun i => ev n (A i) x)))))
    generalize S n D x = u1
    generalize S m D'.2 (tv m (fun i => ev n (A i) x)) = u2
    generalize ev m D'.1.2 (tv m (fun i => ev n (A i) x)) = u3
    generalize ev n (A m) x = u4
    lib_ring

/-- **the sum of two forms** -/
theorem plus (n m : Nat) (D : PD n) (F : (Nat → Q) → Q) (hD : Is n D F) (D' : PD m) (F' : (Nat → Q) → Q) (hD' : Is m D' F') (c : Q) (c0 : ratO.le ratR.zero c) (A : Nat → Nat → Q) :
    ∃ E : PD n, Is n E (fun f => ratR.add (F f) (ratR.mul c (F' (fun i => su n (fun j => ratR.mul (A i j) (f j)))))) := by
  obtain ⟨E, e1, e2⟩ := plus_v n (fun i => tv n (A i)) c c0 D hD.1 m D' hD'.1
  refine ⟨E, e1, fun f => ?_⟩
  rw [e2, hD.2, tv_ext m (fun i => ev n (tv n (A i)) (tv n f)) (fun i => su n (fun j => ratR.mul (A i j) (f j))) (fun i _ => ev_tv n (A i) f), hD'.2]

/-- a form sees only the values below n -/
theorem sees (n : Nat) (D : PD n) (F : (Nat → Q) → Q) (hD : Is n D F) (f g : Nat → Q) (h : ∀ i, i < n → f i = g i) : F f = F g := by
  rw [← hD.2, ← hD.2, tv_ext n f g h]

/-- **the form of the gauge transformations has pivots** -/
theorem sg_ex (a r : Nat) (l ro : Nat → Nat → Q) (ls : ∀ i j, i < a → j < a → l i j = l j i) (DL : PD a) (hL : Is a DL (fun f => su a (fun i => ratR.mul (Lm a l f i) (f i)))) (μ : Q) (μ0 : ratO.le ratR.zero μ) :
    ∃ DS : PD a, Is a DS (Sg a r l ro μ) := by
  obtain ⟨E, hE, _⟩ := GaugePiv.sqx a l ls DL hL
  have hr : Is r (dg ratR.one r) (fun f => su r (fun q => ratR.mul (f q) (f q))) := ⟨dg_ok _ (HomPos.pos_ge _ (ratO.le_refl _)) r, fun f => by
    rw [dg_s, nr_tv]
    exact ratR.one_mul _⟩
  obtain ⟨E1, h1⟩ := plus a r E _ hE (dg ratR.one r) _ hr ratR.one o1 ro
  obtain ⟨E2, h2⟩ := plus a a E1 _ h1 DL _ hL μ μ0 (fun i j => bas i j)
  refine ⟨E2, h2.1, fun f => (h2.2 f).trans ?_⟩
  have e : su a (fun i => ratR.mul (Lm a l (fun i => su a (fun j => ratR.mul (bas i j) (f j))) i) (su a (fun j => ratR.mul (bas i j) (f j)))) = su a (fun i => ratR.mul (Lm a l f i) (f i)) :=
    sees a DL (fun f => su a (fun i => ratR.mul (Lm a l f i) (f i))) hL _ f (fun i hi => by
      rw [← kr i f a hi]
      exact su_ext a _ _ (fun j _ => by rw [bas_s i j, ratR.mul_comm]))
  show ratR.add (ratR.add (su a (fun i => ratR.mul (Lm a l f i) (Lm a l f i))) (ratR.mul ratR.one (su r (fun q => ratR.mul (su a (fun i => ratR.mul (ro q i) (f i))) (su a (fun i => ratR.mul (ro q i) (f i)))))))
    (ratR.mul μ (su a (fun i => ratR.mul (Lm a l (fun i => su a (fun j => ratR.mul (bas i j) (f j))) i) (su a (fun j => ratR.mul (bas i j) (f j)))))) = Sg a r l ro μ f
  rw [e]
  unfold Sg ip
  generalize su a (fun i => ratR.mul (Lm a l f i) (Lm a l f i)) = u1
  generalize su r (fun q => ratR.mul (su a (fun i => ratR.mul (ro q i) (f i))) (su a (fun i => ratR.mul (ro q i) (f i)))) = u2
  generalize su a (fun i => ratR.mul (Lm a l f i) (f i)) = u3
  lib_ring

/-! ## the numbers -/

/-- **the periodic box** -/
theorem peri (T W Sp H K m : Q) (hW : Pos ratR ratO W) (K0 : ratO.le ratR.zero K) (H0 : ratO.le ratR.zero H) (m0 : ratO.le ratR.zero m) (e : T = ratR.mul (ratR.mul W W) (ratR.mul W W))
    (h1 : ratO.le T (ratR.mul K (ratR.mul Sp H))) (h2 : ratO.le (ratR.mul m Sp) (ratR.mul W W)) : ratO.le (ratR.mul m (ratR.mul W W)) (ratR.mul K H) := by
  have p := HomPos.pos_mul _ _ hW hW
  rw [e] at h1
  refine ratO.pos_cancel _ _ (ratR.mul W W) p.1 p.2 ?_
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ m0 (to_sub ratR ratO _ _ h1)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ K0 H0) (to_sub ratR ratO _ _ h2))) ?_
  lib_ring

/-- **the antiperiodic box** -/
theorem anti (T A G : Q) (hA : Pos ratR ratO A) (e : T = ratR.mul (ratR.mul A A) (ratR.mul A A)) (h : T = ratR.mul (ratR.mul A A) G) : G = ratR.mul A A := by
  have p := HomPos.pos_mul _ _ hA hA
  have q : ratR.mul G (ratR.mul A A) = ratR.mul (ratR.mul A A) (ratR.mul A A) := (ratR.mul_comm _ _).trans (h.symm.trans e)
  exact ratO.le_antisymm _ _ (ratO.pos_cancel _ _ _ p.1 p.2 (R2aAbs.leq ratR ratO _ _ q)) (ratO.pos_cancel _ _ _ p.1 p.2 (R2aAbs.leq ratR ratO _ _ q.symm))

/-- **the two gauge-fixed forms** -/
theorem both (W A G H K m k C : Q) (hW : Pos ratR ratO W) (A0 : ratO.le ratR.zero A) (k0 : ratO.le ratR.zero k) (C0 : ratO.le ratR.zero C) (m0 : ratO.le ratR.zero m) (eG : G = ratR.mul A A)
    (hp : ratO.le (ratR.mul m (ratR.mul W W)) (ratR.mul K H)) (hr : ratO.le (ratR.mul k A) (ratR.mul C W)) : ratO.le (ratR.mul (ratR.mul k k) (ratR.mul m G)) (ratR.mul (ratR.mul C C) (ratR.mul K H)) := by
  subst eG
  have d := to_sub ratR ratO _ _ hr
  have s := nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ k0 A0) (ratO.mul_nonneg _ _ C0 hW.1)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ m0 (ratO.mul_nonneg _ _ d s)) (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ C0 C0) (to_sub ratR ratO _ _ hp))) ?_
  lib_ring

end PivSum
#print axioms PivSum.cmb
#print axioms PivSum.plus_v
#print axioms PivSum.plus
#print axioms PivSum.sees
#print axioms PivSum.sg_ex
#print axioms PivSum.peri
#print axioms PivSum.anti
#print axioms PivSum.both
