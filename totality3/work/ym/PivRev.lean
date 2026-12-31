/-
  ym/PivRev — T45, CL1-b3 (Band0, region of BandP, step 47m-15g): the product of the pivots does not depend on the order of the variables.
    swap     two neighbouring variables exchanged: p (X + c Y + C)² + q (Y + D)² = P (Y + ...)² + (p q / P) (X + ...)² with P = p c² + q
    last     the first variable moved behind all others, with **the same product of the pivots**
    rev      **the same for the opposite order**
    sqr      so two forms which agree after the order of the variables is reversed have the same product of the pivots
  Meant for the tree gauge: the form of the curl on the links off the tree and |Δφ|² together make the form of Δ on all links, and |Δφ|² should have the squares of
  the pivots of Δ, since with Δ = Uᵀ D U the form |Uᵀ D y|² is triangular in the opposite order.  Neither statement is proved here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivMove

namespace PivRev

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open PivAdd PivMove

/-- one more number at the end -/
def sn : (n : Nat) → Vc n → Q → Vc (n + 1)
  | 0, _, t => (t, ())
  | n + 1, x, t => (x.1, sn n x.2 t)

/-- the opposite order -/
def rv : (n : Nat) → Vc n → Vc n
  | 0, _ => ()
  | n + 1, x => sn n (rv n x.2) x.1

theorem ev_sn : ∀ (n : Nat) (a x : Vc n) (s t : Q), ev (n + 1) (sn n a s) (sn n x t) = ratR.add (ev n a x) (ratR.mul s t)
  | 0, _, _, s, t => by
    show ratR.add (ratR.mul s t) ratR.zero = ratR.add ratR.zero (ratR.mul s t)
    lib_ring
  | n + 1, a, x, s, t => by
    show ratR.add (ratR.mul a.1 x.1) (ev (n + 1) (sn n a.2 s) (sn n x.2 t)) = ratR.add (ratR.add (ratR.mul a.1 x.1) (ev n a.2 x.2)) (ratR.mul s t)
    rw [ev_sn n a.2 x.2 s t]
    generalize ev n a.2 x.2 = u
    lib_ring

theorem ev_rv : ∀ (n : Nat) (a x : Vc n), ev n (rv n a) (rv n x) = ev n a x
  | 0, _, _ => rfl
  | n + 1, a, x => by
    show ev (n + 1) (sn n (rv n a.2) a.1) (sn n (rv n x.2) x.1) = ratR.add (ratR.mul a.1 x.1) (ev n a.2 x.2)
    rw [ev_sn, ev_rv n a.2 x.2]
    generalize ev n a.2 x.2 = u
    lib_ring

/-- **the exchange of two squares** -/
theorem swap (p q c v X Y C D : Q) (hv : ratR.mul (ratR.add (ratR.mul p (ratR.mul c c)) q) v = ratR.one) :
    ratR.add (ratR.mul p (ratR.mul (ratR.add X (ratR.add (ratR.mul c Y) C)) (ratR.add X (ratR.add (ratR.mul c Y) C)))) (ratR.mul q (ratR.mul (ratR.add Y D) (ratR.add Y D))) =
    ratR.add (ratR.mul (ratR.add (ratR.mul p (ratR.mul c c)) q) (ratR.mul (ratR.add Y (ratR.mul v (ratR.add (ratR.mul (ratR.mul p c) (ratR.add X C)) (ratR.mul q D)))) (ratR.add Y (ratR.mul v (ratR.add (ratR.mul (ratR.mul p c) (ratR.add X C)) (ratR.mul q D))))))
      (ratR.mul (ratR.mul (ratR.mul p q) v) (ratR.mul (ratR.add X (ratR.add (ratR.mul (ratR.neg c) D) C)) (ratR.add X (ratR.add (ratR.mul (ratR.neg c) D) C)))) := by
  have e : ratR.add (ratR.add (ratR.mul (ratR.add (ratR.mul p (ratR.mul c c)) q) (ratR.mul (ratR.add Y (ratR.mul v (ratR.add (ratR.mul (ratR.mul p c) (ratR.add X C)) (ratR.mul q D)))) (ratR.add Y (ratR.mul v (ratR.add (ratR.mul (ratR.mul p c) (ratR.add X C)) (ratR.mul q D))))))
      (ratR.mul (ratR.mul (ratR.mul p q) v) (ratR.mul (ratR.add X (ratR.add (ratR.mul (ratR.neg c) D) C)) (ratR.add X (ratR.add (ratR.mul (ratR.neg c) D) C)))))
      (ratR.neg (ratR.add (ratR.mul p (ratR.mul (ratR.add X (ratR.add (ratR.mul c Y) C)) (ratR.add X (ratR.add (ratR.mul c Y) C)))) (ratR.mul q (ratR.mul (ratR.add Y D) (ratR.add Y D))))) =
      ratR.mul (ratR.add (ratR.mul (ratR.add (ratR.mul p (ratR.mul c c)) q) v) (ratR.neg ratR.one))
        (ratR.add (ratR.add (ratR.mul (ratR.add Y Y) (ratR.add (ratR.mul (ratR.mul p c) (ratR.add X C)) (ratR.mul q D)))
          (ratR.mul v (ratR.mul (ratR.add (ratR.mul (ratR.mul p c) (ratR.add X C)) (ratR.mul q D)) (ratR.add (ratR.mul (ratR.mul p c) (ratR.add X C)) (ratR.mul q D)))))
          (ratR.add (ratR.mul p (ratR.mul (ratR.add X C) (ratR.add X C))) (ratR.mul q (ratR.mul D D)))) := by lib_ring
  rw [hv] at e
  refine ratO.le_antisymm _ _ (of_cert ratR ratO _ _ ratR.zero (ratO.le_refl _) (e.trans (by lib_ring))) (of_cert ratR ratO _ _ ratR.zero (ratO.le_refl _) ?_)
  refine Eq.trans ?_ ((congrArg ratR.neg e).trans (by lib_ring))
  lib_ring

theorem pos_mul (a b : Q) (ha : Pos ratR ratO a) (hb : Pos ratR ratO b) : Pos ratR ratO (ratR.mul a b) :=
  ⟨ratO.mul_nonneg _ _ ha.1 hb.1, fun e => hb.2 (by
    have i : ratR.mul a (invQ a) = ratR.one := mul_invQ a ha.2
    have q : b = ratR.mul (ratR.mul a (invQ a)) b := by
      rw [i]
      exact (ratR.one_mul b).symm
    have q' : ratR.mul (ratR.mul a (invQ a)) b = ratR.mul (invQ a) (ratR.mul a b) := by
      generalize invQ a = r
      lib_ring
    rw [q, q', e]
    generalize invQ a = r
    lib_ring)⟩

/-- **the first variable behind all others** -/
theorem last : ∀ (n : Nat) (D : PD (n + 1)), ok (n + 1) D → ∃ E : PD (n + 1), ok (n + 1) E ∧ pd (n + 1) E = pd (n + 1) D ∧ ∀ (X : Q) (x : Vc n), S (n + 1) E (sn n x X) = S (n + 1) D (X, x)
  | 0, D, h => ⟨D, h, rfl, fun _ _ => rfl⟩
  | n + 1, D, h => by
    obtain ⟨⟨p, c0, c⟩, ⟨q, d⟩, D3⟩ := D
    obtain ⟨hp, hq, h3⟩ := h
    have hp : Pos ratR ratO p := hp
    have hq : Pos ratR ratO q := hq
    have h3 : ok n D3 := h3
    have hP : Pos ratR ratO (ratR.add (ratR.mul p (ratR.mul c0 c0)) q) := pos_up q _ hq (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hp.1 (TwistGap.sq0 ratR ratO c0)) (by lib_ring))
    have v1 : ratR.mul (ratR.add (ratR.mul p (ratR.mul c0 c0)) q) (invQ (ratR.add (ratR.mul p (ratR.mul c0 c0)) q)) = ratR.one := mul_invQ _ hP.2
    have v0 := SphPos.inv_pos _ hP
    generalize invQ (ratR.add (ratR.mul p (ratR.mul c0 c0)) q) = v at v1 v0
    obtain ⟨E, e1, e2, e3⟩ := last n ((ratR.mul (ratR.mul p q) v, ln n (ratR.neg c0) d c), D3) ⟨pos_mul _ _ (pos_mul p q hp hq) v0, h3⟩
    refine ⟨((ratR.add (ratR.mul p (ratR.mul c0 c0)) q, sn n (ln n (ratR.mul v (ratR.mul p c0)) c (ln n (ratR.mul v q) d (zc n))) (ratR.mul v (ratR.mul p c0))), E), ⟨hP, e1⟩, ?_, fun X x => ?_⟩
    · show ratR.mul (ratR.add (ratR.mul p (ratR.mul c0 c0)) q) (pd (n + 1) E) = ratR.mul p (ratR.mul q (pd n D3))
      rw [e2]
      show ratR.mul (ratR.add (ratR.mul p (ratR.mul c0 c0)) q) (ratR.mul (ratR.mul (ratR.mul p q) v) (pd n D3)) = ratR.mul p (ratR.mul q (pd n D3))
      generalize pd n D3 = T
      have e : ratR.mul (ratR.add (ratR.mul p (ratR.mul c0 c0)) q) (ratR.mul (ratR.mul (ratR.mul p q) v) T) = ratR.mul (ratR.mul (ratR.add (ratR.mul p (ratR.mul c0 c0)) q) v) (ratR.mul p (ratR.mul q T)) := by lib_ring
      rw [e, v1]
      exact ratR.one_mul _
    · obtain ⟨Y, x'⟩ := x
      show ratR.add (ratR.mul (ratR.add (ratR.mul p (ratR.mul c0 c0)) q) (ratR.mul
          (ratR.add Y (ev (n + 1) (sn n (ln n (ratR.mul v (ratR.mul p c0)) c (ln n (ratR.mul v q) d (zc n))) (ratR.mul v (ratR.mul p c0))) (sn n x' X)))
          (ratR.add Y (ev (n + 1) (sn n (ln n (ratR.mul v (ratR.mul p c0)) c (ln n (ratR.mul v q) d (zc n))) (ratR.mul v (ratR.mul p c0))) (sn n x' X))))) (S (n + 1) E (sn n x' X)) =
        ratR.add (ratR.mul p (ratR.mul (ratR.add X (ratR.add (ratR.mul c0 Y) (ev n c x'))) (ratR.add X (ratR.add (ratR.mul c0 Y) (ev n c x'))))) (ratR.add (ratR.mul q (ratR.mul (ratR.add Y (ev n d x')) (ratR.add Y (ev n d x')))) (S n D3 x'))
      rw [e3 X x']
      show ratR.add _ (ratR.add (ratR.mul (ratR.mul (ratR.mul p q) v) (ratR.mul (ratR.add X (ev n (ln n (ratR.neg c0) d c) x')) (ratR.add X (ev n (ln n (ratR.neg c0) d c) x')))) (S n D3 x')) = _
      rw [ev_sn, ev_ln, ev_ln, ev_ln, zc_ev]
      have w := swap p q c0 v X Y (ev n c x') (ev n d x') v1
      generalize ev n c x' = C at w ⊢
      generalize ev n d x' = F at w ⊢
      generalize S n D3 x' = T
      have a1 : ratR.add (ratR.add (ratR.mul (ratR.mul v (ratR.mul p c0)) C) (ratR.add (ratR.mul (ratR.mul v q) F) ratR.zero)) (ratR.mul (ratR.mul v (ratR.mul p c0)) X) = ratR.mul v (ratR.add (ratR.mul (ratR.mul p c0) (ratR.add X C)) (ratR.mul q F)) := by lib_ring
      rw [a1]
      refine Eq.trans ?_ (Eq.trans (congrArg (fun t => ratR.add t T) w.symm) ?_)
      · show _ = ratR.add (ratR.add _ _) T
        exact (ratR.add_assoc _ _ _).symm
      · show ratR.add (ratR.add _ _) T = _
        exact ratR.add_assoc _ _ _

/-- **the opposite order** -/
theorem rev : ∀ (n : Nat) (D : PD n), ok n D → ∃ E : PD n, ok n E ∧ pd n E = pd n D ∧ ∀ x : Vc n, S n E (rv n x) = S n D x
  | 0, D, h => ⟨D, h, rfl, fun _ => rfl⟩
  | n + 1, D, h => by
    obtain ⟨F, f1, f2, f3⟩ := rev n D.2 h.2
    obtain ⟨E, e1, e2, e3⟩ := last n ((D.1.1, rv n D.1.2), F) ⟨h.1, f1⟩
    refine ⟨E, e1, e2.trans (congrArg (ratR.mul D.1.1) f2), fun x => ?_⟩
    refine (e3 x.1 (rv n x.2)).trans ?_
    show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add x.1 (ev n (rv n D.1.2) (rv n x.2))) (ratR.add x.1 (ev n (rv n D.1.2) (rv n x.2))))) (S n F (rv n x.2)) =
      ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add x.1 (ev n D.1.2 x.2)) (ratR.add x.1 (ev n D.1.2 x.2)))) (S n D.2 x.2)
    rw [ev_rv, f3 x.2]

/-- **the pivots of a form given in the opposite order** : F is Σ q_i (y_i + c_i(earlier))² -/
theorem sqr (n : Nat) (D G : PD n) (hD : ok n D) (hG : ok n G) (h : ∀ x, S n G x = S n D (rv n x)) : pd n G = pd n D := by
  obtain ⟨E, e1, e2, e3⟩ := rev n G hG
  have a : ∀ x, S n E (rv n x) = S n D (rv n x) := fun x => (e3 x).trans (h x)
  have r : ∀ x : Vc n, ∃ y, rv n y = x := by
    have s : ∀ (m : Nat) (z : Vc (m + 1)), ∃ (y : Vc m) (t : Q), sn m y t = z := fun m => by
      induction m with
      | zero => exact fun z => ⟨(), z.1, rfl⟩
      | succ m ih =>
        intro z
        obtain ⟨y, t, k⟩ := ih z.2
        exact ⟨(z.1, y), t, congrArg (fun u => (z.1, u)) k⟩
    clear a e3 e2 e1 E h hG hD G D
    induction n with
    | zero => exact fun x => ⟨x, rfl⟩
    | succ m ih =>
      intro x
      obtain ⟨y, t, k⟩ := s m x
      obtain ⟨z, k'⟩ := ih y
      refine ⟨(t, z), ?_⟩
      show sn m (rv m z) t = x
      rw [k', k]
  have b : ∀ x, S n E x = S n D x := fun x => by
    obtain ⟨y, k⟩ := r x
    rw [← k]
    exact a y
  rw [← e2]
  exact ratO.le_antisymm _ _ (mono n E D e1 hD (fun x => R2aAbs.leq ratR ratO _ _ (b x))) (mono n D E hD e1 (fun x => R2aAbs.leq ratR ratO _ _ (b x).symm))

end PivRev
#print axioms PivRev.ev_sn
#print axioms PivRev.ev_rv
#print axioms PivRev.swap
#print axioms PivRev.pos_mul
#print axioms PivRev.last
#print axioms PivRev.rev
#print axioms PivRev.sqr
